import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2215267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543543852) (lf 155653) (lf 155653)) (lf 3691421747) (lf 68725718556701) (lf 3391763)) (node (node (lf 2214731785) (lf 1597512) (lf 2214731785) (lf 2214731785)) (lf 139100905906333) (lf 15772442787) (lf 3277119)) (node (node (lf 10404368998033204142098) (lf 17046683748) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12101460473106039095364) (lf 62129856946257) (lf 3359079)) (node (lf 2886000675) (lf 51132995625029) (lf 68727732019293) (lf 14227767303))) (node (node (node (lf 873787397950718084) (lf 819252) (lf 873787397950718084) (lf 873787397950718084)) (lf 11363716799950764785684) (lf 139103053717709) (lf 3391773)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 69823216672799) (lf 13208400242012121219110) (lf 3424585)) (node (lf 121506572230797) (lf 7315529805) (lf 958515) (lf 3441009)) (node (lf 10847144907794593103878) (lf 48934106488855) (lf 115457138711704186634747998) (lf 10469212184))) (node (node (node (lf 319495) (lf 835638) (lf 319495) (lf 319495)) (lf 94905178124558541550665754) (lf 105785658228184424664121374) (lf 3440941)) (node (node (lf 83418980840616371454885892) (lf 15033172047) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11806492703664705503264) (lf 1941613) (lf 3424597)) (node (lf 6375596055) (lf 647239) (lf 137454121795762) (lf 3416479)) (node (lf 90673421238059478307651596) (lf 48934106505241) (lf 70926889525345) (lf 917528))) (node (node (node (lf 95118293049477) (lf 138550948364346) (lf 95118293049477) (lf 95118293049477)) (lf 33539064504365) (lf 106390194929471084095537232) (lf 3424567)) (node (node (lf 18143619768341) (lf 138552693194836) (lf 18143619768341) (lf 18143619768341)) (lf 55530236715013) (lf 138554371817676) (lf 3277151)) (node (lf 53328528777241) (lf 123159329751244) (lf 8389615675) (lf 11543085063)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 3514795) (lf 10469802012)))) (node (node (node (node (lf 548883) (lf 139649520484396) (lf 548883) (lf 548883)) (lf 3959873587) (lf 105181121517887267174711324) (lf 3227927)) (node (node (lf 5436088337) (lf 14362001475) (lf 5436088337) (lf 5436088337)) (lf 35738356244527) (lf 64328745918501) (lf 3440961)) (node (node (lf 102814874558611) (lf 16912449648) (lf 102814874558611) (lf 102814874558611)) (lf 745549) (lf 70926084186161) (lf 3506535)) (node (lf 55528357404707) (lf 102762974726248130400632900) (lf 114852675792889672658288700) (lf 15033171975))) (node (node (node (lf 2483101701) (lf 17046683700) (lf 2483101701) (lf 2483101701)) (lf 34638307581975) (lf 8265136760400524181660) (lf 3277089)) (node (node (lf 29138736029715) (lf 14227767368) (lf 29138736029715) (lf 29138736029715)) (lf 140200551866527) (lf 7315742763) (lf 3195211)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 974899) (lf 3539313)) (node (lf 10994520702001000833058) (lf 103367511405016791359471638) (lf 115457138711701987074490430) (lf 12482723864))) (node (node (node (lf 13745036271621) (lf 12482773050) (lf 13745036271621) (lf 13745036271621)) (lf 102816351084699) (lf 140202833862871) (lf 3178801)) (node (node (lf 1237015) (lf 1695846) (lf 1237015) (lf 1237015)) (lf 581699) (lf 68726792478765) (lf 3359063)) (node (lf 12819095707) (lf 1695943) (lf 7852564565) (lf 3539325)) (node (lf 129754989961386) (lf 53332287234073) (lf 3162371) (lf 10469408796))) (node (node (node (lf 385041) (lf 589888) (lf 385041) (lf 385041)) (lf 35738221977629) (lf 106390194929469984315408416) (lf 3359035)) (node (node (lf 18143619751945) (lf 14362132566) (lf 18143619751945) (lf 18143619751945)) (lf 97926681079912863791333380) (lf 69826572574827) (lf 3408225)) (node (lf 53328528744465) (lf 6107603027) (lf 8255266875) (lf 1105974)) (node (lf 16040452267) (lf 53332555816989) (lf 3227913) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 548916) (lf 1204357) (lf 1204357)) (lf 3959840787) (lf 121510733455517) (lf 3424537)) (node (node (lf 114359947894924) (lf 819267) (lf 114359947894924) (lf 114359947894924)) (lf 35738356211743) (lf 13134568224772871192612) (lf 3547567)) (node (lf 981886983952621714) (lf 1925325) (lf 13577380161132323242032) (lf 3441003)) (node (lf 55528357404677) (lf 102762974726246480931749908) (lf 139105000063196) (lf 835591))) (node (node (node (lf 4630814725) (lf 1597494) (lf 4630814725) (lf 4630814725)) (lf 11437512780695877238806) (lf 69825498701915) (lf 3227943)) (node (node (lf 29139004497941) (lf 835656) (lf 29139004497941) (lf 29139004497941)) (lf 35738356260897) (lf 109412288176133265261609002) (lf 3342667)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 811091) (lf 3506547)) (node (lf 102816082665643) (lf 118211594469526) (lf 140203706269886) (lf 589848))) (node (node (node (lf 1155085) (lf 12482895930) (lf 1155085) (lf 1155085)) (lf 9224227824150619963546) (lf 140202699579551) (lf 3375413)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 1630403) (lf 68727060930637) (lf 3490135)) (node (lf 1318945) (lf 62127843418185) (lf 8523800663) (lf 3441023)) (node (lf 129754989961356) (lf 6376087579) (lf 3252619) (lf 10469531676))) (node (node (node (lf 1302673) (lf 14362001472) (lf 1302673) (lf 1302673)) (lf 68723839311901) (lf 123709957996704) (lf 3522875)) (node (node (lf 10330573015638421454868) (lf 15033204832) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 56630687899719) (lf 69826572574767) (lf 3514795)) (node (lf 123705863954589) (lf 14430150867) (lf 16980599003) (lf 1105984)) (node (lf 62126769446959) (lf 53332555767885) (lf 3260685) (lf 11543248940)))) (node (node (node (node (lf 1335431) (lf 1695796) (lf 1335431) (lf 1335431)) (lf 33538661834789) (lf 123709890928797) (lf 3162395)) (node (node (lf 5570207763) (lf 917571) (lf 5570207763) (lf 5570207763)) (lf 69823216705591) (lf 61029808365607) (lf 3227975)) (node (lf 85837127663781805736230924) (lf 1053962173398220994) (lf 974965) (lf 3309935)) (node (lf 30239724199971) (lf 117112082825364) (lf 139104060407996) (lf 16912449543))) (node (node (node (lf 107762072780933) (lf 14227767350) (lf 107762072780933) (lf 107762072780933)) (lf 34638710399003) (lf 69825364451415) (lf 3195179)) (node (node (lf 46732801155093) (lf 14227767375) (lf 46732801155093) (lf 46732801155093)) (lf 35738221944865) (lf 16040943843) (lf 3211601)) (node (lf 6375612447) (lf 15906480325) (lf 2056403) (lf 3187075)) (node (lf 1053944579064422562) (lf 48934106603593) (lf 70927023841345) (lf 14362001432))) (node (node (node (lf 9887797112474236461060) (lf 123157785346106) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35738222026805) (lf 1843297) (lf 3506485)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 46734412161093) (lf 68726792233005) (lf 3277149)) (node (lf 53328528793625) (lf 53331750363153) (lf 7986667575) (lf 196615)) (node (lf 4228259887) (lf 14832853203) (lf 3350935) (lf 13892812828))) (node (node (node (lf 927837191354318982) (lf 917568) (lf 927837191354318982) (lf 927837191354318982)) (lf 95509714816837451367415836) (lf 6778806307) (lf 3309885)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 113263053914246) (lf 110621361574202983892762670) (lf 3424613)) (node (lf 1335331) (lf 14430134419) (lf 17114816699) (lf 589831)) (node (lf 62126769446929) (lf 53332555702301) (lf 3260687) (lf 13892943916))))) (node (node (node (node (node (lf 286725) (lf 11543560236) (lf 286725) (lf 286725)) (lf 3959857203) (lf 68725718491165) (lf 3522835)) (node (node (lf 3288473609) (lf 1597519) (lf 3288473609) (lf 3288473609)) (lf 103916332482716) (lf 128658095751330) (lf 3350935)) (node (node (lf 10404369013426501156891) (lf 917606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12101460469257547055112) (lf 62129856946225) (lf 3408231)) (node (lf 6644097059) (lf 51132995624981) (lf 68727732019261) (lf 14228185172))) (node (node (node (lf 1089541) (lf 835636) (lf 1089541) (lf 1089541)) (lf 11363716796102272647188) (lf 121510330736797) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96114251527134608856825886) (lf 13208400238163494748198) (lf 3457353)) (node (lf 88521223348365) (lf 6241755205) (lf 1007735) (lf 3457393)) (node (lf 1400875) (lf 47834326425623) (lf 115457138711704186634747966) (lf 11543085080))) (node (node (node (lf 581639) (lf 917558) (lf 581639) (lf 581639)) (lf 94905178115550791936065562) (lf 105785658223678075989245982) (lf 3457325)) (node (node (lf 117108525670547) (lf 15034081376) (lf 117108525670547) (lf 117108525670547)) (lf 11806492703664571285536) (lf 62129722712165) (lf 3473749)) (node (lf 6375858207) (lf 778319) (lf 8389566565) (lf 3441021)) (node (lf 90673421238059478307602444) (lf 53332287332425) (lf 70926889525313) (lf 16912449560))) (node (node (node (lf 112711552835717) (lf 139650460008506) (lf 112711552835717) (lf 112711552835717)) (lf 33539064504349) (lf 106389051217826615441096736) (lf 3473719)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (lf 55531042086981) (lf 130307833036972) (lf 3318163)) (node (lf 35736342732817) (lf 114912791199888) (lf 8523833451) (lf 425991)) (node (lf 7449600047) (lf 1810525) (lf 3547567) (lf 10469818396)))) (node (node (node (node (lf 548899) (lf 442420) (lf 548899) (lf 548899)) (lf 3691405347) (lf 139103322218715) (lf 3277079)) (node (node (lf 5436219409) (lf 14362894422) (lf 5436219409) (lf 5436219409)) (lf 35738356244511) (lf 59930162274341) (lf 3473729)) (node (node (lf 120409073885339) (lf 17046683760) (lf 120409073885339) (lf 120409073885339)) (lf 876635) (lf 62129722499121) (lf 3539303)) (node (lf 55528894275619) (lf 102762089264516544363790356) (lf 114852675792889672121417788) (lf 15033491552))) (node (node (node (lf 4630585349) (lf 12482723894) (lf 4630585349) (lf 4630585349)) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 3178789)) (node (node (lf 46730922074131) (lf 14362001480) (lf 46730922074131) (lf 46730922074131)) (lf 105015844126878) (lf 7449960547) (lf 3244363)) (node (lf 8117414157133615939732) (lf 6241755149) (lf 1007715) (lf 3359091)) (node (lf 10994736874783114616866) (lf 103367511432038939215052822) (lf 140204511707358) (lf 524312))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (lf 7010609527555859234970) (lf 140202833862815) (lf 3211569)) (node (node (lf 17044108140563) (lf 917583) (lf 17044108140563) (lf 17044108140563)) (lf 680003) (lf 68727060930661) (lf 3408215)) (node (lf 14966579355) (lf 1827023) (lf 7852564533) (lf 3359103)) (node (lf 129753983303820) (lf 1794139) (lf 3187075) (lf 10469425180))) (node (node (node (lf 385055) (lf 647232) (lf 385055) (lf 385055)) (lf 68723839311925) (lf 123709958095056) (lf 3391803)) (node (node (lf 48930482233365) (lf 14362214486) (lf 48930482233365) (lf 48930482233365)) (lf 117111747289221) (lf 62129856929839) (lf 3440993)) (node (lf 53330676293657) (lf 5704933395) (lf 8255135803) (lf 12482723847)) (node (lf 16040583343) (lf 68725718605909) (lf 3326217) (lf 11543150636)))) (node (node (node (node (lf 1335429) (lf 1597492) (lf 1335429) (lf 1335429)) (lf 12550824099) (lf 139103053766813) (lf 3473689)) (node (node (lf 1204243) (lf 1597540) (lf 1204243) (lf 1204243)) (lf 69823350956087) (lf 13134604253569890156580) (lf 3178821)) (node (lf 1286173) (lf 1925327) (lf 111225898279995991998988336) (lf 3457387)) (node (lf 55528894275589) (lf 102762974726248130400518164) (lf 139105000063164) (lf 1106022))) (node (node (node (lf 10000375941) (lf 589878) (lf 10000375941) (lf 10000375941)) (lf 11437512784544503480342) (lf 69825498701911) (lf 3260711)) (node (node (lf 46731190542357) (lf 917576) (lf 46731190542357) (lf 46731190542357)) (lf 70922862583869) (lf 16040960235) (lf 3391821)) (node (lf 1302559) (lf 14832771277) (lf 811059) (lf 3539315)) (node (lf 102815948431523) (lf 122060220711062) (lf 1148555359906676926) (lf 647192))) (node (node (node (lf 24740957921293) (lf 13893058618) (lf 24740957921293) (lf 24740957921293)) (lf 9224218816401005428890) (lf 8265145767599913156766) (lf 3391797)) (node (node (lf 47830836387863) (lf 17046683727) (lf 47830836387863) (lf 47830836387863)) (lf 1728707) (lf 68727060930605) (lf 3539287)) (node (lf 18144022470681) (lf 62128917192781) (lf 8523800631) (lf 3473791)) (node (lf 1433647) (lf 6107586587) (lf 3285391) (lf 13087506460))) (node (node (node (lf 1433745) (lf 15033172032) (lf 1433745) (lf 1433745)) (lf 68723570810925) (lf 123709823778976) (lf 3195197)) (node (node (lf 10330573011789929414664) (lf 15033221216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 98530627489893313900199942) (lf 69826438324327) (lf 3539297)) (node (lf 123705863938193) (lf 14698586323) (lf 16980598971) (lf 1597447)) (node (lf 35737416605713) (lf 68725987057749) (lf 3162383) (lf 11543273516)))) (node (node (node (node (lf 1335443) (lf 14227767348) (lf 1335443) (lf 1335443)) (lf 33538661720085) (lf 139103322218701) (lf 3195163)) (node (node (lf 1812127763) (lf 1597552) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 56631493189671) (lf 3342663)) (node (lf 88521223397525) (lf 1679437) (lf 1007733) (lf 3342703)) (node (lf 56628540137507) (lf 990909030104334484) (lf 2089087) (lf 16912539772))) (node (node (node (lf 1105927) (lf 14362001462) (lf 1105927) (lf 1105927)) (lf 34638576050203) (lf 52232909938719) (lf 3244331)) (node (node (lf 29139004465157) (lf 14228774996) (lf 29139004465157) (lf 29139004465157)) (lf 11806208975238779502624) (lf 16040943787) (lf 3244369)) (node (lf 2080595991) (lf 13758931085) (lf 2056371) (lf 3219847)) (node (lf 1417261) (lf 48934106603545) (lf 70927023743073) (lf 15033171992))) (node (node (node (lf 9887797121270329483268) (lf 12483067962) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35738222026797) (lf 53332690051153) (lf 3522869)) (node (node (lf 47832447049751) (lf 14227898452) (lf 47832447049751) (lf 47832447049751)) (lf 55530505183301) (lf 110016382146554406048989228) (lf 3342685)) (node (lf 53330676293663) (lf 62127843385361) (lf 8523849851) (lf 1105944)) (node (lf 7449485359) (lf 16846135515) (lf 3416479) (lf 116558702215196))) (node (node (node (lf 1187857) (lf 16912449600) (lf 1187857) (lf 1187857)) (lf 103916399599773) (lf 7181492323) (lf 3326269)) (node (node (lf 32437673631771) (lf 835684) (lf 32437673631771) (lf 32437673631771)) (lf 40136939708425) (lf 140203773485231) (lf 3457381)) (node (lf 2617548835) (lf 14698569875) (lf 16846250171) (lf 1105992)) (node (lf 11215908654132681342992) (lf 68725987057693) (lf 3293455) (lf 116559775957036))))) (node (node (node (node (node (lf 548869) (lf 11543642156) (lf 548869) (lf 548869)) (lf 3557187619) (lf 105180088500219139439820828) (lf 3195157)) (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 59930162520101) (lf 3375425)) (node (node (lf 10404369013426501148690) (lf 16912449638) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12101460473106039095304) (lf 70926084202577) (lf 3424615)) (node (lf 124256760709283) (lf 46734814781461) (lf 114852675792889672658419804) (lf 14362001415))) (node (node (node (lf 872488965) (lf 917556) (lf 872488965) (lf 872488965)) (lf 93091568025196665124454420) (lf 139103053717661) (lf 3522845)) (node (node (lf 1220629) (lf 647240) (lf 1220629) (lf 1220629)) (lf 96114251522628260181950494) (lf 1925227) (lf 3490121)) (node (lf 103914654638229) (lf 7315497029) (lf 974947) (lf 3482023)) (node (lf 32438613270563) (lf 103367511432038939215151174) (lf 115457138711704186634616894) (lf 426008))) (node (node (node (lf 1237127) (lf 16912449590) (lf 1237127) (lf 1237127)) (lf 94905178124557991190806554) (lf 123710025195735) (lf 3522861)) (node (node (lf 117108525670533) (lf 819279) (lf 117108525670533) (lf 117108525670533)) (lf 1597507) (lf 68727060930667) (lf 3490133)) (node (lf 12819112095) (lf 909391) (lf 8389566549) (lf 3473789)) (node (lf 130303739125901) (lf 53332287332377) (lf 70926889394241) (lf 17046683672))) (node (node (node (lf 112711552966797) (lf 548928) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860085) (lf 106390194929471084095537184) (lf 3506487)) (node (node (lf 48929945346069) (lf 123159664394326) (lf 48929945346069) (lf 48929945346069)) (lf 55530505150469) (lf 1957999) (lf 3342687)) (node (lf 53330676293661) (lf 1728595) (lf 8523833435) (lf 1105972)) (node (lf 91277957943850287122169894) (lf 53332555817045) (lf 3178761) (lf 10469900316)))) (node (node (node (node (lf 9518817198302440767492) (lf 12482723892) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691405331) (lf 123709890977949) (lf 3375385)) (node (node (lf 10805715085) (lf 15033172035) (lf 10805715085) (lf 10805715085)) (lf 69823350956091) (lf 13134604257418382426180) (lf 3506497)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (lf 12175328519692063703106) (lf 70926083956785) (lf 3359083)) (node (lf 29140078338053) (lf 102762974726248130400632852) (lf 114852565098911132447113276) (lf 819207))) (node (node (node (lf 1409392645) (lf 524342) (lf 1409392645) (lf 1409392645)) (lf 11437512784544503578662) (lf 1826911) (lf 3309861)) (node (node (lf 29139004465171) (lf 15033172040) (lf 29139004465171) (lf 29139004465171)) (lf 139650795946142) (lf 8255299691) (lf 3260747)) (node (lf 8117414157133615939724) (lf 7315496973) (lf 1007699) (lf 3391859)) (node (lf 10994736881380318601250) (lf 122060220809414) (lf 140204511707326) (lf 548888))) (node (node (node (lf 40133852274697) (lf 13087752250) (lf 40133852274697) (lf 40133852274697)) (lf 9224227824150620029098) (lf 140202699612375) (lf 3244337)) (node (node (lf 30238247673875) (lf 1695856) (lf 30238247673875) (lf 30238247673875)) (lf 811075) (lf 62129722662989) (lf 3424599)) (node (lf 12819095703) (lf 1958095) (lf 7852433461) (lf 3383707)) (node (lf 1062952877763674252) (lf 6376104027) (lf 3195139) (lf 102265050841116))) (node (node (node (lf 9961593105864873607174) (lf 1695808) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738221912093) (lf 123709958095008) (lf 3440955)) (node (node (lf 48929945329673) (lf 138552827412566) (lf 48929945329673) (lf 48929945329673)) (lf 112163408068740) (lf 69826572574823) (lf 3473761)) (node (lf 53330676293649) (lf 6107619411) (lf 17114833147) (lf 12483354682)) (node (lf 35737416622125) (lf 51133398294557) (lf 3178765) (lf 11543167020)))) (node (node (node (node (lf 1597573) (lf 589876) (lf 1597573) (lf 1597573)) (lf 12550824083) (lf 123709890928845) (lf 3490073)) (node (node (lf 1543675923) (lf 835651) (lf 1543675923) (lf 1543675923)) (lf 69823350956079) (lf 107598678076771388835266596) (lf 3342661)) (node (lf 85835946946058649289785356) (lf 1794243) (lf 13577380161132323012656) (lf 3309933)) (node (lf 10773132750418740527108) (lf 120960574963908) (lf 139104999932092) (lf 917511))) (node (node (node (lf 13221601413) (lf 647222) (lf 13221601413) (lf 13221601413)) (lf 1531963) (lf 53332690001951) (lf 3309863)) (node (node (lf 29138736029701) (lf 16912449608) (lf 29138736029701) (lf 29138736029701)) (lf 35738356162593) (lf 15906726115) (lf 3457357)) (node (lf 2214846491) (lf 15906513101) (lf 679987) (lf 3252619)) (node (lf 129205167038635) (lf 999917328870719638) (lf 70927023841393) (lf 1695768))) (node (node (node (lf 42334217805837) (lf 116560715481146) (lf 42334217805837) (lf 42334217805837)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 3424565)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 1859779) (lf 68726792429645) (lf 3359067)) (node (lf 35736342749213) (lf 62127843418129) (lf 7986798679) (lf 3506559)) (node (lf 3288719403) (lf 104576584825608357357961242) (lf 3293443) (lf 10469572636))) (node (node (node (lf 1695903) (lf 819264) (lf 1695903) (lf 1695903)) (lf 68723570810909) (lf 6913040483) (lf 3244349)) (node (node (lf 10330573015638421454856) (lf 15033303136) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 98531217785703672605851654) (lf 69826438324271) (lf 3375461)) (node (lf 88521290514576) (lf 14295916691) (lf 17114816747) (lf 1105987)) (node (lf 62126769446957) (lf 53332555767837) (lf 3211535) (lf 11543314476)))) (node (node (node (node (lf 1597587) (lf 14362001460) (lf 1597587) (lf 1597587)) (lf 11363464594523139899412) (lf 123709890863261) (lf 3244315)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823216705567) (lf 61029808136231) (lf 3375433)) (node (lf 121506840682651) (lf 5436448837) (lf 958563) (lf 3375473)) (node (lf 56628540203047) (lf 120960574849172) (lf 69827243663455) (lf 17046683655))) (node (node (node (lf 73735) (lf 15033172022) (lf 73735) (lf 73735)) (lf 94902964506261946789871642) (lf 69825364418591) (lf 3260715)) (node (node (lf 46732801187861) (lf 14362001487) (lf 46732801187861) (lf 46732801187861)) (lf 11806492703664705601584) (lf 15772442795) (lf 3375445)) (node (lf 4228112411) (lf 15906611405) (lf 1859795) (lf 3375485)) (node (lf 33538393350181) (lf 53332287348809) (lf 70927023743041) (lf 819224))) (node (node (node (lf 95117487743109) (lf 12483084346) (lf 95117487743109) (lf 95117487743109)) (lf 35738222026781) (lf 53332690051105) (lf 3359031)) (node (node (lf 84023517546408279781031942) (lf 14227914836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55531042054213) (lf 139104127639725) (lf 3211615)) (node (lf 18143888220177) (lf 62128917192721) (lf 8389615723) (lf 10469212167)) (node (lf 4228243499) (lf 14832853147) (lf 3449251) (lf 117658213859356))) (node (node (node (lf 1140957193) (lf 17046683712) (lf 1140957193) (lf 1140957193)) (lf 139100906021037) (lf 6913024035) (lf 3211583)) (node (node (lf 32437539397651) (lf 917604) (lf 32437539397651) (lf 32437539397651)) (lf 44535120453641) (lf 131407344681134) (lf 3506533)) (node (lf 2885984291) (lf 1744981) (lf 16846119099) (lf 1105999)) (node (lf 11216124826914795126800) (lf 68725718556749) (lf 3326223) (lf 117659287601196))))) (node (node (node (node (node (lf 286739) (lf 138550008840236) (lf 286739) (lf 286739)) (lf 3557187603) (lf 105181121531399715726917660) (lf 3211543)) (node (node (lf 3288604689) (lf 14228676692) (lf 3288604689) (lf 3288604689)) (lf 35738356244535) (lf 55531981545509) (lf 3408193)) (node (node (lf 102815008792731) (lf 17046683750) (lf 102815008792731) (lf 102815008792731)) (lf 12101460473106039078920) (lf 62129856716849) (lf 3457383)) (node (lf 29140078338083) (lf 64327672045589) (lf 114852675792889672658419772) (lf 14362402902))) (node (node (node (lf 1409359877) (lf 16912449588) (lf 1409359877) (lf 1409359877)) (lf 11363716799950764670996) (lf 139103053652125) (lf 3178785)) (node (node (lf 15944596496403) (lf 1695816) (lf 15944596496403) (lf 15944596496403)) (lf 140200551866543) (lf 7449976939) (lf 3162443)) (node (lf 6936696433977169445004) (lf 5167947789) (lf 974931) (lf 3506545)) (node (lf 58826892337187) (lf 103367511432038939215151126) (lf 115457138711704186097745982) (lf 442392))) (node (node (node (lf 1630343) (lf 17046683702) (lf 1630343) (lf 1630343)) (lf 105015911211163) (lf 140202833862875) (lf 3457327)) (node (node (lf 85771907383428) (lf 1695844) (lf 85771907383428) (lf 85771907383428)) (lf 565315) (lf 68726792478821) (lf 3539285)) (node (lf 14966595743) (lf 1712335) (lf 8389566517) (lf 3506557)) (node (lf 103365704237196) (lf 48933972287513) (lf 70926084087873) (lf 94568469331996))) (node (node (node (lf 253969) (lf 1597504) (lf 253969) (lf 253969)) (lf 35738221977645) (lf 106390194929471083827036192) (lf 3522871)) (node (node (lf 18143619768329) (lf 14362116182) (lf 18143619768329) (lf 18143619768329)) (lf 55531042021381) (lf 62129856929895) (lf 3375457)) (node (lf 35736342700049) (lf 5839167571) (lf 8523833403) (lf 442375)) (node (lf 12819226795) (lf 68725987057755) (lf 3211529) (lf 138548935098396)))) (node (node (node (node (lf 1106053) (lf 524340) (lf 1106053) (lf 1106053)) (lf 3959840803) (lf 139103053766869) (lf 3408153)) (node (node (lf 14027071633) (lf 15033983072) (lf 14027071633) (lf 14027071633)) (lf 35738356211759) (lf 13134604257418382426148) (lf 3522881)) (node (lf 981871590655615122) (lf 1794253) (lf 13577380161132323242064) (lf 3391851)) (node (lf 55528894341157) (lf 102762974708232082422267924) (lf 114852675792886373586534460) (lf 1106020))) (node (node (node (lf 2483134469) (lf 548918) (lf 2483134469) (lf 2483134469)) (lf 11437512784544503578646) (lf 53332690034775) (lf 3211559)) (node (node (lf 46732801122323) (lf 819272) (lf 46732801122323) (lf 46732801122323)) (lf 35738356260913) (lf 7181459499) (lf 3293515)) (node (lf 8117414155484147122316) (lf 100344827939109294114897932) (lf 1007667) (lf 3424627)) (node (lf 96218878664867) (lf 122060220809366) (lf 140204511576254) (lf 1597464))) (node (node (node (lf 9740205138888510980100) (lf 12482838586) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9224227824150620029082) (lf 122610245099679) (lf 3309873)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 1614019) (lf 62129722662957) (lf 3473751)) (node (lf 14966579351) (lf 1712209) (lf 8523800679) (lf 3408255)) (node (lf 1062952877763674252) (lf 6241869851) (lf 3227907) (lf 10469507100))) (node (node (node (lf 1187975) (lf 14227767360) (lf 1187975) (lf 1187975)) (lf 68723839311917) (lf 1013431976714698912) (lf 3506491)) (node (node (lf 10330320810210796666888) (lf 139652339056726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1630279) (lf 62129856897071) (lf 3490145)) (node (lf 87046200935750735069642768) (lf 5839151123) (lf 16980599019) (lf 524295)) (node (lf 62125695688749) (lf 68725718605853) (lf 3195149) (lf 102266124582956)))) (node (node (node (node (lf 1204359) (lf 647220) (lf 1204359) (lf 1204359)) (lf 102266595197074) (lf 139103322218709) (lf 3522841)) (node (node (lf 1812111379) (lf 1597542) (lf 1812111379) (lf 1812111379)) (lf 69823350956063) (lf 13134604257418382180388) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 1925315) (lf 13577380161132188794928) (lf 3285391)) (node (lf 10773348923200854310916) (lf 120960574963860) (lf 1139548160517701820) (lf 1106032))) (node (node (node (lf 13221666949) (lf 1695798) (lf 13221666949) (lf 13221666949)) (lf 34638710399019) (lf 69825498701855) (lf 3326247)) (node (node (lf 46730922074117) (lf 17046683720) (lf 46730922074117) (lf 46730922074117)) (lf 70922862583857) (lf 15906726059) (lf 3178833)) (node (lf 4228128799) (lf 14832738501) (lf 111830139851395718072385586) (lf 3449251)) (node (lf 129205167022243) (lf 53332287348821) (lf 70927023841377) (lf 14227767320))) (node (node (node (lf 9887652997286160605188) (lf 117660227125306) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1548349) (lf 9371950412022486253726) (lf 3473717)) (node (node (lf 30238650327059) (lf 117661971955796) (lf 30238650327059) (lf 30238650327059)) (lf 1613893) (lf 68726792429613) (lf 3244381)) (node (lf 35736342749209) (lf 62128917192777) (lf 7986798647) (lf 3539327)) (node (lf 3288719399) (lf 14967087323) (lf 3326211) (lf 10469629980))) (node (node (node (lf 1695919) (lf 835648) (lf 1695919) (lf 1695919)) (lf 95509714830349899919622172) (lf 7181475939) (lf 3277117)) (node (node (lf 10330573015638421438472) (lf 138553498501216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 98531217821735768159698950) (lf 110620845065368920025317422) (lf 3391845)) (node (lf 123156108132496) (lf 14698602707) (lf 17114816731) (lf 1597575)) (node (lf 62125695672337) (lf 68725987057741) (lf 3244303) (lf 11543371820)))) (node (node (node (node (lf 1597603) (lf 15033172020) (lf 1597603) (lf 1597603)) (lf 11363716799950764785700) (lf 139103322218653) (lf 3277083)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 69823216672815) (lf 13208400242012121219142) (lf 3408201)) (node (lf 121506572230805) (lf 6241787981) (lf 958547) (lf 3408241)) (node (lf 10846928735012479320070) (lf 1761367) (lf 69826438225983) (lf 17046757502))) (node (node (node (lf 188423) (lf 819254) (lf 188423) (lf 188423)) (lf 94905178124558541550665770) (lf 105784551419033653416149022) (lf 3309867)) (node (node (lf 46732801122309) (lf 14362992726) (lf 46732801122309) (lf 46732801122309)) (lf 11806492703664705601568) (lf 9224444023324234498218) (lf 3391829)) (node (lf 4228112407) (lf 663631) (lf 1728691) (lf 3391869)) (node (lf 90673421238059478307651620) (lf 53332287348761) (lf 70927023611969) (lf 835608))) (node (node (node (lf 95118293082253) (lf 12483166266) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311931) (lf 53332555800657) (lf 3408183)) (node (node (lf 86871553228934) (lf 14227996756) (lf 86871553228934) (lf 86871553228934)) (lf 46734143692805) (lf 139104127393965) (lf 3244383)) (node (lf 35736342732825) (lf 101553901283135817486237712) (lf 8389615707) (lf 10470088732)) (node (lf 4228243495) (lf 14967070875) (lf 3482023) (lf 123155772080156))) (node (node (node (lf 2214731789) (lf 589891) (lf 2214731789) (lf 2214731789)) (lf 139100906021021) (lf 7181459491) (lf 3244351)) (node (node (lf 50031738724379) (lf 16912449636) (lf 50031738724379) (lf 50031738724379)) (lf 44535120437257) (lf 139654017433774) (lf 3539301)) (node (lf 6644080675) (lf 48933972369477) (lf 2072701) (lf 1695879)) (node (lf 1466419) (lf 51132995575837) (lf 3358995) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p2215267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x272c3cf85710a720e5451c82eb06620494063846b013e051c22b82f90761194e2b6856f114623544e585df11c624ac29c861786720e522f1c5e30c2d176e2b688290ada24044838475121628f446a856f1146177c471892b139615cc4318539143a152c51f899d072e28ec423887d0ca60a1c2e385db0d0e0afa2fac5f500d928fe2a585730ada218c10188d50ade228c2ef88e31256272c29c84c109be0ce4404839b031e029451f848e948b257407b4a4385e2290623a849e947f24c41124a3d82a215b446a856f1146177c471892b13961f1443e816b147223e251dc0a504ae25244144a398a7211cc19883948223052c0884a3780ca073a51ac97b08d128861ab846892b709744ad46ab8d560c324adc15f057d1afe4ad86be923311d424645df8ada20a42a688a311aa272c48c84c109be288448088090cae063c2ef86fb146222da519c45d01e128c616e8496945f0f140b580f0945302f4513c3f5144524662b6856f0ae6218c45188d5139620a450e89010a9a080c51380bd0fd224642cc82811012063c10f86570bbe1bec45b82dd1012284c267890a944f15b42b7857310c6228c46a89cb105228744808a290fd224642cc8281144d28b623a84cf091d289e2a682030442195c2ef86fb144d28ae2498531071d28a62b6856f0ae6218c45188d5139620a450e890110fa22dc514815f0f8928a616e854d0406088432b85df0df6194c2ed8687120e242c4238475050e26bc2468509057d288e1e18a22944f20242a688b712160b742678a12944b0b744cd4a2385ba0e2a510c5730ada218c10188a311aa272c2b784df143a24044a78808943f02e41c74a1d91aa228c12b826304c21fa440489191437137c2cc46ad8db2174e18685d30d59286603281d08c2b1bc430a4937926e184250bc27d036a073a50ac1f509a6170c4a14a13891a125c23a818f1005250e2b082870b0e250c15e4a11807e01041184a0f891e14ac2c349ad8a8626b24b1c52f0a52258a506c2930b7a0af2505c5c502d625fc2c346a786a60d7418680590d4e1ce42f64a09882e0e72503c54d0172089a364c74d0d9128162a38273043d280e19e84b70631280603682a50d0317e438b8680888b11141bb83ac93ff0a4c15e495992b219a24fec9390e79172e2e586a7061927ee27684330b4d27e61018259043d27de23a848e93eb08bc11680d9033a066c49a49f38e7617324f8c1f906ba145a4f7c55b0b0d27b639b874293d7020c04082c093d30d9c1d345a981720f1c1108535071d169e2d485230b4d279e2b3823e935314a429785a48d8b24c410f46c18e86178639b86c08bbb195432c85dd0bc21d0c36289a893cb154c14c822e93c713040e649e18a5e16224efc36907d60e424eec4ed0a1d26de4d085168d531aa418646238bc2188a4cac9b7058614844ca49db84b621824d7c259135d276615382a900f1275e22485ae93ab06cc12949d386e20e5a4e8c4330b4926ee1278253028a26ea4e7c27f0b29273629e8396939715bc2b883189393099c12c87ee938f25bc39e498b8b820fcc234470193161c024e2c957071d270e13587c2938315342a388e0937f099c1358806937b26c440d8549104126ee0f380789373264c16146218e8218824dbc2c31326089a0bac46b08e6051c0ba49b586720cdc2c849b38ada16424d8c54b0a9a236a4d7c287057526b62ad84d70b0d26ae2b0858893530e442968588934f1ba423349a58e4a1d124d1c6fb0e4a1b0a312c5e30c49190e392864293431c7c37bc7410ded267e2ee86ea933b164c2cc856f1255266e1b3838e933311d443b461b8e76186a320c6550e6e19024bcc46912f21afa4cbc6570bbe1bec2494995843a264e48f86868c731cec31c4887910e00824c8c783117601e237cc7370df1263e426876d004118f638b863c8c671c5c319496392c60af24c6c96f0dcd043e0a5810e93171d3438e49898b7a22ca32ec0f10cba1d34306498780da0c342fa873b0d51261620c8396930710942ca4981882e0e5a4bfc943058525f6232897b8d1a1bbe37886ee8e7f119439f89798e821ba24bbc371076125d64a0871e92e725bc38e49638b461d2e4b1874a8e0b1cdc38246678bc6199a4b8c3f502ca11924b7c74d0e9525b638287370ea125ae21285968cc31cdc33049698ea21cdc366496786e615024b2c4c10b25258e3a6868492c3178c32d495f86e20eb24aec65312b71d0430749598e9a1cf24abc94b0cb11cae395853692ab01b402785f30e7217924a9c05f03a117f634d85d980da17642fe495184e6253e0c7821e8b1b080c2c68221129b248c3a1494b8bc21b124a4c203044125160b58944928f250c15f4945857e16244a1c68712831d0439f493f86f6150249ec74d0e0124ee34289398e9a197249bc7370d1124d6006806d0b9a1cec2fa45d1801a173e2e885ce9267123c498c657125f1c9437d492d84020882347c5e30d1d24ae2078421063124a63a086be80e301c403982aa924f003418685cf0e6a1aaa492c4170b21248e2ee8654924315842c3491f8e82194a48ec5f30e7219222bac5750aee0c6248dc17302e201e218bc31700410e4e2ac80d5077e0ea21c5c38b0a3e0e4a48cc413084e0c6248bc19d09de128248ac0db086a0a44489c3a70a6a08ba1fcc35307f211a2488c3e9085e1192487c1f50579) (q (ReplayFast.packedGroup 6 0x15bc2b884df0029226e2608516912f007c00e872c912716542cc856f0ae2137c447c01f003a263a445c01f003a1c3239cc01f0e71221e4d28733050a220e21685ae9103199436883a885ef0d042fe82f690cf07d428b425b90ce1f1c12d87cc90cf097413687ee906324dc07b48138aa608b23e9c27b00be071a3d7c539072d1e7e478818b0f2f2234460878912691e4e0f884c5130d1e3e13d89528f0f1764372478389c207423bfc1b30c3a007a3bec215152e00723bdc2010eb608843bbc91f0cbd1dd62be83e0862b085410983148ee7081410385d08ee3163c2c383ef08061574355410d821a1d7e10982528eb70804117474d840208b2086c57d062a04343a0c21504a5043608683148e7722ec0d981b5002a1ce600e871287370b3c1cd47378b92174431586ab09aa065a39ac01d0e451cce2ac8a3880431e5c01047318f161cc2397c79b0e5d1cb63ad872c8e4b1da439247238ee21c8a38bc7650e2d1c4e3c188868e231e1c389470f8f261c42386c75f0e1d1bc63c7870c8dc71e7c37846a98ef61b8a18cc77f06311a0e3be86a8807700ec34142c58eea0b12168c34905a10bde1a082f685eb0d0417a42f386820bca17bc2c905ed0bd616482f485e70b2417943198eee0c6200fc01f0631005600a8318803b007418c402191360082398c88f00411cbe44f80208e5b1ebc010472590620082391c86700411c5e40980208e27222c0104711912e0082387c7d300411c3644980208de3228c01046e391020082354c88300411a0e3b98020862b0c5401042c5858a0082169c2d300410b3e167802085ab0b5401045d78d06175a33dc6830cf518de34186368bd71a0c2f5430d8dc60c32036c6e300d90036371800c8be31c5c2f846318e6a18c2304c7350c111a6639a86988d231cec35445cd8e761732339c73b0ce5181639d86048bdf1cec2f745f38e7217ca30cc7390c310276348809c8c8b1a4432246b38e6e1aca350c7370d411abe3a086ae8c031d0430045ff8e8217fa2fbc7410bed19ae3a0866a8da31bc436846a58de21a92301c7250c050cbe392832e83cb1c940f247078e4a1c8a36ac7250e0d1a8e39286a28c8f1d3432343d58e9a0f522fdc74d0bf514de39885368d6b1ccc29b46b38e5e14da357c72d0a6d12c638884b08c8f1c3425846038e2612c2300c70f09610f5636a83d4865f1ad419745ff8d660cba186c6af0619079632381e4813b180c04e45fb8bfe02722fbc601013901b62fd806c8be717cc03645d58bee01b2006c5d50019175e2eb800c93eb15544fa4a7d8aaa29f2524c03f14911a9e19f86a69457152451545a98a9a16a248ac5591229294e2a48a529427152c5094a1584de28522eec5450bb9255601e895494730eec5524a318a9228c250bc415147127c62e389f093f716ec4fd49178aae245a4a8c54312a126ae2a389aa9293151c4a449e589ba285a4efc54513bd13fe10489e4833f01040cf41a1808206821afc33f06bd0ba616382e889ef0d1427b44f9868a13e2221c343088510fe1a1843e88830d0c220404f807a013a17bc04305ed0bd602182f485e7010c17940dd807e03721b1c34706c50d861a3836081bf011406f44fd869a13f222ac34b08a90bb616782ec89070d3427f445385aa120a17cc34b08a50b4616882f8955713b4554c47509412a9e224846c954b0d9c06a83a684a3094403649f3801a27cc30345f9880217e22e6c5cd00192a8e21685b28ce31a4433846698e9a19a2395c74d0e552a860808242953f06cc126461d8af609322e7c101001a173c30e4a9d848e071a54dc42d07590f6e1ed83d70b5d28f651e8220953316244a68226947728ec2c44a978af606d41264a958af612cc2d64439887a10e44c34385870a0e22340c06d0be61ce4313465589da21722fcc54704ea02f432a453b8ab61622151c2a30d0201b2128c7170bf1092e128853b04950f761ed83dd049d2a4e2ad85a48cb71a44100865b0441073e03081ce870b14c41c2849295230d9c1c64a8f814a0882546c5890a5a0e224f6c3670751213626b84d311f9195632a82208aeb15e442685748cab19544f685889517032421683ae951306cc0e34a8783660612542c36d085e0e92541c7430b092a062ad85b70b49172639c85c9001929fe0eb822c8bd31cd42f44a7d85e20c041d286c90d39267e23286cd933e1b32501c53905a616542c983d9140529ee10080b114d129e606a820114d129de4778559108d29d64238557120d29ce2a5890094cb15345324a71927a1cf2537c22114db255c1c64a6b84d621f2358c6b10619278629089e094d308844ae80ee94cf24ec15f4a65878a02e45304a6381ea24dc1614a6181ee297e4ae822094bb080c12c8220943f153450f4a5b86b20c124d5c2651355296612f892094af0d74041851694ab194c2474a5386ce0ee416e838f13461232528c28704120aec527c93b13492936296838c949708045024a4981a2033449a494384be250a523c20104452526132894892330b7448c4a3f844628f629a838c94771b041c6499d933a242a50ec587139725d428b49a581aa1564117499d89962402495c4cb091907ee0fd891d923a01b237dc48d0ca7269437d46118a86132c2c345db8e6e184222bc56d0bb623e42ef88e30a7226042b688a311aa177c4718653133a176c47c856f1256) (ReplayFast.packedGroup 6 0x20320dcc17510aa216c03984c11092214c20d841f0816223c26e87ef04b6213c16e81b90dfe1ebe509880c83732e5c4b0880d0f5202e40c7822682eb216c03984c1172e214c20b81750b2a095c406882b0f52213c42e820108ea06e416b833905da12340088013006e1bfc10b89cd12c2259c10f888f031e13743f741b98aae080420b8b9714120e54052836506e2088442b865101aa0f041788b3282eb214c29c85710ade0e5419c888e80e7214c5d28bad10aa105c2c885390ae215bc3d78395111e0bac19d8331142e04940ba80c7050601cc00d81b903952eb642d8849101a2eb442b8ba510ba2ebe12b876d10561ea442f884f05a208042ab83c705ba053454b8b7710c619643a785bd09da0a4c4a585a30a5a287a5d6cba5109e2b843d44bab8d7e03c25d4c72b0ca12b861dc82dd06ce2e5c57087cd0166057c4cd86c70bc603c406a882a95c3095c140880d0fde063c5704ba785ba213a5d2c8530b2616642b8856f0836223a570cae1140d2e8e2b7888e97232e8c44984dd17212e8e2c985990ade2e425d0c3a7159203c25cfc91714912e46429840f17212e760b080f097371b443844b99882e16525cbc85b0a9620325cac469158b2b1428b4b938a7e0e5a5c8c421111d25d62c589750a252e3e415856110892e36359874297170a440ad82be971309ac12f880c970f255c1104a6582d629925c2c7070d152e0e2e6869705e520c605a8995058600a44184b75816a2dd407b860f123e24a41118031143d2e062a5819304452dd6014802b16e92dfe5be872f153f084c54f4b7d842a04241274b5b934a2d6c3994b7b8aa602f45bd4b258b7e2c925b3c95f085a03c45b3846696f709a4149877a96f30804149822e829b11241d683b30a720de44eb814d01bd140616e854908ea0f1c2aa82f114a6266c35e86c3127a1a8c24f850106012dde48f89290b512dd64e282228bdf10b40a8846c827b045c08c813d00b617bc2fa45fd8bfa0bca331c6d50cc52dce01b82ec96e314bc2d14b6f86da0dbc493443b87520eac1b785d10d5610ec2ea4b6d81a6033c49a4b6b841608342e6499f878a267c399497f92fe163a4b9c9730a1d2da64f789750a212d9e2ed86ea96cb24bc3a2858696c7154421985a096c3161c4ba850e96bf0f0c1c58aeb05b2261a5abc54506d20fac5ab858896bb10b41d24b5b8da219924cdc3bb13352d662a283c507e62d642c24a9187762a42255c4ab0e5503ee07d8153022d25162a283f312892d663a185e107152d5e3a185e107112d164608b4496ab0dac1c74b53885a2a4a5a6c28b169a0afa5a8c20f08f21aba5a7c21106d61aba5a6c13504812d2e23b848c95431aac23c85d08e2b14d41b58aa089b7097c132880e861b136c1868714969313d42d14b478f3a22844c34b458f1222344c346ad82ce0b0a202c6ad08092d0e1fe84d10b092d0619f834308c12cfe16582c707112cf6508876696772b7c584898696732314448878d130d2cde0b38ada966b013407b4b338d920ea2598c1670ba92cbe29685690ad62c2c3584b2d82ae0afa595c4cd0986122c35885d706d602ac1c74b2992de11b4593c42d0b492c960b582be8e7322ec39c48978ae215bc3da8015112d2c8e2b78571113d2c8626f88cd003e005400e80208e6b1cd43f84b1f84062a5a58ec4dd15592c6e150829f0be92c663b986aa912f1ed42b78571112d279e28b89e706ba17d258bc25d160b059415f43d5960a0e3458583d4962b0f942324b13807e00f407a4b11867e0d1428a4b0f863e0c741c542d585a60b542a04679801a19e2586c33f0686119a585c38d06460e3a1eac5d30db2101a07fc36901fe0fb458283d496130b2c163838e960f055c14582be8283055c0a080f0960b0da41e6838c960702e452e4b018866037257fc36907ca10c41ea4afd86ce0dac4f9c9f301b92bee1a283430b412ae616582cd0e55279e28b851106a62ae2319c567053613c42d141e18ace154c1438209057e1a1449c866912de13fc11689e704822bd42d285a3019a03440f0818107a204040d086330c3d2be62a680b915cb09645724af7899a1aaa57ac28d15812bce562851495e313b42a785a095df119c28385a695db130c23b848e95d70da41f2838c95d313a426185108e73005439c4ae786ba119a44fc86d113d2b9652e828d15b12b8e4c982bc911700544454ae18cb2252c50f4adf807e00f40794add8502224a56dca5d04b226e256cc993057d2b5e21b80dc95ab0a5414b85d48d3f1bdc34f4ad38ace0a344e84aad90322ab2568c4b309f92b3e0b5815f0fbd2b3641b801f002a00743924acb86ce0f1451783a715931b243064ac793421442562c6ef0e4d2b0e1e280b307ea0e32560c5670d312afe2d0896907492af61f283f10d612aee2b3828d057a1d2c34c4ab989d21a424e8c55113a11a662a784ed0b450bd62ea869905e928ce06a8367078a194432c86c90c2a252c5194ab788ea128a519c73314660e32447c015111d2ad603682510c7e187c0d5810104892ace2188437130d2ac61b580cd0bf52abe1b5838c955b007c00e80150e2d227e00f801d002a1c8a39ac5950ae2166426f84dd10da227c00f8734954b0fc4234489390a6224a54bc54d0172088251cc4cf1461263e35186129127227c449495386a6261a451c00d0c7e06aa44fc5950b32))) (q (ReplayFast.packedGroup 6 0x2e5c3b6876b1096214442a895310b22d4c42e82d110be213c424880d0aae05340fc81f11712215c2fa8bfd03362f8415a8a79016a02a42e64be181aa08044d2877b0cbe02d448f8bd896a71014431496d92da290a202c82b0aa6215442c8bd10f5201cc4308b9710962144424880d17120a4c10083cd10ae0dc45f0877b0442032432883af12de2d4a1e6c2010aa6156c06a89a50ef6197c33080b112821d444f785891526168c1e68329094e10125e8c07310c22fac424495380e6218460687a9109201cc4308b8910562034100816b14f62e5c3b5884b10a2254c42b855901aa0efc53c80f5016a18343078939123e2694118821f051e05ec5ec81f910bd254e53d837112a603241d7842d17a2217a3a5c74b16492f46039886110922e245cb876b109621440fc81f117a230445f7879297a31d243a389610dde2f42608c5870b1e2f4c2af83f7130d2f46415880d040201cc430884917121ea40b58b97044203945e849538f5221240398861171220ac406820102d62e5c53480a5072e0f8c608860f12a603d2608c07310c22e5c4a08c0f978a163a602c1f90f2713443c94a7b8f5220ac0398861172e0344602885714f62164424880d052217145c4820117162994342868710aa24e448f894106e21d6c2918bde981b170442f4c0b88d20d5c42f4a7b980a215c3d48a7b02ae212253dc82b0f5203443d4882b00e621845cb8849101a2e241008a6914f6029405c87cd10aa10644e94c0590563014604c2011019301641585590f520344601860d180a269433286d1181203cc07a80a502b2054c09c88590f9a2d6c1d3885506ca2612604c7a9180f0f044274c0590560a444244c03905615643d480d112721b244d28143109e0f0442e82f10755300636483aa97bf08845ef858897ff24e449e82310946032417783b097fb155c06a83c105e22ff41d485350a6208c433184a297fb155c36986cf0cce1b54118853309452fee0b583c507e611925fcc53507512fde2d2898d08c92fd61b8895f12ee2ee40a7839707ae11525f9c55701aa0bc44f64bf1815602dc2e64be787d6261a34fc48d0d3e0c02542c55f150a2f9c2c44bc580e621845e2885e97df0f9c5f6c55f0b112fa62c4858706520f9c35549cb8b86145c4e58a1d0e520f9c1fb855d0d1e2fa25f5c5c310bd2fa615e82c317160a3c0b6898697cf25043654be58daa1b0a5f1c2f107512f8605280b1130a1f325efc0a507c60e5a5eec227043e2f6e05a877297b317d42ea85cd0ee602a411045758a2e14441a784e508e616b420a85749397272c2c74a6d817229b43a4874312c2178451e4a6d817227842c48a970a5a29b20dcc85b00e6218442f84cb03712f5e14a8297130d2f4e2628bd297ab07c43c9898717a715742c34bd19776213a5e7c4f109d2261a39fc73f0b112a064b78a80979b258410f4ae195c21ba25e5c4cb14392f2642e8919109d262e42e807310c22e5c3b6884f05a2216c2658475131621544af8371085a2eec37486f7128212342c782d707c60e524c5c4cb06ae24644c586ef0df929c62658a4314e227ba5e3c2f1060929062a784ed1481290e2a884ed14852f16265885a97870e5c1f1858897830b5c2464bbf84de0af25decb9b07552eee1ab84668cbb19743ad4bb987620eb40a7809f01bd2e8e5d18b24976f1a64295849e976b141c44985630b45195633286610da21d4432a4bb392f6119a02cc5f30bda01625d8c2c1170a144a56ec56315b92ebe1b383a48d3b24f434e4bad852a07c41604af789862bda579c35d02da07e45794b9186e20e525b3c4ed0d32169c2b18ab295bb15944c346738bea19cc13c4a5f81920eca519c531093d285e207839692a70f24427489386ba254a447c0d5077e269429a83a680e701cc42f47278a62125232ac3a70a5a2742039c07310b2213c1ab88490caa07d43f785c70f522034415816b0792223c100872710aa2a5c32c86ef08d20f8c1fa8add0f991c9e424865503ea1fbc3d4880d105601cc42c884f07921c9c42b816b06ae171c3b68b9105021f3416880b112ee03245b347278402223c424807310b205ac5cb80d50e4e21545c882810f9a02c452f80f08e4f080405c8a33152d195640687a9111e01cc42c884f06ae21242e3816b07921c9c161868d0dde11a41f188930982164422b86550a29224e03988591092171c427835702d60f243938516911f212412b826913921f3450b84dd111d1c9e424807310b21ca4393868f0dde0b0c234825713920f8c4494af395e6119a5d3c5ab0b5a10b4142846712f60b0234ac2e90bae1a525d2c165017a0b0c5d1c99304412d8e26785108d7f1afc517488f90a6224c26f888e9667224c3f74ae192520e32380c701093d1c2624f87090e0a1b443a883a50a5a2d8a4eec5bb13b9285e42985990b26104c2138ba2939b140c24746798cf209da4d1c367071a259e1d289290d95223e209888e8f5f247c54b425b81721dea0dcc85d109e11d41b38b97077206e416e83e3091a268c1c441b987720bc42aa8367172e11d416e848d0dea1bf436486a5074a0c042168175869e11aa039c84910b605d442a8073101a1ea4427885d15c22ebc42b4073837205d442a885b00e613044248853112616543f785710bbe15bc447833510be11cc0fa85bd02a2096c34386f7174e1eba12dc2c304ce) (q (ReplayFast.packedGroup 6 0x15145464979878e25e2579c5c715e52dfe13d8b7e96df0b2c5b74afd807e2bf25a3c8d3168d1dfe109877e94f316d453c4bf387722fca5fdc5c517f52eb62de8bac96af157c5ab4b7b8a9a2dea5a1c54516852c0e2a68b0295630834558476b8a861daa57fc56515fd2b4e2df8ad295eb16f457a42f780860bda617c805164313745904c1f91aa005460f46b5934a199c35a4be597ca0e3a616c35902d20c144c7c98f01e930ae0da825298530964143877a984f17042c54b9d81aa0efc5ce430186ae0c02533ca670e9924de49b80f0984b152c17081930925301e2698c0698470bc41e080f10c1a183c364891f0752308628f8220983f235400f801d0dc5307640a8a271039222e4578a2711cd142e285888a98370f142a685c507e609ac5364c19850213742cc4c1788662d6a10ec21d0a42089a519c2f11465305604480870a2528ce364893d14660ea24b9c9730b4d17f62dd84ed145a304437a86f906ba24f43908a410bfa133c0f785109827134c47f448b8316122a608c4cf145a27764d089dc981f031438b4c0d8dfa1bbc5dd4c0b88662eea516c54b031e28b2604c9d316e60e52513c4ed0b761c224bcc16107ea25e40598a26980f25042c54c0384f6042409746cd8d9a0eaa5f7c5430ed62fa25f6c2db05c2249a5f5c5c10b8621ca5f0c3a90da214da5dec55705e203545de849e85a3011c16847018e02143a48cc5491231141616e854908ea246437a869f127a141424f4a8d925225045464bd187320e5c16b83e3091a194c2c54b9b87320e5c19b82ec96cb2e6c1d44ad98a5a0ea22c7c4cb16ca2b622c5c58f0a36162a5e4c4c10a252a860b283f515412f162a184cb16d129e62a18a789787268424749ad84de26b251dc54514752e5e43881f50ff92d4e43781f50ff52c6e43b81f5100529e62658a7915b12b862a3854310412b662a184cb13ed2aee2a98b1b0bea10dc2d24aa195c2119253dc34d069616aa4ffc9ff14de23641df88d694df0f141dd88e493ff1edc3dd83b70f71262e16582c70721222e44985070c8d217e0b682b5047e05f40ea893490bb16fc4e8485b84a2187c4c381010ad2090242bc0b5009603da2bbc4470aee16ba42ac5bb10f1214e2e285c71211214605e80b10f6d213e13a826910f5212e05882208fb31f64445470985e215441de84330e1214ac2988abe8f2716f455d43e186ca14b459383e086f7079c0c24217803e085a050c37b01420f823b6c54d14dd085e00e80150632085c16a476b8aba131c2c34729871e1816298848c8917122c5958369071d126e1f4843108c911861ab846088ff11dc55043ef87de2fb222fc52f0b0d10161cb8395014a0b5c4cb82268287076423484650116050c2ea4393822a04641e781048373062c0c987730b9a02b411040ed83161742074c0850102119a039c35712a9009e3d4882b00e621845cb845f004e154c424880d171216e4149820101ce096c3ad840512721a1459240e781c6039c56c8220804f01cc4308a7b10c6212422f87a9105601cc4308b970eda1dac425885101d2020c013885914fa2f4442b8bc50ab2035442e885f109e20345fe819b05e207c41e0804b01da161c29683a90da625843338bd905221d6a076c82b04021ea45cb876b1096214439e8749180603064b08bd8804f20ac604885110961dac5cb807310c220ac074845f01061ea40b580c1004e06e42ba874912c203b20dcc07310c217143d4816b172e0afc343891f01db088440640c18b8a197c49c89410d0a15d415f402788be009c3d480ed00e621842e2816b01d2020c415876b10a206e439e87490e8e1a3c4b086ef17160afc14785d90bea17544aa8631181618143d4845f01c6009c052882b00e621845cb876b109621441f183f307f60f9c1fb88550d6215744e988570ab208c41c9836f018217340bd821e87271564364872b0726126c23f81a083731ea422f80e3014a01cc43085c5010620ac5cb876b109621440dc88550aea269411788570a460dc45e145758b8a0a3c14885d90be619242ba83e707ee2f5435881fd0cb7157426485868aeb17cc32485890b1e15742af8793130e13640fe41b980e621845cb83f3181d03a6074868b0e0e1a1c37b845f172e2f445e2885d10be216c42784750a2e0bfc24640e988be1ea4415807310c22e5c429895310b206e442a8bd105860af45e2815101d20a1442f8575101a196c394495382d6171416141b98eda29f40dc885688bf1ea4415807310c21db44a988491712117c4c5885716a621544068201152e248c34489ff14fa218a4ffc5b913fd2d4e4c5885708be11643b6837d16a629f6168814c931701cc430884917d61ea4603882b0f52035422f807310c221245c4895314c605440af87cd131603cc0528bc910aa10644c2839d06ca0b5c2368473085a0d3c42e8a7d109d2f260dc845e9317117c039886110922e244a9882b0c26176c3838689057a0a141498863131606e442a498b90a62f142ba885e88bf01cc43088491712254c3d4882b10b205ac2e282c30d12176c22f885701aa0efc07a445f80e6218442488590b8a1ea40b58b8912a620ac5cb876b109621445e2885f12fe272c22f898a92a701cc430895314f72e24424495390b6254c3d4880d1056080454b8657125e2e5c5e28bc894f3194c4f7495394f61ea4415807310c2) (ReplayFast.packedGroup 6 0x30c2119c0a5017208ca32ac5bd12110d2e2b98596863f119418f8466868f109420784210fb108ce47689d311c101de1468076832b0b7450f407784b20afa03ac07711a20d1c1a58195118601d411988ba80eb232403a87b5119a231c4538501017220620cac19511910d362198654832b01d40ca834c890724644d0850e80eb01d445f434989060b0203ac349069601d253dc6f7145927762668ab291ab18c456a48a383162f62436c267121d180e2748602906f05b4409c1f905851fe6014895480ef01dc436462d81aa096a0cacc7d11990036006862d03291d7e17883a48d830f3c602407780ee23543608293106d1b0640c807711aa2334360855b0a8e23342e181ef0e7a25bc34c88c88d83132c463464182f624d22fec4d10b1516c626884030b1512fe0be88a2817702ec10e407580ea0eb206fc54505ba132c1c486c10b0901d61a480750696037a241cb850a29120626686b0869b01dc46a40df87660de406f407780ee01d41a5834d0b6229ec2bc82aa86f70a1c58b42ad84d22c12119c41708d507de37b891883df09ac1194095812a08c20dbc2010526204a0c2c641037d04860268306823b31ec090886d030a047443e418590ee13b42b9827f18c221cc2dd880f10ca21ac3b780130fe220b4156839f036e061418d8875145a2b1c60886f503ee07bc1ab896f0bfa0a845b341b78b3609fc2b98213090206dc3af824d020e0dea156c59b0ae609fc6308c5e824331ec15681208627104c61842ad8b3615cc13f821313ba165c2138413055a061424081b7097e120c12642ad8b360c4c03a8077103223244638acd055a1b1454f87f893bb15cc13f8c6109822b8c46488c3139e109445d88c7114e24641ab89dc939f15cc4e74c7d944e229a630c41f0b29120e0f5848295c7084c2b9827f15c606140db824d0ebe041c240859b06f52c6e13f8c6095c709fc2b9833c9407246440a49b786ae26da445c1f5158d0d8647d888b11e10616009827f0ae6007c20984e30b2d048663d85731406004c0c28901023b15cc501827f0426006462b85930b2a107c209801f036e12dc3af89d9023a04841b04a03869a0d2c2d588d4830b31ec13f85730426061440188231636241c133818f0a96315c2c9859509c6107c25b88f3050a171c4208ae318f1061663d827f0ae631f45018c570b26138c2408184940720a43628808830b31ec63e8a030d8a06144044a03830a20a2362c2670a960804516818f0d8906162b982130a8209fc53d8a0303090d861b0809098fb09fc2b9821310161fb4423826703ea28b462b86ff0b261654271868f083e12dc41e82850b8e0af2563c4cf158d31ee47f887b120a209c4688013100e28b437f89610a96063c1338c7910892b1e5638a2c98f3080410f4c7786ae143a63ac13f01e12a26544890b0b7221e2639c8db01721ef2638c8df18df20943e08c1b11e931b64c9892c846716e44f7422b846614a41154a0f8cae248c4978743141d31ae16e883298d31d3c2d1495d92ba03c2633c7430a661be42474a898b8616d443e401384f6004c5444c65927203245bc4a9b8a6614941164a8b927a25bc5208af105de2a6a4eaca8b0b491dfe2e485e4829309ac41640138032004c4ea827b00ca05243bf4bc589da2f12630c5731305047e13d8c61153e14e408f4c5f98be21c24e8c55b13a106ce0d982c098c708044d241b382d60af44e187a4829306cc00c801313aa09ec109814886f70dec1564c618366006400989d504f6084c54481498fa6019400f84810ebe0dec0a4807898bf21cc43c886910fa289c43b4c5d89be137400f4a37904a1a64411411f8366006400989d504f62e6c51b83950846047c3af801e946f06cc13d801305da0ce451b4c5b9262087262cc0b102be265262bc56d067b164c19e859498ab1464291858693c3151c48f894113c20882629c40f08422b3205dc0bb0ee5275613d810b0afa0c544ea448b81722e04245822298a302e41c64c4f81562aba626c41f0bbe1652625c18d0ee53126085812c988f01840e84c45925228fa3afc57b0ebd310e2118411159931060d881c68c3b15f4085824e896f12dc30e4c3f84a2182e30580dc987b2404149883e95032c94540868497bb09ac2a38bdc97b713541fb858a844f09ac2a1891f1282089c10f8bdb17dd1a06340816e987713a41ea4c39850a0a1c2d78579004d30de1b8895f1772053c5cd801101bd2de62a98b78986b042c0974c3387ea02f41b383b70ed930c60858774985b115c2078590976b0cfc5da4b2b8b862caa1eacb0907a92e962a68ba48e2b0da438a478385d61e0a5efc04d18592bf61658afc956302ac5584bd586e226025dac5bb17692cae0fc8bd489131224595450b867e142a5afc54717bd15d615785749317262c5af49e78b76279a5e8c54317a12d9e2dd8b6687ab0d0c1ea4c238aaa308a0f0c5bd03c1050e586814295df16ec5774ba584d22e9238ac52d0e291e0e01a8782985b0f246164bed858e2fb251fc54d147d0f8629383e0977b0f045de47298a921ca25e7c345179d224e19f88929797150c5e549138ab2244a447c559111d29b62a28a6c84b7153412d49458b8a25125b6c03f16d92dd62a68b7488730d0c21c4b698b6a2da2597c51b165d03fe2b580fe957f154455f4ab386862aca5e2c5b51789163e2a1858e951b)))) (q (q (ReplayFast.packedGroup 6 0x2f43404a1786e6285a0dcc2d106e2257c4bb814f08aa0c3c2078c08817717d42ea81b901751c9e37c85e10e4e0e2242fc68f12c219c442f4867899e0d5c4334cfb82f60682663c2c1198e11a24e2c0bf05ce271465a4cf986ca14b41754cbd886e32f242fc56704b201dc42f89f883b70b0423481db0c9d331e0eb864e94bf02bc52f408b82da0b040458468996b02fc5c04b558a9a02bc5aa49d5868a0d0c2d349b784fe331a28ec4cf03ea26dc51c43b78b7e10cc1db8cb4892f20ec4198843144e2102248c4910a3a125a175c93912de27543ad411f823e09ec29f853906e60dd4169824d05d606d400a47ef900e097c3f74cf7869a1d6a67acbcf15ba168a679c5a70b4a15945e74cf195de0b02557c54d015e2aba677c3c30a5133b614087ea976b08540848c2b0039297e1b5876c85df0bbc52f464f811601b45da864f03f933ae63682be99d302142344c93881e324a673c0bd1259339601f8041045500d601a82ec99c7156c5a18bce998f042c6634ce189ba007400a86a8917f1b0c29588be999f021c6674cdf90020b743fa4cdd85260a3441540a386f2028a0e9c1d300f128962a48a24983b059460e4cdb928226aa445c4ed11152c9e59388229267152c297852b1265336613e87ea99af1f8c3f28a270fa93356411854d11b9334e4c9821c99a32034569881c922324444c34ccf8116119a58ac431162932de65b80768d3b1a74181471d8e3a14425f2c36705ba2f945214c1d87ea32e45144b27983a209212ec25d04b21f221b0c36111f90e6e169839a876b0d942968b270769333623d84f318d31abc6344ca38ae6328a550c54d154128f62a6891f125228f2665c26d0f91332613487c6998f104c0954cc58502260a2fdc1030bf5330e2198bae85eb0d0417a4cc1807e010c4f68784817702ec10f4cbf80c21c4a4dfc9bf104e09bc3f5485f90be0af21c2c2dd0dee24a41c28a22997b056c2324cbb97122dcc4134cb98bc21bac29444618b76118265ac54d196932de4c989f8996b0d9c5504cb386e630c2092c547024932c620884231559052e0a58147024d1546471855111ad028e08480a2954302f45504caf88162b32654c015003e32a252aca550b0d32b62bc8b7c99570a1c01345198a321e9c2ab87be995300743964ca7851e07c415e4ca5802a007400f86f0994709f42c94ca18ffe13746454c9f8ada16b264ecc9d076e0f0c4554c9d91ae0ef4454485f82b6217a53bca770aa6154441d4c9b82ca2b92582c26904ce165419e85930fd22c1440449c393861eaa4dac56d0b551f364da826904b21f3264cc8a3043d325e437826b11c1325620984271599324e2108c8a992309fc1274c8f88261652646c015003a007c3884c8b803a005400f87309903005439842eb88460baa092ca0f043d027e2b6844906e2105c5ea83af006e1654236809f024a031a022c045008e0ec263ec8d70ab220e263dc5cd0dba110a4c1c45713052c5e4ab8c429443236420f87da9187165426e84130e7114a62e38a208a4f170c47a45198a522c5c28c8a970cb2252c4618527190231f41688c4318f6155c4584c818a522c5c28c8a970cb2252c2938c7f18fa310c43488a51901146628c8c84991307d4643c16b0b8e0b0a642c8390aae2372640c529152e248c34486590c2a02e4293816b0b8e0f145328a2f16ea0afc41b82c3027e07644aa4c43878e065228cc519188620b263ec8fb0aae20fa62ecc5d1901304620b88c68a33146463f4b85814a304228cc8c318fa14642e1857f162e310c5c24c8391620f0447445199186146463e85c718fd146628c8c7e976705ac5d982be98bb155c62e4c81908215644744c7f9086155c48145199186146463ec2d1188631ee41e8841029a31762aa883a8a331464621c5570ab20b444748c3786e230dc1d8451991862c5c29485191886088410f80b1108a20fc3e58c5d031e1fb262ec56d0502260a621c16b11862c5c32c89230dde1a2415f8285108a20cc2b683c911062eea608c3e313a52e1628c8529170a248c10f8221015202c405a816b0a4620d441787670f9620fc26589510316282c62a87ed0b9a07e40f8873d0e9217d4334868f169a0afc01382850af2004c13d8b7d0e4a01840e381d1036a138462182ea970b148c28c86890e86254c2c38589099613441f3883f118a1e344488b8b165501d603a8c5c802701d4009411f80ea047a10bc075042d005603a8014803b01d400e477d80ea1df200fc075003d276603a89d8937701d44dd407980ea01e248dc075123524ce499821e962f230c6088b17170a099c3f685571005317e3f685590ff930462b6857916e7009c12c84db10f52c5e4618b170292155c482826b10ed05260a48844962f01d412b8c570b2a164c26e8b7308262c5c10b4b7396e609a45c2c82d0aae21da5b9c7cb0aae1f8a58bc0750b2613742ca80130826005400e8acd0aae1c3a582c41314eb137460f48c3918629d2139c9bf10f609cc3f842eb818a0bac1ce484f909e1f9c13587ce95c729ac48643dd80ea0f7400e801506320b523ecc595067a164c630840b0fb213743e349b58f9e098c01348d18ed6062c39b48cd817228ba464c42d0b4d00de1ca8037072d231e1ca8397136a2dca461c5530a9e210245fc92f091922ee13381f513722a5a453c3c510330f1c45647b586ee) (q (ReplayFast.packedGroup 6 0x20c065821900520c9c2f3c60704590c9e0b583c5017203dc01485bf161a15345758a2f060215cc31083e307e20d2c41f84dd03162b345b6810b15de20ea065c0b90a9a291c3a04005805e0f140b585bf15f2009c2b986371a1600140fc835d05821a2c34687070dde11a41f1889b069500162df89d501720f140b58301000a032a180c03f0cba1d9a002c16b078a02e42a682c9000a0b1c4178b090cba034436386c30d1e178c3518bad01ee0c044aa40cb8b7e27540b583c510be16fc4ea826702d60f1405c891f12520c9c10c80cb0cba0334068864f0d0a1a2434689390bb61bbc11680f702f600a42e685d71492179c27a804f157a33ba327c54d078a02e457585bf13aa05ac5d68d071681032e2a683c501722bac2df89d50ae605ac32786890d161a342ed86ef145e03dc31083e307e20d2c41f84c109ba2a9456684370195188601483c5017215343108aaf02fa05ec0f884f103c9193e2a683c501722bac2df89d50ae605ac5d68b4107c60fc41a58cf5107e137421b864f1599032e08580ca968305ac5d685bf13aa0f1405c854d198e0e341c586f30a5a00c42f185a30b4a03dc274843713162552577c0cb06ee10b46184aaf82d616fc1e28b0d197a33c242fc6870dd22c543bfca3f0d270fc41a984688c9f042c3bf80ca8c6f099c40282670fee1fcc2df816b15f2009c1e280b90a9a1fb4100865d0c9e247c31b82230eae1a3c2f18667175a0b0407b822d01061a4a327c16b078a16fc343860f1602193a31bc0b9078a05ac32e820101a21fdc3b087f30b7e153448f892904462bac42f83e307e20d2c2608aa500d207e41ae82c117621a1427684e912722af4116863719f52a962df8bcf19ea2a94679485f878a16fc42f4aa583e2116c5d84a3f8b7e2eb41608cf5086e2bba42fc38d0a5a1a64401464f8fee1d843f985bf0d0e1ba43a78bad05822c54577843719ea193c552474182d60f1405c85bf0a9a247c4948c4504460c9c1f887570eaa178c36886ef145e0b9c07b46218b7e32f457e838c864f15345758223147e14bc4d483f10b46073e21b8bce805f2abc5a0854d005e0a0413e87a1064e1ea2017c02f0f52073c3e043278b7e214464d41cf8b7e15341938a5d0ca225bc0e743278eb21eb43d985bf0a9a02fc05783270eae073a193c2030b7e217a0e7c5671a09048e4b78d04805f048c3ac87ad0f6616fc2a687c1039e1e84428816507ea0ab4342868712de188448f892902320874110802f0a5e14d410282071352168c1c885d7086213a419386b0839f2d043e081230b7e15340e78d030e8202940a882bf0d0a1a1c4b7891f044214bc682c6990f7d2d063d187c11a0a2d043d14d058f6216fc6824d0f8a5e0892682c51d0f792d060c787bc8247048c557c2930f4d048e12b82690f42099c3d18259004e15cc68587bd0f822d0410d81cf0b2e340c3a084c109ba048c08d8ca91a0a0f2c0a8819303161e8c3ac87ad0f6616fc2a68aaf07e2343c0fc81f1038e068c688874f0eaa1bbc689843717761ec2689cadd130e2f3c23b86009a2307c40fc87590f5a1ecc5b387be9a1f05442df82c10d0a1a1c4b7892907c20e3c686c2dd0f612abe2df854d1a1a2eb416081f91a1e1d3c3aa89290dde2abc65e89349a1f0f2c2df83e1071a17843758469197a193a686c6850d0e25bc49483e10719342e2138d0989be165a5a0c25704d21e8413387a304b2009c5a08151039e1d062b980130b2e137c26e8ca9021604b403081c50e821cb25a0cb411a0b0f0c3d84b4184ce096401387c10eb21eb43d985bf0a9a1e9c1008d05148e194432c8923127225bc4a586ef0d1208b45758bad058207e45778b41086e341e1f88cf49a0b099c3d182690f42095c05281cf1a0715cc2cb84df09ba32a4125c10b136e04bc02f81c502ee05141254c45923e3112678c02901720e2c23482ff010a2552663c0b915d605ac2df8c51197a14b40ed4b0193d603da53fc563127225bc11685a309e6068227ac563052613d42d187570d1e199c53f82c08c930a4c3288659124624e44b786150d1208b407b82c103ae27ac2f98add0c92168c5e781fc8eff16fc30685db12de1a243758cf08197064c1e285bf017205ac07b80cb0d0a25bc1f08b00819705ac1e280b901ee28bc0c9818b0b7e0b045d68cc70eaa1bbc5dd8955009e032c3bf4cc783260f141f08aef16021b9a0a1c1430866182452fc0dd040e297a0edc1db0b452b5e2d383d58a5a158c1ea42e785ce0ba236cccb502f6075c52444099a06102436c85d30ac616942d1843709ea0942349c0290c0f05ec52442e98a6a08141038a1f005617342e486070d260ba417f82fb08ce330c56b4b01832a287c02784870bce1cac2b1869085cf14d41028207032a287c17385cd0bce181c0278067160203a25a0ccbd1682331a0e6c42708261ce439d84dd0399073e0098573084e104c5da8ca90e5a13740da81ce9a07159421885a489230b2c1638885143e1eb2191c3230652124267ec03f0f0223343ac4c019716036c21a8c010d0919062a680af170e2d5224cc99718f1021e15e82bf0e9a021c0eb8640836f0804149893912de1cac0db84990b452ede0aa80ba969b13b449e896f176d19c62a685bd0ace096457a87930eae07e40f8868f12c219c415f8221169a33f2680c5bd11e933fe0c788f099fb) (ReplayFast.packedGroup 6 0x20f2051ca971896281a004c5bd000a1eec004810d01462164581865112de2b04479410d8b7a2b3c15f86850d0e25bc48f8a970a5e1a6447940a39032044c2b9857f02861ffc685810d0d0e197c3a780a2821b044c05c8789111a15342bf891f125228f454b8a070a6a08141038a1f1616043401883cb0ba21b5c20341438b7a02e42a681f510da1a14343896f123e24a454b8535135230ec4b14009800a1eec134826704b21ffc01380090d0e197c3a7881901471f7c2b98d0b0f1620f45bc80cd01a2050c0a8810d0826042c01780a30b2d050e10085730b7a02e43c4888d118215345d682c103f204341e5841302160f8467a8b0b16ea1e7c3638961148d002600287bb10320022086c57300261e2c6458bb513ca018418b40cb89ba06d40e440099252247c00282670ffe09a43ef8259004e15cc68585bd0f7602e43c5888d1182153441e8201148e00243ab87530d1e178c3338707134a2de411688e5019a03440bd80a102a2059c15c80cb07c6165c26e88f11916064c017837718621e5c02f844f03a5032e3c4888d11820e341c58369006217243cb862b09e2065c2448510814316f45d682c101ee07e40148a488013153405c891f148e24a43ef85731a1616f43c58789111a2304004865d16f205440b381570cca185407980a107c6165c26e8c8b021600bc051c061038a0432050c029017215341c6838b0a5a0da42d184f1179e0b644aa40098a9a02e448f8a4712521f7c2b98d0b0f1222342bf80c901aa0334472800907c6165c26e88f11916062c1e5810b07c22c2c20381930bae1b6a004c9290ae6004c2a6838d001214b403085a50e6210b410a8bb50146104c050402f88263122004c9290a9a0e341b2852d13ca1694645842d062500162df802f01720f140b58af9004e001414982970012095c13e827f01960a5c149816b078a02e42df81430d0e183c3748837191233f45178b0d15aa1f1c304830082870f1405c8a3d07ea1f2a004c005052600bc0b583c5017200243ab874f0eaa1d4c4b085e312521b44377870719fa28bc07b8491108624a4149816b078a02e42df8143147a2a5c1f882e6828705ac2df8af9004e0abc2404009800a0a4c00488428197032c51e86870c1e1ba41618cfd145e050c23240cb87ea1f92004c009000a0a5c1498285005e16fc0b58af9004e0f1405c80cb05d21a1c30786e9106e33f45178b0d15aa18243e58301876e0fd452f42e98ae60f1405c854d123e24a451e8a97140e124457583e307ea0fc40ff852f0a6614d42cb875d0fae093450f84c1034600c43b980dd86021aaa065c009000a0a5414b8293050a00bc2df816b15f2009c2b983c501722df406586870c1e1ba438f8837191203dc58687ed00261c94011806112aa07441ab8bbb0982167c28740cb80120014149802f02d60f1405c85bf123e24a451e80cb152e281c24883f11912063c34286890d1a1b242ed86ef19fa28bc17480f6801300141498843000a0abc14b8293005e16fc0b58af9004e15cc1e280b909ea1b2c30786e90e3e33f451780f7161a0c9c56a860909020b240048cc301b912062b985bf078a05ac1938b0d162a0a5414b848118790c9e1ae80e9064e11a2240c5d913ce2ba424044f5800a099c134829301961f2a193c3e30b3e2f242cb40cb800a0a4c3b3802f0b7e05ac57c8027000a0a142b98b7d078a24a42488293019601ec3f680131a161c9403089e5192a2b340858c91025a14fc0bb814718610c062748600819716fc0b58af9004e0a142b98b7d0a9a0f1405c892915d60a5414b82930fda004c0658725004630f40c5883512520a5414b83c515aa17d431c84890352174468983f1189d032e2a6892915d6247c2b98c4504460f8c1f881ff0a5e14cc2cb8bcf049a2bec26081a30c02261a002c02f0116095c002408b82d60f1405c85bf0a9a0afc5d186850d0e1a24297853504020814103896f123e24a42ed885d0b4a287c503849119fa28bc21b803113e5001601785bf02d60f1405c8269000a1d743eb87d10fca022c3ab874f0d1e25842f18667175a0b0451780f703f2032c10c80290bce1f2a045c5bf02d61f943e887d70eba0f1404586870dd20b0458a81f90efd022e3f2816b078a02e42df808b03f20b0434485db01ee01343ea408b8a9a0f1405c892915d61f943e887d70eba16fc0b587e309da1a642d3852d0ac61f5421b8b0b130e0d5c0f88348800b00bc2df816b078a02e42a680051132232c47e808b0eae1a3c4b085e30cce0b0451780f713d6210c100822d0db2291a045c16b078a02e42df84f501161a1c3078b00811713d403485bf02d62be4013863711fa232c44c8795078a02e42a6892906022bac10c818b0326210c32e80cd0ba2175c2e6862f01161a1453f8326811701a40b583c50b7e27ac07b860d0bb629fc3758abd011513d62df816b11961e5413380b909ea1a1c32f860f058228bc421820101a208b40eb8607923a07f227ac5bf02d62be4013863711fa232c44c8795078a02e42a6892906022bac10c818b0326210c32e80cd149217442eb84f5064f1aac55e82e307150c0648f85bf0a9a311411183e30a5e26a41a5885d085a2c843da88ea800b00bc2df816b15f2009c2b986371a160f1405c8301000a1d5c3a787550ea61a3c4b085e30cce24a43778bad058228bc07b8491161a))) (q (ReplayFast.packedGroup 6 0x1eac43a811304ae02e42bf876f10ca08d42b98b7d023a1c8c01181950d8e1b0c4b0892f04461dcc33a8277145a21da02bc00510f2001443981490f5621bc2dd80570116212458f865112de0722045c08b07ea1f3c1f1857f0a9a02e42b9827f023a165c26088750326063c3f88d0b09ba227c08581970a5e2e1c049419787ca0fc43b7886510d60ae43ab875312c22a5c0ff85330ee6094c35581a30c05024e0c787f10326062c1fa87cf04fe16ec2a683c501721dbc432886b0a5e14b42b1822118862af432b85eb0bae1c1c049872300c200bc0a88a6114ae013a045c5bb0a9a0f1405c8a3d0dd21d3c0cb86c712c2073454b4057800a21cc0a4886f0f56086402b808b1092159c43a82b90e9e24a42b3818b03260ae43a786f707ca0fc42a683c50ede21944358489062611fc357838109190c4e2a68b4f090e2d52186c5970ae215bc50c889e811721cc02b83f507ca0fc410c85bb0afe15343b7886510d608d443a818b0326063c13b86750cee17442e9836b0ac611dc2748c6880af21cc2dd87ab00ae21242b3830d0d7a25bc045430d81720c0643a8195944621a202bc7ab10e616ec1e280b90ede219443581950d7a1b1c2f0896f0bc61bac02b87cf02c2126c07b846907f200a41ae835705cf002402785630b96179202bc94b0ae608d410c825710e616ec2bf854d0ede219443587ab02260474156834b098221d40c58193031e1fc413b8d0b09ba19d433b867b113e17442f8805707960dac358856308ee14da02bc5e10dd61b0c1e2835305c611a4197816900ad0ab62b9842708260ab443a818f0fe227945da80610e4506563d588730b7615341e280b90716313c01881950eaa1bbc17382f78f9e0584174c46906ae21a2173c2350afe1dbc432811310ea062c0c78678832b0f140ca42b98b76022a156c4270826227a0cac5bb071a14b40454149800a21cc42a800510de05240ca8878839f186c2fa41cd8a5e022a0cac7ab140e19444b78657125e07244248195039a1fc20cac8730f5602e42a68a070cb21bbc328896f1296065c1fa87cf05020f8c32b892f0696130443a8a3110d10526002886f10f21eac43981490ca219644a58194839b21d451c886883932b0443b419592de0f14045852d10ea06544344197878a2bac3b7886510d60e3429685a50b4610dc27884e9112621a423481691315052612b87ab10e615341e280b9044614bc101884901161d3c37b8c4507c60d2c2608875014327dc43b408b8d3221da004c5a3039e1692002c08b000a27043db88d9192e23840cb855b0b7e22e44428781164a2a043428687086225bc48f89410b4607bc29d84a706521ac43558bdd001205240c3818d0142175a0a4c6ab061a062c0c981438e6e02863b980a9174500262ad80088117022c47a800501161f0460d89088117022c14980a11079048e48f89e104420fac58c410d84d6156c05c85bd140e265449181670e8614ec5a18bd317cd0286002808b05261e9c60d8844811700144e0808b11ee156c2de88f111e6132c34c89c703dd022e00289c1021a02e460d83c502d6022c44e88cf04ce0524100865d02461d5c34789610bc6199c52380a102f608b2091cc1b0402305c05c816b078a197406880cd119e1e6444e85bd1382048c52388ff1702062c2e685d10bae1a5c48285bd0d32050c2b1856505e61aac55e8b4d06a61b9c23441c599720e2a0a1c3570b7a13b434c83490a5a158c2b281f103f2261c1f88cb91615048e05c816b078a197406882010cb2248c4a586ef0d122bac66383f10c9104362de87bb0f86270c2ad83f30a76048c39e4005800a237c00288d90b7e1edc0b5810d038a095c2df827d04fe1fec5a981c90fb50436002814311b21edc0cb810c839331640c788da821b1f6c05885bf0fb60ab4343891f0d0a25bc13489bd021a08820a1c005032e001446c85bf0f6e05ac0a181c5804e01dc342896f15ea23720a1c113000a23642df87b702d622e444287810afe0724592868d0dde050c4ff88d708662b9c0e24143800a1edc46c81c9164a1a1c48f868512de050c2b98d0b0b7e236c0e6854b0b2e137439c810b06ee1dd4216844f13522a3c0e941c9800a23642df87b7107207244ff88d70437035467b41c9800a072445441d3821626dc097805f02ed07360098573082607345da8cbe839300143db883911b216fc0e481f903e20e7c0b588b9110a1e041e489b111b6086c32e81d30316064c52441d3879219740668a470572194432c896f0c2a215c0e9421b879207e40f885bf02d6086c05a80a90572074c3a787550dee1bbc5768bbb0a520c8c55941d386ae074c2d285a3157610c421b84e90a06173434882f708f20b6c34f41d386ae14ac0e985030b3a303424741d38ac614ac2d389dd03a50ae61ab84ed08ea074c26084cd09860d2c5b38ab307c61d54377846083a72f0c28741c991b216fc0b582c10d161a3438386ef115215cc0b583c906ae14a41f1889b0b2d071634686ef0d0a25bc18f840908c9065e1498838828700143db87fb04ce23646448687123e20e44de892d0f6e099c6448687123e31e40c78c72821b14bc004c69911b9001600287bb001223d412b814304fa0a0442c828d0219050e2de82570ffe07d40a1802704fe1f7c67f8c58828716f4581828d12461a244364009800a23d400280090526) (q (ReplayFast.packedGroup 6 0x205459a80088243159c0b5881710221d8c2df82c1175a07e400487570eaa1d4c2f186ef0e0e03dc0148121026710dc5dd88148243261c5e78955098631da081c3c502d6086409040dd8016166c1be80050fd6015c3d28195104e05840b4882502921f241e2816b102e20443b185bf046a15cc68580dd07c60f941f8834b098213744de8821155a042c08186850d0e1a24345896f1252176c38383e101ee0e3c01482dd13e20b9a081c16b0b7e2c941608bad04f2065c0fc8677001218f42e9874f09d211dc300817d035103761e2816b0b7e086411b82390205002e2cd837d000a1fac02b87a502c220940a483c502d6205c4088763014a02ac05b8133004e159c00583e507e20e0c1c38821001a2d4434386e90e9e0372005c0ab078a05ac2df823903a61a14343868d0cd225bc49486ef0015074e2b383c50b7e05ac5fb8431086e08e40558bad0bea186c5f88101041e05f4122866f0cd61bbc3a781da8267166c1be800500ae1e940ca882702c205a441281490f9215cc685813307c60d2c26e824b155904ce0ca859b06fa001441380570f4a05840b4882502921f242b98d0b078a05ac2df823902661a340e4c6ef054104ce11a87c90f4a205c3b18827020604cc0658aad0826074a0a4c3c502d6205c408876301660fd40a482190dd207240904237878a05ac2df8276837b05ac2df8b25037a0b02090c5bf078a05ac11c8121175a17cc2f28bf708620ae437386f30dd225bc2f189290b4603dc11b838a857305ac2df83c5047204845d68cef0d2603743ab85e30ff203da156c6ef161906562cd837d000a0fcc2ad85bf0f4a05ac1e2819517ee10c421b85450afe0ae415641958b360df4002816080af166c1be800500ae065214fc03f187d06560b088270a8a0fcc2ad87a502d60f1440887630b7e2fdc2188437057211a44108195053e209215cc8270ab6205c40887630b7e1bcc374868f128206cc2c28c0510490ab641387a507e605ac41282a199de205214fc5bf0ab62fdc2188239099600244e38584832b151426a81951505076e2df8cbd03b50a7649b82c085371e1c21f429986ae25e213bc27702431a34377816b078a16fc10c812084ef1a2434685db0dde33a407b423983f20d7451a82c0846f0b1c0158bcf05b2013a005c5670b462fdc21b8431068613c434984e90012002c59f8521156908662df8437197a2fdc37481c992520722090c3c508d22c5434286870d1225bc49485db078a2c4c4ea80f70716072458782c7024107ee0128058839b16542b98b3282430bfc00481208393146c52641978ace158c2b282790cf61ac20cac31d06421c9a090c35f0d721adc34885f30ac62d2202bc057000a207c090816102d3095c0b585bf02d21f24412814902ef25ec15f416984ae09fc6768027104a07d43c988228243001409081618526202a090c005103e015c412816b078a16fc408876302421f2405983f502921b9c37986e912de1a3c49482c1071607e44de882115862bac171852d001105261fa81488243001440f8057104a05ac2df881710221d8c0b083f107ca048437386f30dd225bc34786f705822eb40fc8cf5001210dc28d852b0b4e27344104121800a2054002881f00ae05841f283f107c620940b583c50b7e205c408876306ae2eec2168437086620744de882105ba14743f58169004e159c0bb86850d1225bc3508121001105de2df82c1175a03740fc89870e9e1bdc57641698ae60d2c0458d0b1639058641283c502921ba440a89bd070a20820a4c16b078a051e2948814820705ac2df8b2505822eb40fa867281bb16fc16081f9147d022e20987b480af00143d2402f8ae6009a002c00510f200143d5887310de00bc43d85b70ab602e443a84cb16b20b74434402f800a21e40458057000a21cc43787ab078a02e401780dd0f9e1f340b083f5147a051a06ec84905320a6c14e82030ace1eac43783c50ede21944358875031e1fc4140810307c60fc41f2830d0982052448f80dd046e2a5a0a4c3e507e2064c0c5854d078a02e43b7886510d6183c3a7816901e2052457e86bd13321caa0b4c5bb02d211745e785a082931c7c307819303160f1405c80f101ee2bf462189550106279a06ec1930316159c49483130ba211fc06e4103831e064c0c5829d0536080c2b3854d078a02e43b7886510d6065435e86c70d8624a44b08707028e05a42fa81fb0b9a0dac3958a97090a08e457f89e6805f21cc3d5886f078a02e43b7886510d608d401787cf02c20fd443a818b0326063c0a3891f147a086408141478b761ba417441038a9a0f1405c892915d60e341c58c4f091614b429882e30ba218ec35584e90c0207740d4402f8ae608d443982850afe1eac43783c501721dbc432886b022609fc5be811d10ea0ab4391818b0326063c1a587f109ba137c030889f105a0f2c085802f04020a8414f824f02a214fc618814702ee01ec2fa8a490c361734078810306d617dc30740a189be227a045c00510f2015c002887310de022c1f183f50f9e052413f80a110e905264248299105902862a687ab01720d2c26081490cae24bc0504149948e20b2049c4e90d55022e002887300ae21bc3d580b90116281c32c894b0601022e43985bb10de1eac05c83c5188a1ba417b854d0f560a1405c88750116212410182230cb2252c0ca408b8a9a) (ReplayFast.packedGroup 6 0xc34173416180120004071802f0a920b74168816116ee1a1c32f87030d9609dc5f982a1043109de16e802f16ee1d3c307870310862bd4013829b04ed0a8616e8b770cbe02e42a4892d16f21964064894b04f30ec41b28c4284ef02e41e388430f9616f4276888b1482057c3f680f719460bf42608482843311d447588bd111220ec5068aab09322de40fc819b03262e7a0b0c009005e152422c87c10eb21eb43d987a70b7a074c1498027061a0a8209cc29b0fb9038e071882281df0f1c0af80b317562892071c0010f4a11d42a4800901c60b442228825101620542de84ed02921fac077802705ee1f2420f8ced18320b7c55640e38a92002407188ab06ce262423a8825101613b414981390a5e159c4d2802712720b640778685121d04e61498825146e1ad43a982090e0e009c09980ef99b209e2071c81d078e0bc41b382dd0a92209415c8a4317ca038c5b240ab906622ac149862c800306541be89bd0002242447e88250f82240c23a826b1132232c3ca816111660f1c16e8b5704ee16a45aa8657124624bc3a18919184a2344249400186fa26f40ca8009000232ec0138567051a02ac47f878d1122208410180ef15f22c7c0ab81670ca2248c334896f0e8609042d18a9307a2338a077c8c50f1a11640e988fa815706540558321104e2c7c328896f15ea2412055c00908b202ac3cc88cf104e074c48240ab851a159c0048459099601042c3873d0e9219a44b7868f12c22a4c15e82bf027207e44118949040602bc05e824102de0f4408086190c4d00061be89bd032a002411a80ab11fe1e3444888c510421ef400088fb017209ac2ad84ed0d321d5c3a7868f1282278415e80ef057d000613588c511221e3422c8293000223ea055c195043202ac413830112090c9e48f892909150c0618380b9119e22743cc84ed108a0804193832f16b6169c3ab87530602258433386d504462e041178a41031603345c1432f8a5a002422c842d065e0d1447642ef92722d34177822e868b22d41688c430766319435e432f840202e41dd80d5134a2dec32f892907a90c9e467889d0f321a6445a830185ba0f1c05c87570e9e258449486f718860c04394430785262112180c535091502ae10c8195064e0c04190400b82ae002a006c3c705ba28c4183848d0e52012c23c80ab00190c861938320863b0a4c14a829710161d9c417831c864f132c2ad804104d6202c14986990e9e1bdc50143218996156c4f7873d0e9225bc347896115f60c9c2d18a93057e13c409c83208653080454b4327852a0a5c190c791112a208c18eca07152e064c0c583138ee62f6412288128433065400484590f861d643d987a50f4e156c265826b052608040f785f904310c3605e83090d8e1d5c34c852f0a5a158c2b2822112461a2415e82bf03f207c40aa898705c60ffc1c843098d1e258415e82bf03f207c45db430184d6208a0dec3b91449010627684cb0ab627bc53c8bc516c21cf40fc81f1067e24f44b78aab0b4601040bd8293037905860b088b285ff199c4d242f784120a342b3895b0d0a24e44b7872b09fe03241da42e992da1a62173c02705361f5203ac7f500ea338216fc41b14350b6612b829b199609e215cc825103a290c178869c805f0964017825704d2099c3ec42a185361e8213cc7eb046a15cc65181cd067a137413c429b883e273a13cc40b155909de13585b90a8a1b1c2f089610e862a5c50389ef135a1dac102820703261cda125c341068a0d0c55f4127848e049a122c157166108de16382cd091904b648d812c8433156c39e874912de1a3c2d18a93057a0afc278813903f21a02086c109041e04aa077cb4307d607c40ab810c800313b42ad8545051a0a5414b800103f22b542ec86e501de301408681ef07fa1cf4536896f077610fc578410d980a07e42fa863903ea151459586910e7a1d2423d864712c206a41028a9681df02e42a283eb04322a62000c297052a02e4276855b00020c241fe84d114da27844ba83bb0e9e0d5414d8af080030a5c2a28295021a02e411b816705861a1c3448941024627842ed8bd3000220c401483eb0ba60eec30580ee846f0a5c2a28295021a13b42ad8ad504322f5c2628b68843302e42a283eb0b121d243a189610bc22a5c4ef803180621dca107c40d083a07de5da857b0039076e1e38a6d07fa02e45bb82df024715144a08bd30245074e101828d0ce106f646a819e832f132c41041958b7219520c4c50111fd05a6302839082c326b426b87430df224620a4c133099e07dc38f413383ea2d8a090c36707721d7a081c3eb0b1103761e9836b020900262cd837d000a002440f405785ba23c2005c1670be900262cd837d000a1e941e2816b102e20443b180570b7e0584412800b037a1a14344868d12de176c3778b150d260a8408180dd01ee00a4004804d102900262df8009154a158c21b85cb177617940274103899e208206ec59b06fa00143d280b7015605ac02b8161104a002c0de868d0dde0a84345870703ea205c40887630b7e03741ae851309d22af441081890bad03762cd837d000a1e940b583c500ae0584412800b037a1a1434686ef054216fc3498b1512de205c408876302662a92005c59b06fa00143d2805702c220941e2816b102e20443b185bf00160374013856702060f941f8882102421a14344896f0bb6))))) (q (q (q (ReplayFast.packedGroup 6 0xb940f78027051a159c10189f90ca224e442289a511da0dc40ca82ea83df152c3cd8845052608040f787e7044e31e43288939134a23b41b88909023a10da113c4190f36095c139843f002610dc1ba844f0e5d07be1498269032a10420a1c2cf072d010e0628130807b0d4c211803c80830b444af403d85ce151c13585b905ca166c01e8891118a11fc473403d85ce0d4c172803d008222ac41988ad05261022020c5470ab609ac2dc8519080e0ab40208043059a11e2021c8890286089a020c519080e0ab42a3855b04d616e41498297052a20bc3b3883b107a05ac219873f07ee0f9c020819303160d62020c481046e010c21c403d8a8e09ac2dc8459007a229443f88ab10660a4c1c2403d8a8e156c2dc851903de063c0c9818b0496010401e82cd07462bec41a875704020bfa166c2cb059a20bc1008376874711642a3826b0b720e14421424b850a0a4c66e8835105e1d9c3b4883b0fda10fc3e5815f016221041e0854704d611d41788487009a0e8a0f7c4590a8e156c13585b90a3212040f7843d0782092c4218201070a31e455c8650887b120447541ef89020a4c42141438316064c0c785470ab609ac2dc851911121e144728b2515021a1c218894103de2fbc3b58142855b156c2dc8afb11821d540b582ac86b30d643b584c70e921d1c50589610dde333c5ec43598d56151c1358bd70ee6174402680a914c10c1605883a2808309ac02042278ab609ac3c288e5044e1a1c592424b8a322bec45e824b0eae14d45e6423782ce156c2dc822708660d644d3404385e2151c2ad826b0b7214640b5822708661c241aa86e9063e119c279835917ad00f61e085470ab609ac2dc8519099612140f7873d0e921d0c4b7868f12c21a8437c89d50b46169415e823709e2141c21e8bd9008600f418243a38a3203dc530860d0a6a1b2449e83a30749121e14a8b6d15aa1dcc611448583f20d6c5e5404191d201044754439852a0a5c2ad826b0b72146456a806d17ba1c64328892312de1d0c0f7876b09aa13dc21c85a08903151c13585b9099607bc633812488ff20fc61e8409070911e62048385107910261358519081110fe08f843e88c3030c06287308823057c0588cd3057d0b9e41382e710410d365fc89a485cf0d4c172841104be009c211827104ae16e42cd8815103a29dc4df87c90782202c14980d508ba207c21982e7069a25a4447445d80261d9420c843706ea047c38b844f818a018454e812e887f004c21bc419130a0b3e1ca803701860b3a211c2d1186d10464118041104910262198a80880f0f241e088e486a70c8c28c800111c2236c64b835311b90ed62cd83b50aa10f5601a82ed0672072a1c0c26707010ee6276849e8747167c24f43a18ace0a4c28c8c79196e19440a88b28870321b44c98c7886a71464000804111bd0c8e1da881a85cb1e941dc87c30f7a1efc28c80010f6e1e9c3d987ad0eb20f543dd84070f721f0421985bf08ea152c10082930a3213b44fd87570e9e1d4c4b086670dee1b5415c8a41122e036c1d083a315e60d4c35783810aca2b740c98b81005a224c266832305ca17fa203c59b05a22fd21eac51900021edc3d38293082e0f5420287b90f621f042de831505d21e8c2b3827d0f5110161b88bd507cb0b445dc43b98f7a1e9413583b887c3030c062872c82eb162c28b83e302e90f562ca85990a72185c44b43cd884610440fb43b98f821efc020c5430b72153c020413b8276026c14f43b5876a0ede28c8000876b00042a788228767154c49c896f16e2269216ac015003e0b521d8c52f045d0b8e05e8269125905a617184cd02d10e3613f827d0f8d0c261348308844f171411343878a8629c211cc16d04710d4e2b1835283f700f40fd433386660cd42cc438586260f32184c54b061102ee2a580ba85d7146417543838a9610121c0cce513e90dde2ac86b486bb1564600435587ce2a1211cc5c704710d4e2a78ccc8697146453343498a9227120fdc07d03f50d162a18a0e867709a462c432f8aaa28ca190c5190cb90c7628c877a821b09ec08643158b7a222a103c2070c810c4e2ac862c861b171c41b43018a3230a217bc54d18a1096e28c825a83a715340e9420f84f6083a17ac2811a15032e13e80ca8243155409042ef80860bd20fbc27b03ed07be2a381ee85cf16dc4e842b98a321d6a150c5190e9909de20b8c92806b0cec01a41d3815e081c11041b783f2058e0b182c282c32dac11740e382be02cc07840ab840a0c4a043c16703f20b02004c57d0eca1c5c18a893e8003021c47d88fd010e22bc0438821107e08042cd8c3d00120004017837d137a13b42de857f08b202ac1e380b904b618b454b80e711ce194432c8a6119f225bc0db894b02be2b5a055c7bd010f038c00080ab1162002401787bf010e0b441508840810f0f1c05c82dd16ee183c56f865f0d0e15240b082930402096c496862d0c82034432c865711d622f4444894b125e16f45158193010d058616e8b770e9e1a1c05c83c70a92210c41a883b0b7a28943638961152e0c742978533057a168c2818a528157002400080e3005e15240b081d3017202ac45988330b7a13b41498201125a19444b788c905dd02ae00481d3005e02aa10cc8430b7a222c3f68ca304fa137426f8caf0b29074e017854908b222cc41988a50ef221fc2de829303a6) (q (ReplayFast.packedGroup 6 0x16b441d842d09ca0d9c1dd8a6d059e0ff4091813f1402077414b86ab00620cee308883e806302e43a4874312c2178454b803113350a5e2a28bd3098a1cf43a4864712c214cc54b413f826e04fc5d041238b8629b41fe80b902ce07e441882c302461a1a09ec285051e0a442e184590af215144eb85af085a0c1c5e981050206161c09e87330da61a3c4b08329102e1d8c4088691180a002e00582c2827b170c000813d0466207445e8297180a0ca40b389b8852f22f414b432581720ca41dd832381aa25720c2c18f030a281a18ac31504d6209218ac0270af2151414288251086275c05c8c3911d624b421686510d921cca183c74912c21cf43648733103a02e4496430586822ebc45e42e997a60414172c98716561ab2087c3df021d0a5e4448785130d0a361fe828c85271c1c28841e383c61442119c88d04662282146c4d90b15060e2928183046106460c8849484a7132c59c423393ae2222116c443063d04f63ce8789027a1e1210ec941020624a42a285890b162a3459f855d064a174a09ec57913ad040e2a28102820b0ff42fe41038abe040a018c031140d026e1ff8b0b01ba045a02dc5f30bda094430f813d00b60fb408a809b020904b62bd8c2a80cb300c03281f6801315f408580130eca14f429f80090c3a094c03081e70259073613881cc84331fbc13789da840b080c5d4894883df078405fc0bf031a08720f0c5d10ee6061c50241cd84d2209a0dcc22d045e06740cd8a488277152c0c78380815704ec08b4077857224e434280870cbe247c478854b057e0c7463c8ca702ae02a405a879e807b0dd4397400586ce2c5c5814001807a166c0008005080a06e2002c001015600f4172800500ee009c2b38297060e073412c81e1164a1a144b78af515a623a20f0c8ad11ca23c417488f2839b0ab440a881f02d633444c682928127152c11b4077852e0ab41b08323012601dc47588f503de2092049c2ad102a22ac0f788ac80ef0a5c156807701aa024c0f78b268127207c47982b90cc6290a03bc573117a22243c288e5103a23a41ab86c509da024c3fe838d0fba0bd42128597098213744b98c8d085a32ca002c001015600f41728005004e159c20b80770b7a23ac47e88251086240c06a854b005e080423a831d06ee02941b2898080ef159c03b81cd106501de2cd8a7700ee08244d281e111d501de2b389390cc21a143a88a370b4a17bc03b41e1917a22243c288e7103a23a4017854b04662bd43c983a103c21d5c0fc81f10326062c0ab80c0839b210c41d883f05d22102002c4590ae60a6c5cc8c1104fa0d940e680050b7a08144594005800a2054457828d11650016002820591d620943f283c101aa0d32002c59b14ee00141e080d5040a20841a687e0840b0f0410288230fc60a54401420585e22d9452141cd8ae6202c41f82191081001611a88e7103a073414a87dc800302ac01e82e5060a08142a98001000a206c22c82d1137a236c46f844511ba16f418a82370ff61f6c510828105be306439c4305867602ac182803c869b057c0588320860b166c53b8001000a206c46b88db06a61f6c14d8027060a159c1a688dc86a7237c44288b90f0216f4184870b148623721a6c5bd05d1024e2a585190b7e05ac13480b108220c245d98ba303261bcc3ab84310a5e1dcc1fc80930b450cee40a83b711510c1e41288eb11ea09641834323892e20f2183c74b15a500162cd800510350c161da800111bd0bae2078aac852f16fc6804293903a302c40f428d8faa0a543fa40ab807a0b9414680270ae60a4c2cd80ab040a0dc460881b8852b07d40c7833a840b0c8c28c8001107102ae1498833052602ac2de8842815715cc1498205101602ac12b82af056209a401782ad060e10944218597107620f41ab84c108662b1423340ab850a0a4c4058573052a0a5c2bf82eb04fe2df463082ad107e20d441787671076210c41e854b023a05ac21987251776008c379868f12c20c340558c9885d70a4c102880b052a0a5c1828843159e0ab41758306860b15cc20b859504fa20ec3e587ed0782057c182884285d720fc41a882f0ece20ec41e843305d50c160fa82c310621a242ed8304860f1f7466b87de860b02c419d80f701e2063c0c3804d112223145b688e6840b166c53b8001137a235c40d88db0f0222e444283c1000a00bc14d88dd0fb6237c23a82f1062a08140af830485ff291410e42eb97761bcc3478961061a02ea0e6c7fd11ca09f420b81cc840b02c40af82f1052a0a5c025804d090e081423e82210ca2248c49e86890772181c16142e789b2132435842cf87d60da451d42cd80ca04b2093c05f024e1f4a156c407115a101c1df88aa849711ec24f423382be02c4572421b81aa086a113c27b08b9086e49c86c90699065613787ec807b0b941a982e7007a065445a88f7079216fc422829303de108c47641ef8a32086a0cac03d05ce23fc1a982e503de064c0c58227004e32ec0ca88ff0a962114146889d119e146411b87e7083224240f0815702ce08cc328893912de0ae43198a4884670a343cc889d119e29745ec823309e2329c1d98684844f00f417388ff06a607bc0c788070a960b941838845032a08043cd82370fce1064113801304f6050c1ba83710e5e23b40628061134a04c449c81510d0a0afa11bc15f016209a467541ef8a96) (ReplayFast.packedGroup 6 0x20c32c861501e2146432889391422252c3118291051e08d414280f90002177c4eb8577053622f43ee85f50c36026c47588bb172e016c13e8a9f05be008c3be8710800f02e407b80f103d2153428c80491606080c56d86510cb222ec041894b0bea176414f8307165e18e4003836b035612bc395404980022804152830d009219fc1da868681f3002c18a800b015602e428c828507660d4c158884501f20d9c1c740f9801602ac00080f906a60a144228909069a0a4414782b1056607fc1d988cf0f32153405c83770446196430a894b0dde03dc57588b506832eec026834086ef0d4c0558b7304e6213c005828516fe2114484834d051e008c15882af05660ecc05c8377116a176c37586130e0e0d5c1c0437781e203dc45a889d119e01341d08a4881f3002c3cd80ab06a6213c5b9828504ae093c0838273049a06c403c807b16fe03e415882b30766233c3cc8845051e0a442fa83a306ed0626482818911690ed63b987ae86a7002c1a9884487670f141dd834c86ef211405c80f101aa0dda1d1c023108a22743cc854d017218343078ab1123e0e8c2e6437780f62dfc0118845113a233c2a680b901e229241bb86f312c20e8e52383a1831623fa1bbc34d121206d40d884fd0b6610b45dd88b486a702ac005828506b20d341e280ab050a002c1ac834d10a60d4a1acc3290ca21b2449c8201110d0d4e055832912461a2432c86ef12961854328820105220a3c14380010016233c3cc854d01720a141a6816b14ca0b0c04189091176000a183c16b0cb21bbc4a586150ca2153405c8001060d02ae142800101560ac41a985df06ee0d9c1dd83590f9202cc4058559071f03544418ba0870b2164143883c86ef00041a985df0156095c142837d103a0d641bb859486b30a1400083530bbe02ac12b8c8f06b10e0628a846709ca2a8a1acc0e3193d0d063c384428633114c2a0431585d20a1c42240ab8156202a071cc570b2612cc55640ab81560d4c1428287101a038c40f80d50ab200042ef85af085a2b2c05987c904fe273c209831481c7035400085df077616bc21687330da6178c07187c904fe318216ac5ad0b2a0f6c19e859309660c6416a4149867a0d62055c00b050a00041a0828701560f1441385df103a275c41e40ab903a0a1400083530bbe275c1a0881f104a171c0b58287102e0a2464f85af09ca10b40a487c901660fd44b886f30d1e178c312830d0155052600085df0b8e208440a882306ae05242418ced12c902ae05580e286ef275c19e83db08510d862d785ad0b2611342598b2109c50b5600e82d486b3164c2598acc86a7002c413434180160a141748341078a20744eb881e869b23b44eb88f68683209400582e9103a0d04406408b889a022a1a0c2850016209c4eb881f0b8e16bc216844d062a09fc66c87c9191225ec4b8431598ae164c54a8aac800701b431f82510dc217542f480f715d60c1c22181a91776000c027430784a21b8457580f71612110c2338bbb12aa00ac1c7852d0a62142a08bc3f5022d0c1612685af0b5a0cf42ca844d0976007c1ee42e98ada15e4430400b8002002c414857f15c62284469879d108e0a3c14883291246242c12fc7430b86097a172c5190592259c24842cf87760e7c6608ac915bd04860ed86cb02410a5e4f0868684bf040c13585450d121d0c17442338e862caa0f4c13718e9065e08189268017002c144828b050e065c0e4c5c31085065e4058b0312461d0c05c8767105e20d412f85451356040c1fe884317a62cac59b898680170df40058123051e0a440f482b3055e0ac413587631022207c1e283f3032e15742af858318e2224c5ca419784d6207c1f9854506fa31c40cb83f30391065e0cb858483d3002c0918291051e0df40f482330b8631c2119c54506fa31c414b8c1b06522304446878912461a243a18232852f157c2ae8545102e1d8c408881f02d60f141f9889308d21bcc374868f128208ce082818283d3002c0918291051e15140f485c30466306c19488c1111a1e2449186890e862f4c082810316561ab45a2423383d2170c0058545103e05ac1f98589039307243a341e9801631ba09ec3290cb21854328893d040202e428c80f104520334250853108fa2dd43cb41239016306c41e400b862a170c0138579050a04f400582af04d6160c40589d7103a16bc2d6842d09ca1ccc14986ce8017157c29685230a5e170c2a282850016202c41a882f0ece02e454b89d70b5e194432c8657124620ec21686c90c2a252c383874307762a44082813f0b02048c59581e28017157c2ae85230a5e170c22c8545050a0004147829100160ca43288659124624e4364861512961a243a18b3d020a048c1dd82330306275c45e41838abe15742e182e48247148c091834313ae0c12091c37d092202e42af855d0a8a048c59d400b8b86151440b87631022275c40e85af0776035421689e9060e1b4c0828b2b0d1e1a44005413d862a170c01385790a8a15fc142813d04ae0abc158827104d626fc3b288170ec620443e4880b153e275c5be828f05221c5c40e85af0b5a008c0308367077603542ac842d089613944f48ba10da61b2c36785e30cce1c1c07a81830bea01ec04280790a2607a44f1418397e22dac0c186ae827b0c542e180270af215141428001027a202c41a882f0ece146405c89d70b5e))) (q (ReplayFast.packedGroup 6 0x20541ab851309ca2e9a090c7c9000a00046268ced104a07d420f89b30982000c09082bb057a0544553881d0776205441188210aaa0bc42824121883e26cc26086870dee208c501882080e311bc038833506c500c62ac821a800b00144138031108a23dc2a680030402096c532885301cd00c641380b91212002e3cd8a7d031223b2003c56104090016001837d000a31c40918beb000e22b440f888d11821e2412d832903b603444918687194e097a002c2d10a8a000c0008459029a0014405882f0ece20d44198841108620ec05c83c70b86076c0908a6d0d0e183c0a083eb07fa0af42208b2b00621b7a002c0030272001412d8329062600fc0688923117a2224475825f0b86329a002c1390a8a000c40b8763102220544118825103a170c5f982bf057a1b2c0ab89410009001e2e2800b000d04e6343891f0d0a1b24194881510462fcc40e411790460c4c42040f986520376100865114c224e4055c04d009606e2051c6850575022e2e28526800f0f140018007067e0d0c5d9407d931e0c0a034c5c303ea134c15e86850d0e24e44a0805988be2692005c5c500150156168814c80a7251c2c3400b800605ac4a282bf0a5e293a003c003000205ac1f98945057e14bc291855f0d0a1a1c3468939043a1bbc11786e117f603442214005820a040c5954003800a0004003800304d220a2001c00505620abc159825700060eec1b3839f0002002c003890d0bbe2284469879d0fd2318447c882914ee02e42a6890b108e03541008901119a2e84307861312520c9c38382f708b6145a002c001000e000c002815f10520c944234005800e00043f4805300060eec1b3800b121a0a1441480b900aa09fc000800710c6000c4808005116d01562ef8595067a0f8c209876d183e07fc10184b710c5014e00183bb06ce00040058007121a177c2c9859104fe0f8c41488630172080c3b640038002001c005890d0bbe20a400182571609000e0008007108e0a1c02988290a9a02e447c8291051e0ca43288659124618544a586ef0d12242c1e2816b0002234c3ce85c71912321c186800280a700040038847050e218c148828f0016243414d87e902be02cc414820104d22a5c32c86570c4624bc2a68907116e24041e3891914c2130414d87e90bbe164465183e30836102c404876d0232307c1b4805500fa12945a34007800e02ac000828501f2177c2d7842d0a3202e402c8acb019e03540b5837d07760d9c172813f059e327c2a6883500d2095c029802705122c0c10186510cb2195c3b68b7514c230cc364894b0c860f8c1f887cb074a266c4d9828105f6130406e87ec80d316541ed814880a7001c0558001050a03e42ef85af085a146405c80591596033c06a816b07760d9c64f805300d2022c259809b0f962a842e38842811700042ef85af085a146405c8acb01aa05ac22c837d07760d9c17282cf0a9a164c2c88ca304fe0f8c1ed84290fda1f2c51e8a9113460c6c550860f0dd21b1c2e380f708c6258417e80a30d760d7a029c235106a0df41dd82850bbe16bc216836705ca02e428c813f059e022c259809b0f9630cc02981ff0fda09f416a409b992a273a045c235106a177c2c98ca304fe1fb402987ca80b3000405580f90bbe001c04582b106b20ad40b3815f01720d9c14285af085a0eec28c813f059e153441e88350f9615dc04d8c610536107c1408217004e26cc3f6831b05122c0c10184c1107e195c1a4818f0c86016206ec25903760a0c08981fb01ba07040e181a5031e1a5206ec08312a9022e00380ab01720d9c28c83bb00020a1407c85df0b5e10b45d080d5027e153441e8577005e210c04d8acd083602144d9883f0fda13040c781f5140e0bfc04586510cb2195c0ee86c91296190c49783a5037a070c516807d05dd026e2168c9f096621042c883e313460bc4419408b883626cc41f84c10309014e05c82a5140219fc33e80530146186c32c86230725016602c81c2810b106c26f89b280931ba4232400780020a1407c85df0b5e10b464f84e50156016c003825705660abc158826704b200bc62b85950b26009c1f183db09822a546178c8b08ca0a4c3764007815603e402d8001050a177c024802705120a1c581883b106a20bc3b3865913ae18541c2816b1086171c0034049815603e402d8001050a177c2d78c9f01720214024883b13ae113441e814904fe09f43e587ed07ea28f43438c89108502160af816b010a2b3c472808b04fe315c2c98a95191502164eb8138809302ac19489230d12196430a80f900b600042ef80b9050a03c40248229056e026c04288e5190e23aa042c0ab01f200042ef828f0522012415b80b90a9a080453085190652194449c8a1112461a2432c86ef1296188c11a82850b5e10b406e827f022e321c46580850fc9045e1428c9f09ca04f206ec5af089a315c182859306c208541098a950b8e3202042c3f51586045c23180dd010a073a09ec0b90a9a080453088f3115a013409e409b8ca224f464f84e50a32275c4748aa911cd016e1e283c705a222ac0a688ac809302ac19489230d120b0c32c86ef00020a1407c85df0b5e10b4024897108ca0f8c2ca89cf071a07d43f24049809202ac19489230d120b0c05c854d040229840418291051e0a1407c8c9f09ca04f4479404981560ca44918689058602e42a6820114c2) (q (ReplayFast.packedGroup 6 0x239a093c843100a2094104809a81df000c3fd883911c203b640d89c1142a237a074ca150a8623c2055c0ab137e02dc3f6880b03ea0b0c343884114f620fa05bc579016e26fc1688c3718ba049c0fa80ef0586320c342868b12721c1c07484e50b5a0a1409686c501d904b6413881d15c201a2093c7eb0fea200c40087fd023711d406a800d022f0a1461c85ad021310b42728bbc81df07d416186850d1624e438380e301d213942d68285027603b663188e681d307d40998c130a21038e34389410d0a1b2441388151046208440e82f10c22035456c40b7937e000c3fd88e110362d4c10082c30d0e247c4a888da815726fc41288430402201404dc90911fa2134046c18f0249016e4e088d7009f0c8c496400d857e002649d82b8800b064c0764003800200244238009000200144148ae304d21fa42ef890104ae318447c890b0b8e0f140b5854d017222843ce800304020c8404880cd01a2003416086870d121a3448f89290bb61bbc5238cb515d603dc0c580b70ba2172436f85e5088603a4027400d80120004414800515c6095c2ef82690fd2318447c83c5017205ac001832101a20244100826704b2240448585c70a9a2284469879d03f207c4006806d0c7e06a40c5818100b6088a043c08719921faa043c26d04ce1f2203ac0791236049a01dc12f011a04aa017c1951089002600080090bbe001412b859507c602ac2a6826904b200bc013803b0fa21d743eb87df159e0f143f287e10f9608043ea8cef05ba021a01dc005005e099c00085df04ae164c2ca8c57082632841e2816b0002177c00282570b2a104c133854d01720f8c2c9807501c6137400981f71642329400a809b00760b143418cef05ba0804043c0870dd1038e03a880519be0712055c009000a02ac071825d004d038e00282d9103e20543e488251042171c14c40ab801200042ef800504ae1654209859318ae2c74004800504ae00042ef8c61114e16542098c61103e038c40a87eb104a05ac1ab81f50b8e2e9a048c0d50641021e05c89290dee0c9c394400b80261d945be824d0c3a093c38b81b1036a2ab4083806100f2311c19a83390122046c01c40098012209c05c89090006002c47b816b078a214c422832101aa23b41cf88b50006000400588f7078a05ac41380b9000a07343f38799113a233c4df82570642034406680ab0046018405b81b3010e071c0d1800d11fd02de2a686850d0e1a3449c891f12521bbc1508a4715d62eec0bd8c7a815700144df8cbb039a1f9c009857904ae045c397400d82d60f1405c80030642033406882010a9a07c418385d5148e32d4076400b904e02e40054009800a09ac405800d103a156406a83bb000a09ac41285c3039a1f2440888170ec615144df8cbb04ae000c40a8009103e05ac1f98cef0472267c07786e70de610d405b89390d1e058405581b28013004c3b2800902121c5c090c0611882246c0e381d1036a138419a841d012211bc2258078821315e4084820f16fa07dc15382cc8013111c206800918610036002826b104a015440f800d1029045e10a8116801b0fcc0b5800504d620443b18545137e06ec1ab8cef0dd21bac49486f70d422084265800c822f004c0848379025a0c62077c6bf15210016000800501de23bc41480b91216241c45b8501120103be00280011052000c423832904b61964064894b05a222dc13c890080b71ddc15040578d0a1a1c49c8941045e14bc308400580b6001407788a700ad03be001837d1206208c66a88f3022e210202bc05b000a02cc0af800301de015c41988151166153408bc5c7046d015e1fa80b302be000c02b85c702ee33ba02bc825108622644658c7f0a9a015a077c81f01de22b207cc42d12fa0afa077c54d0a32223446080f91079037614b82be80b7016c1dd83c705a2053445540ab83e217d202dc00505a20534059800302be016c08b80ab01b9016e40e854d00b5037642188330a0220fa055c00301aa0c4c40a80ef1041016e62e80b3107622f4444881d115623a406e8ce680af08045308a3d0cbe02aa002c121000a000c09c80570f960ca418989230fba1a240a380550fbd015e05c8003027e04f41f1805714de28f43438147029220f202bc13d07c604fc05c8003073e016c51e8687028e20f445683290cb2252c02b838a827b000409f85df0006273c0918a970cae248c4978689028e04f20a4c31311c904f64d984c10b2a0a0409e414782d6171c15f413d8ffe22b409e88f0827f00042ef8003189a107c14d82811366048c2608071152e196432b894b125e153405c813f0626266c635883e827f1ff445588e7027b063c51841398fca04840028003027e04e41f180030002177c09e80b90a320e7c02d8a3d0cbe210c47a8899119622cc1008a650156240a09fc003024204e40908005139e048c28c80271606194449c8b3d12461a2432c894b0c2a19a400085df0b2a0a04001813d0a9a02e41cf805b1166210c47a88991196201412d80d1019a0a840b58a6515d60aec42b808303da292442d825103022c2c30f8714827b107c14d89b300e204e6421831311d501c64eb844900e205144da81eb0555048e1008203105501c64eb844900e10486090881f078a05ac3e48001000a177c00188250b8e0afc345868d0e0e1bbc09183e3028d048e2e3816b0b2a26cc67684c103ea) (ReplayFast.packedGroup 6 0xe9a060c26d19121a242ed8b9d0d1a1bbc34585c702be0f2429483f907d2171c1e48bbb03ea03dc07881410682012c0668443051e1b7c36e85d10d2206640d384eb03c902de00480b70181038e3a18056816f032405b88070292211205bc5c3016e1fb441f8295101502de2e1815f016e03ba064c7c70f961f8c3e486c50fc1030600488051212000c3f2815f04de020e42182d111be22cc61b890311d6209406a82010162308a038c5ad021216ba035c2bf0d0a1a1c49c894118aa0ec42c340458d0a1a1c34586c912821c1c2c381750a5a2d72004c113000600242b680450ff61fb43b087f30fd6109458d89c90402164401384c1050e2004038854b0ffa035463183010cbe199449c80a5016a02a448f866b0dee18543428c790316174432680c10ffe05ac0a383bf14a230bc07a808303fa0f2c03581d50b9e08f2060ca0905ae284a04fc16b0b8e03540064045800600242cd809f008a20e44058b1b004e20fc2a5818f13f2195c4978843145a210204fc25704ce260c40d40458012011458d8027013e0a1c2b6842500e2146405580d518c6197c332891f0da200bc46388af11f60d941e08be28157239c47586c511d1027e2b6842504120a1c02c881f02d601c440e8a5103ea2092038c371118d01662b6809f118e205440e8c5d10460d9406a89a507820bc444040458006002440d804511b600bc49186891912237a022c003103615b40898a2111b216444e78071004e235c1438c630cbe247c46d802f8a96063c63c40098012011440588450fda00bc41f884309ae151c64481f50d0e282c48f852f12a10116004816b000626fc02287fb100e1fac2e282010a8e02ac15f800d0d0e032406a891f12821ff4496837100b203941d78b5f0b0203e2055c045100e00243f585470b8a1fdc3f98761137e200440284cb00d21a1c48f8941125a31e43b586110b1602d405480738316157c1fb892680d30a441478547061a015c3a48961125a31e405a88a280b3151c48f8941125a2e142c5405792a60c342ba4045801226fc022882711fe152c0c78c7912461a246448908808b05ac2e28069057e1a143438939123e2504039804500ae0804631895111cd015e5708821103a135c02c40458d0e2504570865b0d0a24e4672868d0dde247c1b8804504020ae4525892d12a22d7c06480cd030e06340728891118a157c1d78927085a0c7a022c371008a1a1c4a08ae10cb61a1449c8ce50dee205c408882109ae20942c58c550b0e0f8c1fb83e700ae14ac5c881430d62033416b81790322175a046c81d102a208c178803080e717140b582bf0d0a24e46728687123e000c45c88851036270415c8a4b015603440c381f303da0652034c5c502d60a141478291050e009c2bc80e915c201a4060855901aa0efc04680ed109a038c345868d03ea20c438386ef14c60e0458889f100e501a6570812707c601a2060c8bd111220743c285470181049e2e2808d01da301c34340ed904a22644658795018102366448953104a22644658795011903a600188b90f02221440d89c101830234055c5c504de05ac4a98687123e2504525892d0cb6061c0c680a90ba2175c5f4855f05ce249c1fb897e811b0a44147826f03e615d44a6808c80d30dc41f28396801302ac0a880030012009c10c8069107221145c787ed107a210c0c2841909a607d4239834f15c22872034c06911ee1ffc07488f480d30a1c00180690ff6201c0bb88050832158455387fd0fd6200404dcc6313fa1842034c16100d210645538c5d15c204fc0934069800603b2004c009100e05844224009800626fc0a8800910721fb441e880b1086061420c854709a607d4239834f107e28740c789328013000c4df816702ae054400487fb0ffe1fac3b087f30fee106428c8547154e11b423988050fea1ff4216834f10060f0406a8bfd10020bc423a819b033a132c1d5869f0da60b8406040098af208d40a880090b8623d42e188250a3204f420c8aa7027d0026034881f0402151c096809b001221b40708c6c825b151c3c488c1111a059c0ab828f056a17d431c808d0cae248c32186890e8623d432d84d30b16161c0c1832b0382070c0be81ac811b151c5258187032901a60a8808d030210645538ae1025a01a44128201013504b640e812d11d5060600188b90f02221440d89c10302015446b418181aa318c18e865f127202a405a891f031102360b3815702a2000c142828f056a30e44eb85ad085a13940c0841908e60d3c42681a50346208c47d82010119068e06a8ae1109a068c100809b158e2874457852b1779068e41288150782068a0d2c81d11d6239c56388e8830322e43c0881b1382235c63e85f50402035431c88db09ae063c4a886510cae248c49c86430e8608c40df865b030206b20d1c32f0e390656525818d17b10026004886c83131a140f082bd03da091209ec00311bd02ae05589bf02ee061409e852711ed06160e4884482ef201c2e18804827b04f420c82d1029a317409f81619212052641389050d8a23fa09fc5c3109a2b8441288b3120623f4475820107820bc423a818f01aa0e0c499836517c104f600188e10273170c46f40ab815603be0778026824f285409340ef843203bc1688c37024e04e44228b8f0fda202c420883f031e163a09cc28704120afc3428939134a20743fe812d8276)))) (q (q (ReplayFast.packedGroup 6 0x20ec41981851082057c208830907820bc415f818b0e161d2455b884509961dc4022863103e2067a01bc92d0eee01d2008c0110af215dc2d785ad021e00dc00a81b50966072a01bc311082a13f401b81b10a7e095203ac2010046003c28c828513b2318c03d88bd111206e4474405180be02944278579018e0dd410a854108a612d425c84bd0b5a0f540e58285072a01441f180750f9606140af80dd108901d6496831d0cb2035431187dd02be0462037c00900260154005804700ea01dc03780ab04d6004c051803d807a2e6a055c009008e002c02a801300ea01dc037885302d615e40518b9b011a0dd43b482d2814709ec03080390f0606d40e3408d97360dd438787110de2046c354406f818a01ba03bc05f04f6004c47b883d0f162234460878911ca23d423088f1011609ac10080d5099601dc142828f052232b408f8731072e008c1f188ad0b161d240928bd112c2062c295848517b101d613d80130af2106403a839d006a31040e8812f038e2b4412385ac80eb017c05280c501861c3c388872f0e4a1bc4354847501aa09ac08b831c80e3151c0b58201019224b4530803f01aa248c07388eb117a2224051406f82d6029406187110e5e1c9406a83bf04d6151c064406782d614641108651124624e43448b3d057e2c1c143882f106a211405b884280bf151c2a588fe80af0fec4f08687058607641868547125a0a4432c89230c461d0c08c8bd3184e0fbc196825280ab108c023400b808e002c0138423104e32ec033400b80ae029402380090af2202c4138423103a035400587c902be09c402a8285104a170c57080751041002e3b2857904f6002c4ec805f038e09ec0da8247196200ea02bc047104e015c0378285001206ec15382a910161d8c40b88110eca01e403d8423103a0354038881f104a089c2e187c915c220840af827100eb132c035407181aa15640b585c5077e0a74078860d0c1e184c49c86c90436250438389a51226245411585210a5e082c21781d70c0e175460286310b0a068422d849d0a1d015e023805700df009c5c4842300cf158440a8ae11042202c412881d0782132c143808d0b861cf42c34057808e00242bc805700ab20744058815104601c4410400b8eca004c13d8b7d00aa019c005839b00c204bc12481c680af1d9453e83710af2015c4e98399066e019c215844d0081019e3b2801304f62df46588317036a01840e3405786e20f9202ac01304f62df4607404780aa029400188e1110a1e0445c8009037620e402388d718fa035407a8c9710a2151c05a80a904021f6c02b80270ac20a1c631865f0cca247c33586d118f208fc120817d00b6055c07580ab0b9d016e2a3828718c6197c48f8c7904021584335823f02fa174431d85cd0c96090404b8a510b8607540d581fd0616019c2e740578006004c13d805b02a205ac46c8057021a0a9c1548713001e01d202dc00311c203d464b827b0006235c06a805b001a171446c8057054e0aa403a806f1321015e2bc80570b5d016e13d80130af20a1461c8b7d0e26018402b805b02960be202dc3db1869015e009857904f62df43898061188215dc22580571321011e001883900aa23844428781117200240dd80f50a32325c1008139008e009c143809702a205ac07088d9045e2a9c32f83e319b5011e00180a501ea21443ed804700b605ac46c405b8006016c41c405780c2015a02dc003014a03d442887db008e23642e280a9016a151c1cf88850f0222e42cd88df00b6051c006834b0d0e1a3406880e5123e25043778c7917a605ec2e685d10dba2fa42af822d124d016e13d80130af20a1461c8b7d089a114438980611882264402bc78f00721f4c19c873a808f09ec2bc814d13ae011c15382a900e9015600188e101ea325c41c805511ae015c0b583bf00b5015e004800311c203d441c8547192e015446b80d50602009c49686511272318c14288d900ae03b402d40578af2000c0af87db04f6004c5be8713001e048202ac00301ea151c41c892d12461d0c34488850f0222e402a816b0b8a0afc02b88de81eb000c40d40ef850e0032074c1f103f22802071c2030a321cf43a486690d1e2584161821f03f217d45ec861b02fe05f4395824306da0402064c95d1259030604380b5040615842a3826b0a3219b433489230d0a1cf44fc82bd0b0e07c46028bd906da05fc3594087840615842a3826b1292021c32889230cd21a243a18241057a1b042c3404981620fec1df89e1009102de2a3826b1292021c56d892307ee0f9c1194097840615842a3826b057e1a143438669123e250411f8241129227e44d5858702fa12a404b83cf016a1cda055c3d307a20e9a03ec2e1009601f2038c47500e1028e34480e2810f26ac4a689488013002405b80e90192021c05187ed101602c4420883f145a063c62d40a38182057c0518c5f0ffa1fac05880cd07821fd2051c0ab0ab207d40af856d014602c406683c119061b1445740a3902a208c41083c108ea045c04680a2815702ac40e40ed878222a2066c20101aa0332060c59b0006108c45488b90f0222143fd8839103602c4060805580aa2362064c0e900120322074c0090fca20141368082812302c410080d50ab2057c5ce860f123e02441108c390a3e10b45d0408382be000c04140cd812203c461c860d0c1e10b4364891f1842) (q (ReplayFast.packedGroup 6 0x174a07cc0790d2103de03c86b081eb01e42ec40f180f217d2036c07900d903be03c86aa81db01e42ea40eb80f22552074c3711811023e06f808f01b9015e2e18056804309c401040e783b2078a003c519000d03962da8386809b0f2402640e38b8e219a00dc54b003500be133802e81c3116422a409388e2024a06fc46d01250376235809281a311cc04940cd82e2024a065c40b0125031e22580928183111c04940b78892024a05ac41b012502ae20c8092815305cc04940a1883e024a045c417012501e63d9886b00020024469406780ea0bd453a40538026022c007403b807601e409540338ac2250c0338053026a00ca04bc547012d027e13a84010b15026e2da8a8a812f0994490409381260004439409390e623e400487ba81232464031404d809a296a046c2d112ed003e00781428117003c08f4087801e0b4a03cc00f137500fe0078078803302c413a892c802f0fcc2e0854505ba132c045852d0a6200fa007c019001e005c39180870e59022e16e8549078617041f980df117e0e22043c019001e005c042c00100121b8a024c049126228b2041c26319cd01ee329861080ef063c0284075850225aa039c5d5130e001457640638f7e018c43b40718abe0f9c2c2406f81a2054c078406982ca09a41614067848225642c3404380c2010a031c0010012241a02fc543125501760e9819680b7196c14681030d5500a606a80b90402146435e86c712721b244b085e318c608c44f6822301e603c40f481df005202044aa806d05e218d467d40598ada165202bcbd307de16c44c38b2b02c5011e02387f080ab000c00488e3084623ba028c543024a24cc2998a548093152c4a7404789ba0282022c54b132e089201fc6fb0b0900de00987a2806707e40f88680804b139c12540218b860fbc15e82bf02aa2caa00dc203031e098410f40118b1e0d14687400d85222cb2005c2c905960ea2004c00900160044019800d0b3633142b684230036009c3e68123006e2b3c01085c7004a26cc61683e30842085c252803f008a0efc0588091105e1d9c41a883f0a96088456d865903e207e431186ef01f60fe448840258022002c004800d0b363314019842300361f3401b80210b8e2b3c09180270ada130426f84dd042e0f2c01f804501620efc048882f0ece20d441f854b04422b6c5308659124607c40fc86230dde1a241fc8147160e0a144c38c9f0b5e15a423b84e5085a12c45dd823b12aa009408a4045959e1f7c3e585c701aa03ba01fc83b11ca1f7447382870b8e024a01bc56d010a249426e8c1106e6085a00dc5190b3633142b6827d19462e6462b859509ba2b3c2078c53068e09dc6468269003500ce0068033004e166c66287c90846202c40e8209050e269449c868512b6171c40f841700b100ce2b6827d1946315c2ca84dd05d500460058009104a166c0068cc50ada00443e680830fc9006e05883bf0199004613e8ca30b2a103c590400d827a000c2b6800d0fb6057c44288b905a2321446e8839103622a446d89bd08ea09a44288201125a194432c8657124624e4377892f0d1230940088027050e26bc0fc81b8802322a42b6827d0196315c2ca873907c6102c1eb83d911b20eb464e8528801b0a0417a88c30b25002e005800903760154008802702462dcc019800d105e1d9c41a8845108620f45c7883b0a8e022c0b58067012e02c405a80a905120a2c071833a801b0a1c01b85610a8e022c006801b02ae059c0b580b50152038444688c10f12239447a82b90182197c49c823f123e2504342821f17a6329c25f4037921223dc04f88ec8067002c0088b73004e015402380090376017c01b8287003600cc05887e70fca1f743f085610b86026a01bc05f16e6048c28c882f0ece20d44228843107e2e3c41d8185106621042658125090a184417884750326062c39e8749127a1cac347849f06de2c1c277893480671064089805f16e6006c05280b5015226141ce837506e60b5c01a803302a200dc48488ed11fe22d448280d514a20f04178847501de1434284869e806f00342e187951132232c02d88ea806704a4088846c801b0a1c006803f01aa22f4444809680370a1c180803f01aa034447688eb117a22242e180868023002c037884f046a015402380090b36006c0088acf00be00844298045016202d405487e70fa21d743eb87dd0fca1f843e584cb0402035400680690d0e247c4a0821f17a61844039858a80431f7c05880328023213c02f80210ed220bc3b388350f962114421883f030a2104265847517a20dd401e872500220a144ec830900ba00e437f8bc08043017c4278021001e00444ec803700ea017401c80b10cbe0b5c3f387e50fc61f8437b84751255004600785790aee00442d785ad00ba018c225801509f601e2010c84f0af22e6c1ba803d0e1a057c010403d8a7e14f4543402197360dd401e80210b86023200dc00b00de213c11a80550b36029400d8acf00660116429884f00be01143b388350f962114421883f10760fec265804901ba25fc21a80e8808b017c429884f125a248c34482bf008a0efc3ee88ed00ae23aa022c85300e2032406a88ec80672b3c28c883d11ca0ab4066401b80de01540058047001200cc063801b00a100ce005804700be0294037884f00aa1464004803300220a1401b882f0ece20d43e58843107e) (ReplayFast.packedGroup 6 0x1f0402c85c702ce05843d3811b0f520dec3de86870a96247c49680a5142d00be017801502c610842c8402f807600bc0b480270002003409380530b8e03f2029c11b02d2049c0b280090f8216443d383e306f61a3437784230f721ec41de85288077058401d801502d2050a01dc421025900be01780748027004c029402f82ea05f2009c01304d2046c135825904ce095c174859302d2058c00a841300b1004e133826902362dcc135825702aa004c017803b01461cba01dc215007500be06280c30e5d00760a5801d0d0e247c017806500f500760a5807f050e007203fc07f10da04ca00ec01d00ff171c099401d82660a14000800d004e15e40a5820100f607d45d2811b003a327c13f833d014e056c00a401d80f6052c001801c80fb055c08d402d805a1a9a03dc7b700130004004800c80ef2e342c34067816e003202dc1310235015e209811a806708042a58287012e00cc08f874880ab02cc07f401d8f821f0c0b880570e92258405f87ad0eb2074c0f081f50b8601543438bbf058604dc38f84d3003a039c076401d80ae1d243d687590c8a170c0fa80550d0e0b0c269837d00fe070c0c7801c80af07d42e187590f5a01543438bbf058604dc38f854d09a62f4c2c581050206027c07d83f30c5205bc044851680ab153448f805a80a70004006403b82f200ea027c735016a032c59180470b25010e048886880572dcc021884e801b20a4539800c801f13441fb8c26801b21f40bd88e300aa003c0068062801f243422b890b1052099c12c826910c6046c2128067023a0dcc007400d9202211c0bd88e300ee1f14029890b10fa04f402a890d02d620a410085190f3a11d40248057125a194432b8923127a24bc3448c87061a051c027800d01ea0f241df869b0e360bcc251849f0452140c09a8a69005603aa027c90b0f8a20a443e8077108e24b44918689028e19440b5817b11c6080402780c911de0dc4114814c80af115c41480a50162285c033811a80ab1f1403b887d02d6014c4858847105222843ce8a6b00aa018c45b83bf01aa0bc40258bfd06ba04f4480807d17be19640cd811280a7242c2e3887c80431a243a18ca70b62015c1488020808702ac009815700a6003c0438061008603040664077905205ec471817f14d615fc4858847040214643ce88b7133a018c21187c510fa2a2448088ef00ee014406a8193031601ec431815f023602ac009800f010e028e06280a282bf02c40af8c2282ff21f44868457024e242c42388291202018c09786c502c605f60b4801482f71f14001887c82732e2c076410f8156046a03dc2f108ea132c52c856100f61cf416d893d0e56009408740118996151c008411b8f421f3c00480010fd103be08d8bdb01dd036e06d813882ab1f0c00188e080f31ec400188a880530f042a583670051007e0588078802b007c00a40858b8204ca00ec06511b5005600e8015010a1cb2060c1e7018101960aa8874807700ec032412d9a1204b2032c0650259019e033812c80eb01d40964043808604b2051c0a3025905e61e6812c807b00f4096417787aa04b20bac2f5025905ce0dd89be82e306ec1394013802604b20b6c1af025905a626e812c80c301840964167850204b20b1c4df0259058613e812c82af09ec096413390f2055c07ec0090f81029e2b88c8e813b084407e80a706de027436983a881e702c42a3831c81bf06c409640c1838e04b2029c12d0156014a050c7ab00021f1422b8163025a02842c884dd09be32a406085af0b56037c04781eb01e502863d587a502ce1ea410182590f7a152c3e087590f5a0f8c050808b02c21e843db84a510a2297432c8657129624bc0b4816d026634341c841338a620dfc1b58369026601120b6c7ab0f4a152c52e8659129634341c5416782c604b43d580010f8a09f4651805909ba05820b1c7bd00c61eac3e087a50d8a1e9a0b0c0cb016a32a20adc56f0966164a0abc90b000221e20aac0030f7905463dc800311ad05362ab8bfe809b1b345dd404b85e21a94026855517fa03540cd819d0095052e4078001105200243d2414986660d8a0a2c4c1099e050e651812c827b329c09e8684824b056c0b680f0819b033409241418092018a09fc4ad095504f649e8939122e06741478a9a82730a4411740bb92c21a3c134811f036e329c14880ba826b12345a5847509f101760828bd300b903be2ae855f01dd0256106809482670014077412d8fe204b43d140298052310a097c40f0ae20dcc463412d80020024404412b8cb2195c4a5892f0e5104a626789f7134204ca03dc4750a86170c265856100f61232071c0e3134228b208cc56b06da2f82043c375010d016e4a0812900b503ce0a2803e806f1ea43d0803707c101de26b807681030f0c60e406f8452077c058892d0cb2185403780f30192020408040ad815a0462094c1d303dd049e0458590824b02a401f410b8ac2163203cc54704ea013a01dc57d021600ea025c2f106ae1a943688bc707520eac025836f086a1744076403380f200ca039c07900e5017603c805c805301e4014405b80f2016a091c07915ed015e03c8056804301e4010412180f2249a08fc079061102ee03c80ba823701e45f7411980f22fb208bc0791655045603c89ca822701e45ec411180f215d2087c07916dd043603c843a820301e415140fb80f2))) (q (ReplayFast.packedGroup 5 0x2d4127401781be093200ac0c1017e1652006c0670019002e00a889e800f018c43a82d110d221e400d887b099611d440785470a32005c02c88650ede20b410087ab186e21c417880d507822ff40ce800b01ca001c03a80190162007c03786570106054c0ae8089023224bc201807280172ff40ce83c101aa0bc44078519003621ec00b805910f221943b7802b09b602145138bdf0062012c08086650571001e4168879002e016443487ab05a230dc4388bfd033a0354407820108ea006c43d85470a3221943b7800b008201240728023021e001c176833102ee0374068816d014602a401f4007901e006c43d801700b20e741ca80a506ca00f4003884880470f0417884cb08ea02141ab8bdf00620d54380869f01ea139c16d80f68017005c02c80c30046203c416820105a221a443c801b10f6132c23a85470a321dbc3d58c37009221c403082f101aa0f045fe819b033a00e416b805f0d3e1bd41a8835b0d9224f4012800a8083005c02c8723010e02f45cd403181a6056421a804c8037018c0188041002e0164407806310ea1eac23a8879011600c427682d110d220b461b820110e2290c5de870b085a258406e808f0292095c2a5884b003500c600b80590f56108c43888690782115c43c88650ede04bc031887505e211d4416880f00860a1463180310cca1bd40258a2d008e049a021c0ab0212029a020c01700b221e44348a2710e20104046814f01660c3c20780e88037031405f801b109100a627280a6802f21e4407887510d20b7441687ab01720f1c03f876f0402153443280170052132c43d8145009e018c4248257018a11d41948207008a194432c800512960154091402990d2203c3b7882d10ea1eac014887110f20b7405c83c700fe005c095832904ae010c37a86fd1296310c1b2852d009e018c168887b0136031a021c04310e901fe2a680ca802f203c434887510f2005c43d882d0f5602e4064873507c6288c36386c312c224bc04884c1028a164c4248b2300fe02da065c4cf031e04ac52340c984ae031419489571451031e03383ac818b059c08d40a98152046a030c0610235030e062811a8183109408d40bf84fe046a05ec0c3023502de213811a816b041c08d40b38b360382006c5ab001902ae2d7800c814f16b400640a3818e003204fc2a700190276154800c812f15e400640738a9601ca005c00b021900862e18020805705c40154089819e0272041c265021501fe2a6808280f7156406d407584ea03ca003c547000d01960098c7880b301ec4374053880202f42e1854700260b8c49185dd058e008201dcca7027100be004802f081e004c0508001001a) (q (ReplayFast.packedGroup 4 0x1d243a289390d1e25843838b8b0076088428780f100da18c400280950e3202640d08135027e11d416d80770abe03e2007c1f903e2004c26585c50a8601c400780ef0ed6044407c8117000a049406b806a8033171437f86f90d1e1d0c5c58071001e045a006c007002e0034003801b0296004c004820102821f02006c007001a005e00487a6801b0034211814b001a001c00d85190a96004c004820100461eb43ac87c10f72132c2e180630f6200cc23a82f1004e01440c58017004202ec49186f90e0a1d24110805f004a0fbc056401780fa043c01b839d172600d400b80a900b50036003801b0032052c00980590006008c3e085c309961d643d680670f4e00cc0298027012e007c00680a909ca024c03c834f0906018a00cc15100b2000c3d387590f5a008c3e084cb0b86052c009803300a6009c04b801c802f01f400c8017007d007e0338097001a007c055402381421f0a00fc1eb013a00fa00ec2010026150c1b3801d0316064c00f8651124624e43a1807b020604145e980fb0242187c05780d90bf5007e0c9818b09960804009854303a6001402e873d0e921d1449c868f0e0e01ec65380ed03f20b0c15e8c15050a00a200ec4cb0026014200ac00108ae005400e401b90ea00243de4019812e027400c4017812e027c00b401980fa) (ReplayFast.packedGroup 3 0x18001000d000e00380050006003400d814b0a9600240c787c10b8e07d400b806913260192002c007000a000c006801b029600243e085c70f4e04ec00a8caa800b04cc0038003001a006c0b9814b031e152c0fa84cf0b8e018c0718a2d025222d443f86ff0df2139c2c780110c8a1c842af81c3005a145a001c133000e0034005800508ae006c001802f0295000e02c80030f4a02043d8400b800a031422b833d0b2616540b480570015001600380090f8604cc00d814b000e00343d687590f4e1ec41ab85c50026132c028818b0a32150c100811503e207e400780190e7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2215267 : (runProg 6 (evenMask 217) (s2215267,get4 s2215267 0) p2215267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h84 h92 h116 h124
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u116 (R u92 Z3087 92) 116) 124)
  have u122 := (R u124 (R u116 (R u92 Z3093 92) 116) 124)
  have u128 := (R u124 (R u116 (R u92 Z3096 92) 116) 124)
  have u108 := (R u124 (R u116 (R u92 Z3098 92) 116) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2215267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4011 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1239 57),Z2348,Z3403⟩,⟨⟨(R u7 Z339 7),(R Z4080 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1546,(R u121 Z2532 121),Z3610⟩,⟨⟨(R Z621 u5 5),(R Z4157 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1839 u52 52),Z2862,Z3784⟩,⟨(R u1 Z823 1),Z2122,Z3166,Z3921⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4028 u90 90) u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1311 u28 28),Z2372,Z3452⟩,⟨⟨(R u65 Z418 65),Z4101,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1572,(R Z2616 u52 52),Z3654⟩,⟨Z687,(R u37 Z1908 37),(R u57 Z2918 57),Z3828⟩,⟨(R Z940 u20 20),Z2179,Z3232,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4045 u91 91) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1470,Z2406,Z3530⟩,⟨⟨Z465,Z4118,Z465,Z465⟩,(R Z1631 u28 28),Z2753,Z3710⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1971 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3875⟩,⟨Z1100,Z2232,Z3278,(R (R Z3956 u76 76) u120 120)⟩⟩,⟨⟨⟨Z290,Z4063,Z290,Z290⟩,Z1505,Z2456,Z3575⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,Z1728,(R (R Z2800 u114 114) u120 120),Z3754⟩,⟨Z771,(R (R Z2058 u100 100) u120 120),(R u57 Z3112 57),Z3901⟩,⟨(R u7 Z1148 7),Z2325,Z3337,(R Z3974 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4016,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1248 57),Z2354,Z3425⟩,⟨⟨(R u7 Z343 7),Z4087,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1555,Z2559,Z3616⟩,⟨⟨Z631,(R Z4163 u120 120),Z631,Z631⟩,(R u37 Z1875 37),Z2874,Z3791⟩,⟨Z871,Z2138,Z3181,Z3925⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4033 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1358,Z2377,Z3472⟩,⟨⟨Z443,(R Z4105 u100 100),Z443,Z443⟩,Z1595,(R u37 Z2710 37),Z3663⟩,⟨Z700,(R u37 Z1913 37),(R u57 Z2922 57),Z3832⟩,⟨(R Z1044 u5 5),Z2194,Z3236,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4050 u96 96),Z152,Z152⟩,Z1490,Z2414,Z3545⟩,⟨⟨Z493,(R Z4123 u115 115),Z493,Z493⟩,(R u37 (R u1 Z1672 1) 37),Z2762,Z3716⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2954 57),Z3879⟩,⟨(R (R Z1124 u82 82) u88 88),Z2241,Z3317,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4067 u96 96) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1512,Z2461,Z3589⟩,⟨⟨Z557,(R Z4142 u115 115),Z557,Z557⟩,Z1735,Z2808,Z3759⟩,⟨Z776,(R u57 Z2070 57),(R u57 Z3123 57),(R Z3906 u91 91)⟩,⟨(R u71 Z1171 71),Z2333,Z3353,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1254 57),Z2362,Z3434⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4091 u114 114),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,Z1559,(R Z2564 u52 52),Z3620⟩,⟨(R Z651 u69 69),(R u101 Z1892 101),(R Z2881 u52 52),Z3805⟩,⟨Z883,Z2142,(R (R Z3205 u122 122) u128 128),(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4037 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1365 u28 28),Z2385,Z3501⟩,⟨⟨Z452,(R (R Z4109 u100 100) u115 115),Z452,Z452⟩,Z1609,Z2722,Z3670⟩,⟨Z704,(R u101 Z1932 101),(R u57 Z2926 57),Z3840⟩,⟨Z1051,(R (R Z2220 u108 108) u123 123),(R (R Z3262 u123 123) u128 128),(R (R Z3948 u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,Z1497,Z2427,Z3563⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,(R u101 (R u65 Z1698 65) 101),Z2767,Z3722⟩,⟨Z758,Z2023,(R u57 Z3011 57),Z3883⟩,⟨(R (R Z1128 u82 82) u88 88),(R u37 Z2291 37),Z3322,Z3966⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4071 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1516,(R (R Z2486 u108 108) u128 128),Z3596⟩,⟨⟨(R Z569 u28 28),(R Z4147 u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1773,Z2815,Z3763⟩,⟨Z788,(R u121 Z2093 121),(R u121 Z3137 121),(R Z3910 u96 96)⟩,⟨Z1191,Z2340,Z3376,(R Z4002 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1293,Z2368,Z3441⟩,⟨⟨(R u1 Z396 1),(R Z4095 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1566,Z2607,Z3645⟩,⟨Z678,(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57),Z3824⟩,⟨Z928,(R (R Z2167 u108 108) u122 122),(R (R Z3210 u122 122) u128 128),Z3935⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4041 u91 91),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,Z1450,Z2394,Z3519⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,Z1620,(R u101 Z2738 101),Z3690⟩,⟨(R u7 Z714 7),(R u101 Z1937 101),(R u121 Z2940 121),Z3866⟩,⟨(R Z1075 u69 69),Z2225,Z3268,(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4058,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1501,Z2435,Z3569⟩,⟨⟨Z509,Z4133,Z509,Z509⟩,Z1723,Z2773,Z3746⟩,⟨Z765,Z2029,(R u57 Z3015 57),(R Z3895 u76 76)⟩,⟨(R u7 Z1137 7),(R u101 Z2307 101),Z3328,Z3970⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4075 u96 96) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1525,(R u57 Z2497 57),Z3603⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R (R Z1814 u100 100) u115 115),Z2832,Z3778⟩,⟨Z811,(R u121 Z2106 121),(R u121 Z3144 121),(R Z3915 u100 100)⟩,⟨Z1202,Z2344,Z3386,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4012 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 Z1242 57),Z2349,Z3410⟩,⟨⟨(R u7 Z340 7),Z4083,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1547 u90 90) u96 96),(R (R Z2537 u114 114) u115 115),Z3613⟩,⟨⟨(R Z623 u5 5),(R (R Z4158 u115 115) u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1842 u52 52),Z2863,Z3786⟩,⟨(R u1 Z827 1),Z2124,Z3167,Z3922⟩⟩,⟨⟨⟨Z35,(R (R Z4029 u90 90) u115 115),Z35,Z35⟩,(R Z1312 u28 28),Z2373,Z3456⟩,⟨⟨Z436,Z4102,Z436,Z436⟩,Z1577,(R Z2618 u52 52),Z3656⟩,⟨Z689,(R u37 Z1910 37),(R u57 Z2919 57),Z3829⟩,⟨Z1023,Z2185,Z3233,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4046 u91 91) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1472,Z2408,Z3531⟩,⟨⟨Z473,Z4119,Z473,Z473⟩,(R Z1632 u28 28),Z2754,Z3712⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2951 57),Z3876⟩,⟨Z1102,Z2234,Z3279,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z292,Z4064,Z292,Z292⟩,Z1506,Z2457,Z3577⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,Z1729,(R (R Z2802 u114 114) u120 120),Z3756⟩,⟨Z772,(R (R Z2060 u100 100) u120 120),(R u57 Z3116 57),(R Z3903 u90 90)⟩,⟨(R u7 Z1149 7),Z2329,Z3339,(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4017 u90 90) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 Z1250 57),Z2358,Z3427⟩,⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1556,Z2560,Z3617⟩,⟨⟨Z635,(R Z4164 u120 120),Z635,Z635⟩,(R u37 Z1885 37),Z2875,Z3792⟩,⟨Z873,Z2139,Z3182,Z3926⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4034 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1362 u28 28),Z2379,Z3488⟩,⟨⟨Z444,(R Z4106 u100 100),Z444,Z444⟩,(R (R Z1600 u91 91) u96 96),(R u37 Z2712 37),Z3665⟩,⟨Z701,(R u37 Z1914 37),(R u57 Z2923 57),Z3833⟩,⟨(R Z1046 u5 5),Z2195,(R (R Z3258 u123 123) u128 128),(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨Z156,Z4051,Z156,Z156⟩,Z1494,Z2418,Z3546⟩,⟨⟨Z494,(R Z4124 u120 120),Z494,Z494⟩,(R u37 (R u1 Z1677 1) 37),Z2764,Z3718⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2955 57),Z3880⟩,⟨(R (R Z1125 u82 82) u88 88),Z2276,Z3318,(R Z3963 u91 91)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4068 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1513,(R (R Z2482 u108 108) u128 128),Z3591⟩,⟨⟨Z559,(R Z4143 u120 120),Z559,Z559⟩,Z1756,Z2810,Z3760⟩,⟨Z777,(R u57 Z2074 57),(R u57 Z3124 57),Z3907⟩,⟨(R u71 Z1175 71),Z2335,Z3359,(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4021 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1279 121),Z2365,Z3436⟩,⟨⟨Z387,(R Z4092 u114 114),Z387,Z387⟩,Z1560,(R Z2565 u52 52),Z3632⟩,⟨Z652,(R u101 Z1896 101),Z2883,Z3806⟩,⟨Z884,Z2143,(R (R Z3206 u122 122) u128 128),(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4038 u91 91) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1366 u28 28),Z2388,Z3503⟩,⟨⟨Z453,(R (R Z4110 u100 100) u120 120),Z453,Z453⟩,Z1610,(R u101 Z2729 101),Z3672⟩,⟨Z705,(R u101 Z1933 101),(R u57 Z2927 57),Z3841⟩,⟨Z1054,(R (R Z2221 u108 108) u123 123),(R Z3263 u123 123),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,Z1498,Z2430,Z3564⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R u101 (R u65 Z1703 65) 101),Z2768,Z3724⟩,⟨Z759,Z2025,(R u57 Z3012 57),Z3884⟩,⟨Z1129,(R u37 Z2294 37),Z3324,Z3967⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4072 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1518,(R (R Z2487 u108 108) u128 128),Z3599⟩,⟨⟨(R Z570 u28 28),(R Z4148 u115 115),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1787,Z2817,Z3764⟩,⟨Z799,(R u121 Z2096 121),(R u121 Z3138 121),Z3912⟩,⟨Z1196,Z2341,Z3382,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4025 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1305,Z2369,Z3443⟩,⟨⟨(R u1 Z398 1),(R Z4096 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1568,Z2610,Z3651⟩,⟨Z679,Z1905,(R u57 Z2915 57),Z3825⟩,⟨Z932,(R Z2168 u122 122),Z3211,Z3936⟩⟩,⟨⟨⟨Z88,(R Z4042 u91 91),Z88,Z88⟩,Z1461,Z2395,Z3521⟩,⟨⟨Z457,Z4115,Z457,Z457⟩,(R Z1627 u28 28),(R u101 Z2742 101),Z3691⟩,⟨(R u7 Z716 7),(R u101 Z1938 101),(R u121 Z2941 121),Z3868⟩,⟨Z1076,Z2227,Z3272,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4059 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1502,Z2437,Z3570⟩,⟨⟨Z512,(R Z4134 u114 114),Z512,Z512⟩,Z1724,Z2776,Z3749⟩,⟨Z768,Z2030,(R u57 Z3106 57),(R Z3896 u76 76)⟩,⟨(R u7 Z1139 7),(R u101 Z2310 101),Z3331,Z3971⟩⟩,⟨⟨⟨Z334,(R Z4077 u96 96),Z334,Z334⟩,Z1534,(R u57 Z2499 57),Z3604⟩,⟨⟨Z602,(R (R Z4153 u114 114) u115 115),Z602,Z602⟩,Z1822,Z2847,Z3780⟩,⟨(R u1 Z814 1),(R u121 Z2109 121),(R u121 Z3149 121),(R Z3916 u100 100)⟩,⟨(R Z1203 u20 20),Z2345,Z3388,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4013 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1244 57),Z2351,Z3413⟩,⟨⟨(R u7 Z341 7),Z4085,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,Z2548,Z3614⟩,⟨⟨(R Z625 u5 5),(R Z4160 u115 115),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1843 u52 52),Z2867,Z3787⟩,⟨(R (R Z859 u82 82) u83 83),Z2126,Z3179,Z3923⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4030 u90 90) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1313,Z2374,Z3458⟩,⟨⟨Z440,(R Z4103 u100 100),Z440,Z440⟩,Z1579,Z2700,Z3658⟩,⟨Z690,(R u37 Z1911 37),(R u57 Z2920 57),Z3830⟩,⟨Z1028,Z2191,Z3234,(R (R Z3942 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4048 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1473,Z2409,Z3534⟩,⟨⟨Z484,(R Z4120 u114 114),Z484,Z484⟩,Z1659,Z2755,Z3713⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z2952 57),Z3877⟩,⟨Z1112,Z2236,Z3280,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4065 u96 96),Z293,Z293⟩,Z1507,Z2458,Z3578⟩,⟨⟨Z550,Z4140,Z550,Z550⟩,Z1731,Z2806,Z3757⟩,⟨Z774,Z2064,(R u57 Z3117 57),(R Z3904 u90 90)⟩,⟨Z1151,Z2330,Z3351,(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4018 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1251 57),Z2359,Z3432⟩,⟨⟨(R u71 Z362 71),Z4089,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1557,(R Z2562 u52 52),Z3618⟩,⟨⟨Z644,Z4167,Z644,Z644⟩,(R u37 (R Z1888 u5 5) 37),Z2879,Z3801⟩,⟨Z881,Z2140,Z3183,(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4035 u91 91) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1363 u28 28),Z2382,Z3495⟩,⟨⟨Z446,(R Z4107 u100 100),Z446,Z446⟩,(R (R Z1604 u91 91) u96 96),(R u37 Z2714 37),Z3666⟩,⟨Z702,(R u37 Z1915 37),(R u57 Z2924 57),Z3835⟩,⟨(R Z1049 u5 5),(R (R Z2217 u108 108) u123 123),(R (R Z3259 u123 123) u128 128),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z159,Z4052,Z159,Z159⟩,Z1495,Z2420,Z3547⟩,⟨⟨Z496,(R Z4125 u120 120),Z496,Z496⟩,(R u37 (R u1 Z1678 1) 37),Z2765,Z3719⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2956 57),Z3881⟩,⟨(R Z1126 u88 88),(R u37 Z2278 37),Z3319,Z3964⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4069 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1514,(R (R Z2484 u108 108) u128 128),Z3593⟩,⟨⟨Z561,Z4145,Z561,Z561⟩,(R (R Z1761 u100 100) u114 114),Z2811,Z3761⟩,⟨Z778,(R u57 Z2076 57),(R u121 Z3132 121),Z3908⟩,⟨Z1184,Z2336,Z3372,(R Z4000 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4022 u90 90) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1280 121),Z2366,Z3437⟩,⟨⟨(R u1 Z389 1),(R Z4093 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1562,Z2566,Z3641⟩,⟨Z673,(R u101 Z1898 101),(R Z2884 u52 52),Z3816⟩,⟨(R Z885 u20 20),(R (R Z2164 u108 108) u122 122),(R (R Z3207 u122 122) u128 128),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4039 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1447,Z2389,Z3505⟩,⟨⟨Z454,(R Z4112 u100 100),Z454,Z454⟩,Z1614,(R u101 Z2732 101),Z3675⟩,⟨(R u7 Z707 7),(R u101 Z1934 101),(R u57 Z2928 57),Z3854⟩,⟨Z1058,(R Z2222 u123 123),Z3266,(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,Z1499,Z2432,Z3566⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u101 (R u65 Z1704 65) 101),Z2770,Z3733⟩,⟨Z761,Z2027,(R u57 Z3013 57),Z3885⟩,⟨(R u7 Z1132 7),Z2299,Z3325,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4073 u96 96) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1519,(R u57 Z2490 57),Z3601⟩,⟨⟨(R Z571 u28 28),(R Z4149 u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1788,Z2821,Z3775⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2100 121),(R u121 Z3142 121),Z3913⟩,⟨Z1197,Z2342,Z3384,(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4026 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1309 u28 28),Z2370,Z3445⟩,⟨⟨Z410,Z4099,Z410,Z410⟩,Z1569,Z2613,Z3652⟩,⟨Z682,(R u37 Z1906 37),(R u57 Z2916 57),Z3826⟩,⟨Z935,(R (R Z2169 u108 108) u122 122),Z3225,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4043 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1468,Z2401,Z3522⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,(R Z1628 u28 28),(R u101 Z2745 101),Z3707⟩,⟨(R u7 Z719 7),(R u101 Z1939 101),(R u121 Z2942 121),Z3873⟩,⟨Z1087,Z2228,Z3273,(R (R Z3954 u76 76) u114 114)⟩⟩,⟨⟨⟨Z285,(R Z4060 u115 115),Z285,Z285⟩,Z1503,Z2439,Z3572⟩,⟨⟨Z519,(R Z4135 u115 115),Z519,Z519⟩,Z1726,Z2788,Z3752⟩,⟨Z769,Z2031,(R u57 Z3110 57),Z3897⟩,⟨(R u7 Z1143 7),(R u101 Z2311 101),Z3333,Z3972⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4078 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1535,(R u57 Z2503 57),Z3608⟩,⟨⟨Z605,(R (R Z4154 u114 114) u120 120),Z605,Z605⟩,Z1825,(R (R Z2855 u115 115) u120 120),Z3782⟩,⟨(R u1 Z817 1),Z2117,(R u121 Z3150 121),Z3919⟩,⟨(R Z1205 u20 20),Z2346,Z3390,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1245 57),Z2353,Z3424⟩,⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1554,Z2551,Z3615⟩,⟨⟨Z628,(R Z4161 u115 115),Z628,Z628⟩,(R Z1844 u52 52),Z2869,Z3789⟩,⟨Z869,Z2136,Z3180,Z3924⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4032 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1314 u28 28),Z2375,Z3469⟩,⟨⟨Z441,(R Z4104 u100 100),Z441,Z441⟩,Z1594,(R u37 Z2703 37),Z3661⟩,⟨Z699,(R u37 Z1912 37),(R u57 Z2921 57),Z3831⟩,⟨Z1030,Z2193,Z3235,(R (R Z3943 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4049 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1487,Z2411,Z3540⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4121 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2758,Z3715⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z2953 57),Z3878⟩,⟨(R (R Z1123 u82 82) u88 88),Z2238,Z3284,Z3961⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4066 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1511,Z2460,Z3579⟩,⟨⟨Z551,(R Z4141 u114 114),Z551,Z551⟩,Z1732,Z2807,Z3758⟩,⟨Z775,(R u57 Z2067 57),(R u57 Z3118 57),(R Z3905 u91 91)⟩,⟨(R u71 Z1169 71),Z2332,Z3352,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4019 u90 90) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1253 57),Z2361,Z3433⟩,⟨⟨(R u71 Z369 71),Z4090,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1558,(R Z2563 u52 52),Z3619⟩,⟨(R Z647 u69 69),(R u101 Z1891 101),(R Z2880 u52 52),Z3803⟩,⟨Z882,Z2141,Z3184,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4036 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1364 u28 28),Z2383,Z3500⟩,⟨⟨Z450,(R (R Z4108 u100 100) u114 114),Z450,Z450⟩,Z1608,(R u37 Z2719 37),Z3668⟩,⟨Z703,Z1931,(R u57 Z2925 57),Z3837⟩,⟨Z1050,(R (R Z2219 u108 108) u123 123),(R (R Z3260 u123 123) u128 128),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4053 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1496,Z2421,Z3550⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u101 (R u65 Z1692 65) 101),Z2766,Z3721⟩,⟨(R u71 Z749 71),Z2011,(R u57 Z3010 57),Z3882⟩,⟨(R Z1127 u82 82),(R u37 Z2285 37),Z3321,(R Z3965 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4070 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1515,(R Z2485 u128 128),Z3595⟩,⟨⟨(R Z567 u28 28),Z4146,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1765,Z2813,Z3762⟩,⟨Z780,(R u57 Z2080 57),(R u121 Z3136 121),(R Z3909 u96 96)⟩,⟨Z1186,Z2339,Z3373,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1282 u90 90) u91 91),Z2367,Z3439⟩,⟨⟨(R u1 Z392 1),(R Z4094 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1563,(R Z2567 u52 52),Z3644⟩,⟨Z675,(R u101 Z1899 101),(R Z2885 u52 52),Z3823⟩,⟨(R Z887 u20 20),(R (R Z2166 u108 108) u122 122),(R Z3209 u122 122),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4040 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1449,Z2392,Z3506⟩,⟨⟨Z455,(R Z4113 u100 100),Z455,Z455⟩,Z1615,(R u101 Z2736 101),Z3689⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),(R u57 Z2929 57),Z3861⟩,⟨Z1067,Z2224,Z3267,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4057,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1500,Z2434,Z3568⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,Z1712,Z2771,Z3745⟩,⟨Z764,Z2028,(R u57 Z3014 57),Z3886⟩,⟨(R u7 Z1135 7),(R u101 Z2304 101),Z3327,Z3969⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4074 u96 96) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1524,(R u57 Z2493 57),Z3602⟩,⟨⟨(R Z572 u28 28),Z4151,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1791,Z2829,Z3776⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 Z2102 121),(R u121 Z3143 121),Z3914⟩,⟨Z1198,Z2343,Z3385,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4027 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1310 u28 28),Z2371,Z3446⟩,⟨⟨(R u65 Z415 65),Z4100,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1571,(R Z2615 u52 52),Z3653⟩,⟨Z685,(R u37 Z1907 37),(R u57 Z2917 57),Z3827⟩,⟨(R Z938 u20 20),Z2170,Z3231,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4044 u91 91) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1469,Z2404,Z3524⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,(R Z1629 u28 28),Z2748,Z3708⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121),Z3874⟩,⟨Z1098,Z2230,Z3274,(R (R Z3955 u76 76) u115 115)⟩⟩,⟨⟨⟨Z287,(R Z4061 u120 120),Z287,Z287⟩,Z1504,Z2446,Z3574⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4136 u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1727,Z2799,Z3753⟩,⟨Z770,Z2034,(R u57 Z3111 57),Z3898⟩,⟨(R u7 Z1146 7),(R u101 Z2317 101),Z3335,Z3973⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4079 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1536,(R u57 Z2506 57),Z3609⟩,⟨⟨Z609,(R Z4156 u114 114),Z609,Z609⟩,Z1831,(R (R Z2857 u115 115) u120 120),Z3783⟩,⟨(R u1 Z821 1),Z2119,Z3158,Z3920⟩,⟨Z1235,Z2347,Z3401,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2215267 ok2215267)
