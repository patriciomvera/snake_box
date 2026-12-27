import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2486800 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11879702695) (lf 14832853147) (lf 3326251)) (node (lf 10134659219) (lf 3825655833) (lf 108203214755541699262988326) (lf 3506535)) (node (lf 1269787) (lf 1613893) (lf 1957999) (lf 1269787)) (node (lf 125355601207458) (lf 132505178579145) (lf 2023655) (lf 125355601207458))) (node (node (lf 13221666949) (lf 106114751783081) (lf 14967070935) (lf 3440955)) (node (lf 172037) (lf 11584834533905444192282) (lf 62129454243881) (lf 3244417)) (node (lf 6375596055) (lf 1026937276964864197) (lf 111225898279994892218925104) (lf 6375596055)) (node (lf 100617059377319) (lf 14295916691) (lf 16510730430) (lf 100617059377319))) (node (node (lf 110512261111941) (lf 3959840787) (lf 122060556402848) (lf 3244363)) (node (lf 47832446984211) (lf 11732417495893935505438) (lf 1080992019110461640) (lf 109963377180726)) (node (lf 10805829785) (lf 114912455614661) (lf 974931) (lf 10805829785)) (node (lf 128104447402149) (lf 9003002017000365523092) (lf 3490053) (lf 128104447402149))) (node (node (lf 11678236816) (lf 93696104730989123407855654) (lf 64328745918501) (lf 3359067)) (node (lf 84626873552489231146975240) (lf 7084410014100092207262) (lf 1941613) (lf 1884262)) (node (lf 55528088969251) (lf 7315497029) (lf 1859795) (lf 55528088969251)) (node (lf 10994736881380318601250) (lf 48934106603545) (lf 3490067) (lf 10994736881380318601250)))) (node (node (node (lf 10872832132) (lf 12819226795) (lf 1810525) (lf 3375413)) (node (lf 12013756563) (lf 4362543145) (lf 128108608413863) (lf 3441009)) (node (lf 6107389979) (lf 55531042086981) (lf 132507192090855) (lf 6107389979)) (node (lf 56627600613411) (lf 14027399313) (lf 16577781943) (lf 56627600613411))) (node (node (lf 22541666164741) (lf 132504104607913) (lf 1826975) (lf 3408193)) (node (lf 117108257235077) (lf 105016045559963) (lf 57731139051561) (lf 116558433779736)) (node (lf 14966595743) (lf 1630279) (lf 1085498367919587536) (lf 14966595743)) (node (lf 127005875364007) (lf 981902380739747986) (lf 25770860656) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 12550824099) (lf 6913040483) (lf 3293521)) (node (lf 118207768879251) (lf 12953575611) (lf 1080992018976014504) (lf 125357211287616)) (node (lf 12953329817) (lf 7969930299079227113608) (lf 1007667) (lf 12953329817)) (node (lf 128105521160359) (lf 103366625961301253300994070) (lf 3178761) (lf 128105521160359))) (node (node (lf 5435957257) (lf 105015642841255) (lf 107598382910851810972958756) (lf 3342687)) (node (lf 84122774184073) (lf 11806492703664302850080) (lf 62129722662989) (lf 84122774184073)) (node (lf 335909) (lf 14832771277) (lf 2007157) (lf 335909)) (node (lf 128655344124075) (lf 14564384969) (lf 3408153) (lf 128655344124075)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 1810651) (lf 3506485)) (node (lf 1677893651) (lf 106115288719513) (lf 9076870068535266394278) (lf 3228023)) (node (lf 119859250970779) (lf 117111747322053) (lf 16040943847) (lf 119859250970779)) (node (lf 56628540137507) (lf 1728595) (lf 15906611389) (lf 56628540137507))) (node (node (lf 40134926082057) (lf 1080961229026295952) (lf 14967087313) (lf 3227973)) (node (lf 116558434312324) (lf 12953559227) (lf 128108608659625) (lf 105564391079976)) (node (lf 12819095703) (lf 14362935495) (lf 1085497268139327664) (lf 12819095703)) (node (lf 1384489) (lf 102762974708232082422267924) (lf 3227907) (lf 1384489))) (node (node (lf 630797) (lf 1387172460663029780) (lf 6913024035) (lf 3473749)) (node (lf 118209782145171) (lf 12953575599) (lf 109412288176133265261609002) (lf 125358553464916)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 111830139851395718072385586) (lf 2886000675)) (node (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 3162383) (lf 8560118005452542083208))) (node (node (lf 11879456905) (lf 9076653869361651925158) (lf 130307766132933) (lf 3424613)) (node (lf 119307817394313) (lf 106115691389089) (lf 132507057873125) (lf 119307817394313)) (node (lf 6778331173) (lf 13758931085) (lf 2007269) (lf 6778331173)) (node (lf 1351139265060569100) (lf 119311307448473) (lf 3391773) (lf 1351139265060569100)))) (node (node (node (lf 13221568645) (lf 3288670225) (lf 1810637) (lf 3473719)) (node (lf 1677893637) (lf 105565532897432) (lf 62129454243941) (lf 3219847)) (node (lf 1279072873855795220) (lf 125907571875973) (lf 1974385) (lf 1279072873855795220)) (node (lf 10847144912193109418018) (lf 6107619411) (lf 15839494332) (lf 10847144912193109418018))) (node (node (lf 84122371432581) (lf 483379) (lf 14832836817) (lf 3408201)) (node (lf 47830433718291) (lf 35738356211759) (lf 132506789388489) (lf 131952670539816)) (node (lf 2214846489) (lf 40136939708425) (lf 958547) (lf 2214846489)) (node (lf 89464347826474012186542088) (lf 9003002018649834406084) (lf 3350935) (lf 89464347826474012186542088))) (node (node (lf 148437157003280) (lf 1499191) (lf 15772475619) (lf 3408215)) (node (lf 963870386419851410) (lf 12819325103) (lf 16040943843) (lf 126459138850916)) (node (lf 11476983971) (lf 1925339) (lf 2007219) (lf 11476983971)) (node (lf 3959808043) (lf 9076798002144061472918) (lf 3293455) (lf 3959808043))) (node (node (lf 7674638256168252833928) (lf 9076653868811560468630) (lf 9003074083391570215076) (lf 3359079)) (node (lf 7969822190145161576596) (lf 869299194305118368) (lf 132507057823949) (lf 7969822190145161576596)) (node (lf 6778298373) (lf 1712209) (lf 7986798679) (lf 6778298373)) (node (lf 4228243495) (lf 6376104027) (lf 3309863) (lf 4228243495))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 14967070875) (lf 3440941)) (node (lf 10403094675) (lf 35737953558569) (lf 108203214782563847118569510) (lf 3441003)) (node (lf 3959676955) (lf 42336097181701) (lf 62129856929895) (lf 3959676955)) (node (lf 125355399856260) (lf 16174948557) (lf 2023639) (lf 125355399856260))) (node (node (lf 13221798021) (lf 132503030849705) (lf 1827035) (lf 3277119)) (node (lf 696341) (lf 11585104751532957909034) (lf 57731273269289) (lf 3277185)) (node (lf 10805829787) (lf 954875284611965060) (lf 132507192107241) (lf 10805829787)) (node (lf 127005338443943) (lf 14698602707) (lf 16510599358) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 12550856883) (lf 122060556337312) (lf 3260747)) (node (lf 47832447049751) (lf 106115691405495) (lf 1080992019110461608) (lf 116560447045686)) (node (lf 12953329823) (lf 119311039013063) (lf 974899) (lf 12953329823)) (node (lf 101716705222823) (lf 9003002018649834291348) (lf 3514795) (lf 101716705222823))) (node (node (lf 1187857) (lf 93696104730989123407855638) (lf 59930162274341) (lf 3211615)) (node (lf 84628054252200188107210772) (lf 1581121) (lf 62129722712165) (lf 1966192)) (node (lf 303139) (lf 5167947789) (lf 1859763) (lf 303139)) (node (lf 102816082649251) (lf 48934106505241) (lf 3522835) (lf 102816082649251)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 6241869909) (lf 3391797)) (node (lf 14161240211) (lf 4362543129) (lf 131407143526599) (lf 3457393)) (node (lf 120409073868947) (lf 55531042021381) (lf 16175194347) (lf 120409073868947)) (node (lf 30239724216359) (lf 132505178546321) (lf 16577650871) (lf 30239724216359))) (node (node (lf 40133852209157) (lf 132503030800529) (lf 14967070935) (lf 3440961)) (node (lf 83572884127876) (lf 855787295844221098) (lf 62129453998121) (lf 125354526933016)) (node (lf 10671579287) (lf 56630687899719) (lf 1085498367919587504) (lf 10671579287)) (node (lf 819750800968704162) (lf 1744981) (lf 211114890494016) (lf 819750800968704162))) (node (node (lf 900803498022609028) (lf 12550824083) (lf 7181475939) (lf 3342673)) (node (lf 100615985504407) (lf 106115691372719) (lf 1925227) (lf 1572928)) (node (lf 12953329809) (lf 8560226109437932765320) (lf 811091) (lf 12953329809)) (node (lf 128104984289445) (lf 103367511432038939215151126) (lf 3227913) (lf 128104984289445))) (node (node (lf 11879456909) (lf 105015642841239) (lf 107598678058756990325784612) (lf 3514795)) (node (lf 119307280507029) (lf 106115691421881) (lf 7584194661) (lf 119307280507029)) (node (lf 2751766533) (lf 15906513101) (lf 7852564565) (lf 2751766533)) (node (lf 3288686605) (lf 14564384921) (lf 3424537) (lf 3288686605)))) (node (node (node (lf 78582687194285503361908741) (lf 1450033) (lf 14832853205) (lf 3522869)) (node (lf 1677893651) (lf 101717107875993) (lf 9076843046387410583718) (lf 3252619)) (node (lf 2214764557) (lf 112713432342661) (lf 16040943791) (lf 2214764557)) (node (lf 56628540203047) (lf 5839167571) (lf 16376496348) (lf 56628540203047))) (node (node (lf 9740061028098951421956) (lf 1080969475564880016) (lf 14967087265) (lf 3342661)) (node (lf 1237015) (lf 12886450362) (lf 132506789404873) (lf 116559507521576)) (node (lf 14966579351) (lf 15436677319) (lf 974965) (lf 14966579351)) (node (lf 22542605918217) (lf 102762974726246480931749908) (lf 3252619) (lf 22542605918217))) (node (node (lf 112709673787525) (lf 11363716797751540088852) (lf 15504023779) (lf 3490133)) (node (lf 118209782210711) (lf 12953575583) (lf 16040960235) (lf 126458065109076)) (node (lf 11208532131) (lf 181426532859980) (lf 2023669) (lf 11208532131)) (node (lf 8560118009301034123400) (lf 8191327264458147414166) (lf 3211535) (lf 8560118009301034123400))) (node (node (lf 11879587985) (lf 9076653869361651925142) (lf 9003074085041039229124) (lf 3457381)) (node (lf 119309428072601) (lf 106115557171361) (lf 16175177963) (lf 119309428072601)) (node (lf 55528088969221) (lf 15906611405) (lf 2007253) (lf 55528088969221)) (node (lf 1433647) (lf 14564270233) (lf 3490077) (lf 1433647)))) (node (node (node (lf 10000375941) (lf 7583703081) (lf 14832804045) (lf 3522871)) (node (lf 204821) (lf 101717040758936) (lf 57731273498697) (lf 3416479)) (node (lf 4228128799) (lf 117111747289221) (lf 62129856946257) (lf 4228128799)) (node (lf 96218610196643) (lf 5839151123) (lf 16577847487) (lf 96218610196643))) (node (node (lf 92918464454789) (lf 417827) (lf 14832836769) (lf 3457353)) (node (lf 30238650343447) (lf 35738356211743) (lf 132506789388457) (lf 1376296)) (node (lf 2214797329) (lf 57729259986953) (lf 958515) (lf 2214797329)) (node (lf 89464347826477860678565896) (lf 8117540287063797563540) (lf 3375365) (lf 89464347826477860678565896))) (node (node (lf 1302673) (lf 31339772698647) (lf 15504007331) (lf 3473751)) (node (lf 1253401) (lf 12819325087) (lf 16040943787) (lf 131956697071716)) (node (lf 12013854883) (lf 15705260236) (lf 2023651) (lf 12013854883)) (node (lf 3959775267) (lf 9076798001593970114710) (lf 3326223) (lf 3959775267))) (node (node (lf 1543675923) (lf 1515577) (lf 1892455) (lf 3408231)) (node (lf 7969822186296669536392) (lf 869299194305052832) (lf 16175177933) (lf 7969822186296669536392)) (node (lf 125905424130211) (lf 1513254010118275088) (lf 7986798647) (lf 125905424130211)) (node (lf 7449468967) (lf 6241869851) (lf 3375401) (lf 7449468967))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 14698569883) (lf 3457325)) (node (lf 12013707411) (lf 35737953558553) (lf 131407277777095) (lf 3285391)) (node (lf 3959644179) (lf 55531042054213) (lf 62129856897071) (lf 3959644179)) (node (lf 125355601207428) (lf 14027432081) (lf 2023607) (lf 125355601207428))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 1827031) (lf 3350935)) (node (lf 5704425477) (lf 11585104751532957909018) (lf 62129454227529) (lf 92369177608216)) (node (lf 10805829783) (lf 1026932878649892996) (lf 132507192107217) (lf 10805829783)) (node (lf 127005875314855) (lf 14430134419) (lf 15973728446) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 12282388643) (lf 122060287901856) (lf 3342667)) (node (lf 10256777044239291965458) (lf 106115691405487) (lf 1049465172316979368) (lf 1490998)) (node (lf 106113677861009) (lf 114912455598217) (lf 1007715) (lf 106113677861009)) (node (lf 128104984289447) (lf 1761367) (lf 3547567) (lf 128104984289447))) (node (node (lf 2214731785) (lf 93696104703966975552176150) (lf 107598678076773038304280644) (lf 3277151)) (node (lf 84628054252196339615170568) (lf 11806208975238511067168) (lf 7584194667) (lf 84628054252196339615170568)) (node (lf 6778298403) (lf 7315628109) (lf 1728691) (lf 6778298403)) (node (lf 102266259726498) (lf 48933972287513) (lf 3277079) (lf 102266259726498)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 6241820749) (lf 3424565)) (node (lf 7748434236364146507923) (lf 3825541145) (lf 131407143297191) (lf 3482023)) (node (lf 102265185853586) (lf 11953868503918762827780) (lf 16175194343) (lf 102265185853586)) (node (lf 56628003282983) (lf 16174948497) (lf 8255266875) (lf 56628003282983))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 14967038111) (lf 3547567)) (node (lf 116558434312338) (lf 855787295844221082) (lf 132506789404901) (lf 1245208)) (node (lf 12819095707) (lf 179226167279687) (lf 1085498367919390896) (lf 12819095707)) (node (lf 1035923583082487970) (lf 102762974726248130400632900) (lf 3162371) (lf 1035923583082487970))) (node (node (lf 139277) (lf 1387139474911428628) (lf 6778806307) (lf 3375445)) (node (lf 118208171548823) (lf 106115691372703) (lf 7449976939) (lf 1638472)) (node (lf 864779649745617040) (lf 8560262138234951729288) (lf 811059) (lf 864779649745617040)) (node (lf 6789194545579406164104) (lf 103367511405016791359471638) (lf 3293449) (lf 6789194545579406164104))) (node (node (lf 14026940557) (lf 100617327796375) (lf 107598678076771388835266596) (lf 3375461)) (node (lf 88520954929289) (lf 106115691421873) (lf 7584194637) (lf 88520954929289)) (node (lf 6778331173) (lf 14832738501) (lf 958565) (lf 6778331173)) (node (lf 1351106279309082636) (lf 14564368585) (lf 3490073) (lf 1351106279309082636)))) (node (node (node (lf 10000343173) (lf 62126769446959) (lf 14832804045) (lf 3359031)) (node (lf 46730922074131) (lf 106115288604825) (lf 9076870067985174806694) (lf 3449251)) (node (lf 6241394701) (lf 125908377215173) (lf 16040911023) (lf 6241394701)) (node (lf 10846928735012546469922) (lf 6107603027) (lf 16376496316) (lf 10846928735012546469922))) (node (node (lf 9740205143287027277828) (lf 1466419) (lf 14967054545) (lf 3342663)) (node (lf 17044108140563) (lf 1564735) (lf 132506789404841) (lf 125355600674856)) (node (lf 14966841503) (lf 15436792007) (lf 1007733) (lf 14966841503)) (node (lf 26940786663433) (lf 117112149942421) (lf 3285391) (lf 26940786663433))) (node (node (lf 13691388045) (lf 1387172460260261908) (lf 15772459235) (lf 3539285)) (node (lf 819742003801809042) (lf 105015911309471) (lf 15906726115) (lf 1736788)) (node (lf 12013838499) (lf 1794253) (lf 2007267) (lf 12013838499)) (node (lf 8560118009301034107016) (lf 9076798002144061571222) (lf 3244303) (lf 8560118009301034107016))) (node (node (lf 14027071633) (lf 9076626847213796245654) (lf 9003074085041039229092) (lf 3506533)) (node (lf 6789122479188201341064) (lf 106115557105825) (lf 15906726117) (lf 6789122479188201341064)) (node (lf 303109) (lf 14832738445) (lf 16443547861) (lf 303109)) (node (lf 3288719403) (lf 977398781112287384) (lf 3162407) (lf 3288719403)))) (node (node (node (lf 11074117765) (lf 7583834161) (lf 1826911) (lf 3359035)) (node (lf 5704458261) (lf 105565532782744) (lf 57731273498665) (lf 3383707)) (node (lf 2080595991) (lf 125907840311429) (lf 111225898279995991999184944) (lf 2080595991)) (node (lf 100616656707747) (lf 14430150867) (lf 16040845503) (lf 100616656707747))) (node (node (lf 92919001325701) (lf 417811) (lf 14564335777) (lf 3490121)) (node (lf 47830836387863) (lf 34638576148527) (lf 128108474212521) (lf 102266795671606)) (node (lf 4362346521) (lf 99135754527527676485877828) (lf 1007735) (lf 4362346521)) (node (lf 97318121824421) (lf 9003002018649834406036) (lf 3449251) (lf 97318121824421))) (node (node (lf 1433745) (lf 34638307581975) (lf 15772442787) (lf 3490135)) (node (lf 48929945346057) (lf 12819292335) (lf 15772442795) (lf 1867876)) (node (lf 8338730055520019054755) (lf 1679437) (lf 2023635) (lf 8338730055520019054755)) (node (lf 7181131819) (lf 1777753) (lf 3358995) (lf 7181131819))) (node (node (lf 1812127763) (lf 4362543159) (lf 108203214782563847118798918) (lf 3424615)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 15906676941) (lf 7969822190145161576584)) (node (lf 125905424130181) (lf 1513271052884082704) (lf 7986667575) (lf 125905424130181)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 3408169) (lf 7449600047))))) (node (node (node (node (lf 1335443) (lf 11745452199) (lf 999920078253867162) (lf 3522861)) (node (lf 10403111059) (lf 31339772715033) (lf 131407277777063) (lf 3342703)) (node (lf 6107127827) (lf 46734143692805) (lf 1648379043718709294) (lf 6107127827)) (node (lf 1368103) (lf 16174948553) (lf 16577781975) (lf 1368103))) (node (node (lf 1122313) (lf 106114751733905) (lf 14967038111) (lf 3375425)) (node (lf 117108257235091) (lf 105016045559979) (lf 62129454227497) (lf 100065759117336)) (node (lf 12819112095) (lf 1026937276964839556) (lf 132507192074417) (lf 12819112095)) (node (lf 127005875298467) (lf 14698569875) (lf 135255903944894) (lf 127005875298467))) (node (node (lf 110512261177481) (lf 12282388627) (lf 120960776274080) (lf 3178833)) (node (lf 100615582834835) (lf 106115691405471) (lf 1080992019110232232) (lf 1523770)) (node (lf 10805780625) (lf 8560262142083443769540) (lf 1007699) (lf 10805780625)) (node (lf 101716168335497) (lf 103367511432038939215151174) (lf 3383707) (lf 101716168335497))) (node (node (lf 3288473609) (lf 93696104730989123407757334) (lf 107598678076773038304280612) (lf 3318163)) (node (lf 84628054252200188107194376) (lf 11806492703664705568800) (lf 7315742821) (lf 84628054252200188107194376)) (node (lf 6778298403) (lf 14027432133) (lf 1108019663920054450) (lf 6778298403)) (node (lf 128654538793122) (lf 14564384981) (lf 3375385) (lf 128654538793122)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 14832853205) (lf 3473717)) (node (lf 1220629) (lf 106115288719529) (lf 9076870068535266394310) (lf 3359091)) (node (lf 119857371898002) (lf 11953940561512800755716) (lf 16175194287) (lf 119857371898002)) (node (lf 56628540153895) (lf 1080978823225868432) (lf 8255135803) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 864788446912512144) (lf 14967087321) (lf 3178821)) (node (lf 116558232961156) (lf 855786745484361882) (lf 128108608659657) (lf 100066832859176)) (node (lf 14966579355) (lf 127008023060679) (lf 1085498367650955440) (lf 14966579355)) (node (lf 1035927981531652258) (lf 102762974726248130400632852) (lf 3195139) (lf 1035927981531652258))) (node (node (lf 106501) (lf 1387172460663029796) (lf 7181492323) (lf 3391829)) (node (lf 118209782161559) (lf 12953575607) (lf 7315742763) (lf 117661971955796)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 679987) (lf 2617548835)) (node (lf 8560118009301034123428) (lf 103367511432038939215052822) (lf 3326217) (lf 8560118009301034123428))) (node (node (lf 10805715081) (lf 7010591510958326464662) (lf 107598678076773038304034852) (lf 3391845)) (node (lf 88520954912905) (lf 106115691421857) (lf 7315693645) (lf 88520954912905)) (node (lf 2751766533) (lf 15906480325) (lf 958549) (lf 2751766533)) (node (lf 1351139265060618276) (lf 14564368537) (lf 3522841) (lf 1351139265060618276)))) (node (node (node (lf 11074084997) (lf 4362477609) (lf 1810645) (lf 3408183)) (node (lf 172051) (lf 105565532897448) (lf 1908841) (lf 3187075)) (node (lf 1279039888104259596) (lf 117111478853765) (lf 1080995317913796782) (lf 1279039888104259596)) (node (lf 10847144907794660253730) (lf 5704933395) (lf 16376365244) (lf 10847144907794660253730))) (node (node (lf 9740205152083120300036) (lf 450611) (lf 14967054497) (lf 3375433)) (node (lf 30238247673875) (lf 35738356244535) (lf 128108608430249) (lf 126455112319016)) (node (lf 1318945) (lf 1646665) (lf 958563) (lf 1318945)) (node (lf 89464347826477860678582308) (lf 121510330671253) (lf 3326211) (lf 89464347826477860678582308))) (node (node (lf 13691363460) (lf 1387172460662915092) (lf 15369789603) (lf 3359063)) (node (lf 963857191877664914) (lf 12819325111) (lf 15906726059) (lf 1753174)) (node (lf 15235063971) (lf 1925325) (lf 2007251) (lf 15235063971)) (node (lf 1400875) (lf 9076770979996205891734) (lf 3260687) (lf 1400875))) (node (node (lf 14027202705) (lf 9076653869361651826838) (lf 9003056068993060733092) (lf 3539301)) (node (lf 7969714099905612644488) (lf 869299194305118384) (lf 16175177957) (lf 7969714099905612644488)) (node (lf 827429) (lf 15906480269) (lf 2023543) (lf 827429)) (node (lf 3154468903) (lf 1794139) (lf 3211559) (lf 3154468903)))) (node (node (node (lf 11074183301) (lf 62126769446953) (lf 192420910940190) (lf 3391803)) (node (lf 5704458261) (lf 1531963) (lf 62129454243913) (lf 3211649)) (node (lf 4228112407) (lf 125908377182341) (lf 111225344864161882050265136) (lf 4228112407)) (node (lf 127004935774371) (lf 14698586323) (lf 16510730462) (lf 127004935774371))) (node (node (lf 110511187370117) (lf 3959873587) (lf 122060556402896) (lf 3195211)) (node (lf 47832447000599) (lf 34638576148511) (lf 132506789159081) (lf 105565330604086)) (node (lf 106113677910169) (lf 99135754527523827993837576) (lf 974947) (lf 106113677910169)) (node (lf 92919941079177) (lf 9002984002601856041108) (lf 3482023) (lf 92919941079177))) (node (node (lf 1433759) (lf 93694038668630720082395158) (lf 1876069) (lf 3539287)) (node (lf 48930482233353) (lf 12819292319) (lf 1071986469458690218) (lf 131956831289446)) (node (lf 1351717) (lf 6241755205) (lf 2023603) (lf 1351717)) (node (lf 58827831894059) (lf 48934106603593) (lf 3391763) (lf 58827831894059))) (node (node (lf 82814444134824463330082835) (lf 3825655849) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 1080994218402152652) (lf 7969822190145161560200)) (node (lf 92370051022980) (lf 14027432137) (lf 1684411688424226870) (lf 92370051022980)) (node (lf 11879702699) (lf 14967087323) (lf 3457321) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a372c3150771 0x182a373c4b5034a 0x16f430646e98d36 0x183620b85928b7b) (w 0xd4c2d886930c81 0x17417046eb8002 0x10641ad46ed80b6 0x193a378c4110ddf)) (q (w 0xb5c159464f8d36 0x94237ac2cf0de7 0x1a3433946f7846e 0x119c37dc60f0df3) (w 0x42d985b08dfb 0x16bc34c85d28b63 0x40c2d9c00100b2 0x1a7430a46ff820a))) (q (q (w 0x19e2380c6270c2b 0x1c0e33686798d3a 0x194a382c3a70acd 0x5c412746538b86) (w 0x8ac02181d28e0f 0x50c0a580608e13 0x1c360bb824e8e17 0x176a387c169049d)) (q (w 0x17222dcc0590b72 0x16401b85d10d2e 0x154634785508b93 0xef22edc14700c1) (w 0x1842347c0a70742 0x1a6c2f447118ca6 0x1c4e072860b8c16 0x184a38ac39d07a1)))) (q (q (q (w 0x1c5e12886138b8a 0x4ae095808701a9 0x1c6622984b10921 0x19f230dc5c50c35) (w 0x105c1de467d8d2a 0x9d409880d68e37 0x1a6431f471d84e2 0x1c7e02c83530ba6)) (q (w 0x17ea390c12f021d 0x1a5433845fb8c2a 0x1c8e1f886d48ce3 0x934392c6e90c51) (w 0xcbc249472785ca 0x1cae2c183d48e53 0xe4c1d8472d884a 0xd341b383268e5f))) (q (q (w 0x1a6c3374367869e 0x1cc611080608cdf 0x183a302c68d0c09 0xb2c13747338b7e) (w 0x1cde09380608e6b 0x157c13b47398406 0x68439a82cb0e77 0x19cc34686508e6b)) (q (w 0xb1e16380608ce7 0x168239ec6fb08d5 0x9d239fc2cf0b0a 0x12023a0c19d048a) (w 0x161c1eb47438e06 0x15bc3684745865e 0x14342d047478ada 0xdbc1b685928e93))))) (q (q (q (q (w 0x17c634d85f08e97 0x742174c72505d1 0x15bc36a474d82f6 0x1d4638883b08e9f) (w 0x7523a9c1a100c1 0x1823aac1d302a6 0x111a3abc2d105a6 0x111a3acc38707e6)) (q (w 0x15841de475b86fe 0x1d7e16b82728ebb 0xb1a3b0c5530b2d 0x187415242c5858a) (w 0x160c2d142c78b8e 0xb6c03045c7884a 0x161413942d985b2 0x170e2e185f28ec7))) (q (q (w 0x11ca2f9c63f06a5 0x5c436e463f862a 0x1d9e37d824e8ecb 0x153c1d8476988d6) (w 0x1dae04f83e504a2 0x1db619f80690679 0xcc23b7c3930795 0x93a3b8c335096e)) (q (w 0x81403047738472 0x894030477580e6 0x2a41df4777845a 0x1dee22a84728ef3) (w 0x11d2111c22300c1 0xe7c1dc477d82f6 0x1e0606580608eff 0x1e0e21083a307a1)))) (q (q (q (w 0x1e1628584f30a51 0x67c0d182c903c9 0x13d424885a109be 0x167a3c3c4530a22) (w 0xc7c23b4789884a 0x11da3c5c57502fa 0x1e362298315095e 0x1823c7c39f0781)) (q (w 0x7423c8c12900e6 0x1a14311479382fa 0xa5417e46238bae 0x6123cac145044e) (w 0x195a0c0c181000a 0x27c12b41858d3a 0x104c3c746578ade 0x12740c781b68f1f))) (q (q (w 0xed61da83228f2f 0x1e662bd818f04c1 0x161c19784af0925 0x33c13a479b88a6) (w 0x176e0a085da8f3b 0x11dc1b780190645 0x1e2c0be81d108ea 0x114c258877c8f3f)) (q (w 0x1e8611c870e8efb 0x17b23d1c31908ed 0x16d432145ed8cd6 0x5ac0dd45b586a6) (w 0x190e0ce827082d7 0x7323d2c4bf0a61 0x27c1d840ed81da 0x1ea606782728f4f)))))) (q (q (q (q (q (w 0xec23d5c3050e5d 0x11ba3d6c46b0a96 0x11923d7c305094a 0x19bc2fe47b18892) (w 0x1ed609e82e68f67 0x9d2320c64106a5 0xdc423c47b781a2 0x1ee60d2827086e3)) (q (w 0x17fa3ddc1ff03d1 0x1bec12a45bf8b7e 0x1efe30580e68f7b 0x17ba2e9c5d300b1) (w 0x1a542f545c58b8a 0x17be19584808bd7 0x1a5605f857d04c5 0xeba2ffc7330bfd))) (q (q (w 0xc143d847338a9e 0x1f0614582568f63 0x1f0e05d80b70b65 0x8fc17287010d29) (w 0x1192380c285056e 0xf7c18283b10ce6 0x155c1e147c58726 0x83439b43bb8776)) (q (w 0x101a1e1c27504e6 0x15bc3d347378826 0x1f1e11c82508f4f 0x1f26073860b04a1) (w 0x12743cb87b308cd 0x129c0dd47b38892 0x182c07047cb82e2 0x19141a940e184a2)))) (q (q (q (w 0x94438883ae86a7 0x1cd614787348c8b 0x1f362a984fb0b25 0x1f3e2c0850d091d) (w 0x3922e5c6930b95 0x1a4c31847d1817e 0x1a5c2d680008c63 0x143425984908b5b)) (q (w 0x74a3e9c5530aaa 0x136c0f347d5808e 0x1f3e22987ce8faf 0x1f662a185410c89) (w 0x12423c9c0410f25 0xf323edc1a30a2a 0x154c2cf47dd8726 0x1f8602180788fbf))) (q (q (w 0x1823f1c3890889 0x1cc23f2c2dd05be 0x8dc3874731844e 0x5dc0b486b48fcf) (w 0xb3416580608fd3 0xdb41b483468597 0x1fb600f80ae8fd7 0x9cc13880cb0ea5)) (q (w 0x1fc61c983ae8fdf 0x1fce12985ff036d 0x1e623fac32f07a1 0x1a142eb47f7846e) (w 0xb0431180588baf 0x161c19783d88583 0xf4c2ae83d88b0f 0xf6628885a087a7))))) (q (q (q (q (w 0x137a0adc15b0acd 0x12407f46238ac2 0x1fe606783d28d0b 0x9423fdc50f0a59) (w 0x10a42d147338e66 0x34c13947fd8b0a 0x6c02b40d38b16 0x10c3f080ff06ea)) (q (w 0xdd634e85508037 0xe1c2a8c3e9087d 0x108c2d147e1884a 0x20062a684668fff) (w 0x1ce2401c45702b9 0x1a7430e473980e6 0x201615286090c3b 0x2403c03b0399))) (q (q (w 0x5bc2d845af8b5e 0x1620b7c23d0476 0x1094220423b8bae 0x175e224847e847b) (w 0x182404c2cf05f9 0x82c3eb480b8712 0x1e3e2b9878e8417 0x1cda3c6c5750f19)) (q (w 0x5243ac4737873e 0x1f5e2c087da8eb3 0x1ff23d7c56b0f5d 0x15ac3e247db85be) (w 0x1f6629987d88f8b 0x1e1a3b5c56f0ed5 0x15ac3d647878b02 0x1fbe14987ee8f5b)))) (q (q (q (w 0x4a000c5b70001 0x170400945b78b76 0x16ee2ea80588027 0x1622e0c5d100b1) (w 0x177c03f40598bb2 0x17562f0807e8ba3 0x1fa2ecc5dd00fd 0x19841fe407f8bc6)) (q (w 0x134634184d087fb 0x17622bfc6910afd 0x1a741fe45d98d3a 0x1776346863a87fb) (w 0x1a2a2efc68d0cfd 0x19ac31e45e18d1a 0x18ee335865c8bc7 0x1752009c66b0025))) (q (q (w 0x1a6c30f45d58cd6 0x174634d85d08c3f 0x1fa303c62d0c0d 0x1a5c2fa407f8c5a) (w 0x170634b85c08beb 0x17ca2d7c6990b5d 0x1a4c2bf45f38d32 0x173633385cc8aff)) (q (w 0x162316c6670c91 0x18942e740598cce 0x180631286008b9f 0xed2000c6250001) (w 0x12c43c343b58042 0x18f608580088c4b 0x98a324c23704c1 0x15941e0465d846e))))))) (q (q (q (q (q (q (w 0x157c15646618ab2 0x19ae22583748ccf 0x1b9233fc03b00f1 0x92400446838aea) (w 0xaba346c24b0d17 0x159a348c24305ae 0x185a349c57508aa 0x197412886978dd2)) (q (w 0x108c2034699846e 0x15543ae469b873e 0x144422c84de8d3b 0x1d761c685308dcb) (w 0x764130853d0545 0x8c23c3c23f0316 0xa1435247fd80b6 0x138423346a58506))) (q (q (w 0x203e2b083d0901b 0x942408c4eb0f5d 0x1ed2409c56f013e 0x27c3e386e90c52) (w 0x1ab436382b70ade 0x7c2352c6a50daa 0xa9240ac219009a 0x1f0c32e853d0dfe)) (q (w 0x7bc026804f03b6 0x1814304861d03e2 0x8fc04d824d0c1e 0xebc08a80e28cbb) (w 0x1bfe1f08393017e 0x99407281b503e1 0x15f41f080bf0dfe 0x12ac0dd41b5850e)))) (q (q (q (w 0x1a5c12948178062 0x206e2b886dc9033 0x197427084eb0b26 0x182430a861d0f0e) (w 0x86c3a781690f42 0x1e2232ec6ad050e 0x1b843c3c5830a1a 0x185434a87990dae)) (q (w 0x1b8c3a787a10c12 0x1ab4143823f0cba 0x133c1b083528cbb 0x4ec2dc821303da) (w 0x1e9c1d780e30816 0xe4c05f86ff036a 0x18142e386d707c2 0x183c30a85ed0ca6))) (q (q (w 0x1e8417e86090c22 0x1d3c14d809f02d2 0x197415a82bf057a 0x1b2c36a86ad050e) (w 0x1b1c3528259047e 0x7b6182846a836b 0x179a1b0c2050a2d 0x134c28b44cf830a)) (q (w 0x1a960b684668cbb 0x11ac31cc66f0c71 0x127423346ff867e 0x177c30747998892) (w 0xba617487c6903b 0xe5c08280b50ba9 0x19041a985b10b72 0x8e40ed81d903ba))))) (q (q (q (q (w 0x2cc13c40b5813e 0x13c05a481f830e 0x20540f881ef00a2 0x195c30786050c22) (w 0x1e9a05ac169051a 0x184c32982530a9e 0x195e23586770cea 0x14743f981fb0331)) (q (w 0x7ee129860f0bc2 0x7ec1bd862d0bf1 0x20541848449089a 0x13ac23784670a42) (w 0x1be43028169094e 0x7ee128860f0bc2 0x13d405a83f706b5 0x15c42c984e109fa))) (q (q (w 0x16fc40b81fb0dba 0x94430781690436 0x1b5404f828d0e9e 0xba20fdc2390d5a) (w 0x61c2eb42e9827a 0x15642b882790dba 0x1dbc2c984970166 0xf842bc84fb0eba)) (q (w 0x1b5c1ad877700c2 0x1b842e384230852 0x1404286850b0a1e 0xb3c2d185a1083a) (w 0x182433c81850b0a 0xba21bdc09f04a2 0xdec3658217013e 0xa3411c81fb0dc6)))) (q (q (q (w 0x1ab436386c50e9e 0x6d635d81b50daa 0xebc1d8835f061d 0x174c31785af072e) (w 0x27c3e341fb8b82 0xe541fc83ae85d3 0x42420583fd061f 0xd7c1d8437b872a)) (q (w 0x584233435f875e 0xff61c3844282c3 0x6ea28ec4fd06b5 0x13dc2c942198432) (w 0x2541d845218ae2 0x118c1a98001072e 0xd4a04ac4e909c6 0x151c2c6858f06be))) (q (q (w 0xa40b981ba88c7 0x138e212844282e7 0xf32014c02902d5 0x140c23e416b830a) (w 0x151e1d1856689d3 0x11d2316c3e90881 0x5823e3c453095e 0xb3c3b14161889a)) (q (w 0x2086212862c8ec7 0x208e320844d0b61 0x1202412c50b0b3d 0x112c35248278a96) (w 0xafc15e85ba9053 0x40c09c8118857f 0x1fc61f087f09057 0x1d12397c3e10e5d)))))) (q (q (q (q (q (w 0x6aa3a2c0d1074a 0x140423e482d841e 0x144e28985a0905f 0x20c62aa8561077d) (w 0x2f605e80b90b65 0x914419c2470011 0xe641cd86ea906b 0x20a627388288733)) (q (w 0x9c413981a90f01 0x20e614882cb106f 0x110422384291015 0x20ee01083249017) (w 0x195a30cc5df0c31 0x94a32bc56b02e2 0x15342a5883d8ea2 0x15ac14681710cae))) (q (q (w 0x1ba4327876a8caf 0x11f428d833c8ed7 0x193432886790bba 0x15e419587c50e5e) (w 0xc142b5844907ca 0x38c3b585e88a37 0xf9404e813d0516 0x88e11582228ca3)) (q (w 0x20f20f3c15903cd 0x94a007c00d001e 0x79a3b5c56d02f2 0x83c2d041e7840e) (w 0x114c249483d841a 0x20be417859e907f 0x133e1e584cf01c5 0x1822420c01f08ed)))) (q (q (q (w 0x27c32b484386ea 0x205e2ff88168caf 0x1a62422c6730759 0x18ec3084847813e) (w 0x212e32786589093 0x21361c983af078e 0x2c2427c22705fd 0x1202056c0ad0006)) (q (w 0x177c235833f0366 0x196432d866f0bba 0x177611b87068163 0x2c624d84490161) (w 0x1e62383c0230645 0xc5c3bc479982e2 0x214e20983bc90a3 0x11f242ac4590acd))) (q (q (w 0xe741dc48578a96 0x216e1c983c690b3 0x11ca42ec08101b1 0xdb419347078e0e) (w 0x11d427e832290bf 0x9e2430c45708ee 0x218e1228589034e 0x219600c802303a1)) (q (w 0x219e00a801f03a1 0x5be12b816f04a1 0x21a62538171036d 0x168a435c3050cad) (w 0x200412741298252 0x20be20e882e90db 0x18e623286390679 0x1f72437c0910b61))))) (q (q (q (q (w 0x21c62bd80bf0656 0xe9406a81310b45 0x35621283d107a6 0x177c132854d0901) (w 0x15ec32f865b0c36 0x99430c84808bbf 0x177c1e6854f0a96 0x15ec05f83e30656)) (q (w 0x177e0d980e48a9f 0x204a30cc663083d 0x2fc11b809f0e26 0x61c0e8461b87c2) (w 0x167c09a85a08cb7 0x18fa331c50d0b02 0x12b43e7463f8aea 0xbdc09487748e27))) (q (q (w 0x1f3e167858505f2 0x11ba439c5710b2d 0x15c4239487582e2 0x21e6256887788a6) (w 0x11aa43dc1670b61 0x1d2243ec24f0a9a 0x15cc30647498b02 0xa4c06580fc8c1b)) (q (w 0x145416885a090ff 0x16b4317830c9103 0x20e62c488388b5b 0x9da440c5811101) (w 0x88416580610196 0x208a13bc295044e 0x152c23248238896 0x177c13244658762)))) (q (q (q (w 0x19162b786448bbf 0x20e1d38083080d 0x151a1b8c37706e1 0x13cc1ad45478b06) (w 0x13d428e488389f6 0x9be39d826e8a3b 0x2239dc4090c89 0x1eda442c17d02f6)) (q (w 0x26c35447b7848e 0x1c40e846a98146 0x12a44354887839e 0x64193486b87ca) (w 0xa2413f86be864f 0x1ac413e86ae9113 0x200412a46b19112 0x3e400a80fc9003))) (q (q (w 0x1c6e1f3871a9113 0x77e32081df0b75 0x1843ab812905f9 0x112424c84669117) (w 0xb4428785a0911b 0x22460be81d4911f 0x9c40e980470595 0x209e41383cc9127)) (q (w 0xf061d080810781 0x159a321c2450c85 0x5c0e9489589b2 0xb741384897839e) (w 0xdb419248998342 0x92192c3bf077a 0x15ac3d8431b8636 0x1ec612380d686db)))))))) (q (q (q (q (q (q (q (w 0x13ac0bb87bd1119 0x227631d86749137 0x10de21b843500f1 0x73244fc3a90acd) (w 0x77426848a18032 0xb5c2d044d18a06 0xc8e01083229147 0x229613a813104e1)) (q (w 0x229e182856b08d5 0x17be24d84490bdd 0x3461d280d107b5 0x22a622d819f0921) (w 0x22ae140828d0d5d 0x752456c2810d89 0x223201dc2270076 0x7562b6817709d6))) (q (q (w 0x12e443804b03a1 0x158c16580d300c1 0x20fe258883e81a7 0x11ca3bdc4bd0ef5) (w 0x12dc449488d897a 0x224e2b1855b034a 0x1ca23c9c4bd0f25 0x1ca60d284b71126)) (q (w 0x124c113822101a5 0x16240d2832f0e52 0x90c13840d3896e 0xc141d842c38586) (w 0x201e11388068e53 0x224e0d28589107d 0x20ce3c9883304e1 0x61433c88570799)))) (q (q (q (w 0x95a42bc49f0656 0x119a126c24d0a76 0x1b5a12bc4490936 0x94229dc6d5073a) (w 0x61437483cd0a72 0xf8c07185e70bd2 0x128c2a742518656 0x14e606c80fc8947)) (q (w 0x128a2f3c05b0086 0xadc34c44a3831e 0x9c04780fa915f 0xf3419f83b10166) (w 0x19d40c285e30ca6 0x126c182846b0cda 0xcac1c9856b0892 0x17fc127467587be))) (q (q (w 0x27c40c82649163 0x6da40cc2370ade 0x13a2459c4a1043e 0x431a8353065a) (w 0x137a000c395072e 0xcb62ad82090422 0x1aea1cbc4f710f1 0x162c06844e9851a)) (q (w 0x18d62c587b681a3 0x1e2234dc40f0d35 0x161444c47898b06 0x1c6e2b9871a8f6f) (w 0x128a1b6c49b06d9 0x15bc17444a3850e 0x17762b685dc85d3 0x21c2094c2df0251))))) (q (q (q (q (w 0xa0430d487187be 0x1e4e3c9879e8c37 0x218228dc49f0a35 0xa3c069479f800a) (w 0x218613e88ae81a7 0xdea40cc2811031 0x14d4231437b8b1e 0x3e052800e88c7)) (q (w 0x119229ac56f108d 0x15e433a44658ad6 0x9462bc82508ceb 0x252143c2870bbd) (w 0xe7438d409588c2 0xba614582e888c3 0x4a22eec27f0bb9 0x15b43cc41298b0a))) (q (q (w 0x1c6e2b8879e8bbf 0x14d2007c56f001d 0x104c2c945358502 0x135c15747998ae6) (w 0x1e7e15a85a2855f 0x1102423c13d05c9 0x9ca43cc42507d6 0x179406248998522)) (q (w 0x13c423a40c58476 0xb1e08082c68477 0x1662018c0310d81 0x27c1d745e589e6) (w 0x16541b985968d83 0x1ae424c86b686e7 0x129c36f46b58d6a 0x128436d46b7893a)))) (q (q (q (w 0x1ad635a86b70db2 0x1fda35bc2370d29 0x38a2fdc7970bf6 0x9fc362460b8c16) (w 0x193c33784648d73 0x99c2a1825e8db3 0x99e0c787f284bf 0x93a08fc11f01c5)) (q (w 0x1d9a36dc23704fa 0x8dc13e81d502ee 0x1d9c2ef46df8ada 0x9fc3f345df82e2) (w 0x85c0b481ee8fcf 0x1c0609e8700915f 0xdb23fbc27f0fed 0x1d0e224832b0e86))) (q (q (w 0x6e60b8827f0371 0x1ece2b6827f0f65 0xf6a06ac58301a9 0x162c3d448b58166) (w 0x22de0b4824c8f53 0x6aa45cc0c704e9 0xcac1e3415982b2 0xf1e05f85348357)) (q (w 0x1e9a45dc3010695 0x1e6c36e48bd860a 0x1e6e37086d70d9a 0x150c29988b10375) (w 0x22fe18c80089163 0xd1a460c329067d 0x1c5a189c31306fe 0x129c35247178136)))))) (q (q (q (q (q (w 0x21da461c4eb0d4b 0x1d14004851d0632 0xfa425781a70f06 0x1b84366879b065e) (w 0x230a462c6dd0dae 0x1a2a461c53f0a66 0xf94360468b810a 0x12a463c5410a66)) (q (w 0x12e22988850f26 0xee41de874b1075 0x104c20d835a9077 0xee401083bc9193) (w 0xd6c18980089197 0x1e0c249845908b6 0x12dc1f48745065e 0x12c40254313834a))) (q (q (w 0x1bf637e824e8e8b 0x1b4a45ec3e51179 0x1242369c6c30af6 0x22420348cd8a1a) (w 0x1c4638888bc919f 0x1823e7c7cf0e7d 0x9b424948d18a1e 0xe7c209868291a7)) (q (w 0x235e121856691ab 0x1b1a46cc3170775 0x404154870f100a 0x1ffc2118737056a) (w 0x105c30685970a3a 0x14f42a185770a66 0x45417248058ae2 0x1ffc15a816903e2)))) (q (q (q (w 0x1b8c270851d043e 0x1f6420485210b26 0x181404f85710aee 0x204c2de862b0c1e) (w 0x4562a188050daa 0x11ec19788c501a9 0x211a462c6cd0dae 0x1cc1174847843e)) (q (w 0x13dc25c84450a62 0x84442386e3070e 0x10942e3859f056a 0xf841f286d70d9a) (w 0x16f4315811507ba 0x15dc40286d51026 0x45636586bb0a86 0x1b8c1f6877f1105))) (q (q (w 0x12a425383010d9a 0x183c37c846708da 0x105c306824f09c2 0x14fc2a185330ae6) (w 0x183c37c88c2845f 0x1b5404f82530eff 0x150c29986dd045e 0x211e35d81150eca)) (q (w 0x167c29484231105 0x125c24e86e10a1a 0x1434259852891b7 0x1b5c212855091bb) (w 0x138446e86e10af2 0x1b8c1c388db08ce 0x15dc3608409108e 0x21ac36685410a7e))))) (q (q (q (q (w 0x183c37c86110ca6 0x8bc36a809f04a6 0x1aec08a87650dba 0x1c9a2a8c5430a66) (w 0x16fc10f87cb01be 0x150c29982530c1e 0x142c378843e81bf 0xad406f86e3070e)) (q (w 0x1b5c21285c70b3e 0x1b342a883dd07c2 0x8bc36a809f10d6 0x15dc08a86dd0eca) (w 0x2aa06fc6cb0d76 0x118439588cb0102 0x10941ce83e7082e 0x1cec29041158ae6))) (q (q (w 0x1fd22a8c5410a86 0xe1c46e46c187d2 0x1cae121875e8e4f 0x165c1b9841306b5) (w 0x144439f44138ae6 0x1d7e27e85928e77 0x1cfa3e5c5750836 0x86c05a47f58a1a)) (q (w 0x165c27082b10d8e 0x1b8c204840b0b26 0x27c2b885510fb2 0x15ec16786c48aa3) (w 0x231436b86e10b8e 0x15441ee83e107ca 0x36c2bb88050daa 0x10643af455188be)))) (q (q (q (w 0x224086475f8ae2 0x230c38b8676900b 0x1fd437185430a66 0x15e4370857d0d8a) (w 0x35619780d48e2f 0x1b342bd83e90dc2 0x1b54167886b0d8a 0x1c5c36b81150b8e)) (q (w 0x15462a880db0dba 0x37a38bc3e90889 0xfb43ad40df8aa2 0xe8c2034551882a) (w 0x1094271838506b6 0x37e06f86ba89c7 0x9e2423c42d07a9 0x168a461c2d70486))) (q (q (w 0x9bc12380d70266 0x694167828f04e2 0x15dc36b857d0d8a 0x232e06f80db118b) (w 0x1cdc2d1812d1009 0x69444b8834900b 0x1b5c2bc86e091bf 0x238e27a847891c3)) (q (w 0x1b341f6804706a1 0x1be42338497094a 0x1b740bb824f0c1e 0x1474030836b0e96) (w 0x10a4288851506b6 0x168c2d087ff0dc6 0x150c2bb85330e92 0x183427085730a7e))))))) (q (q (q (q (q (q (w 0x239e37a859691cb 0x1252474c4170ae6 0x2392475c51108b2 0x165a472c0df11d2) (w 0x9e446185590566 0xd2c19483c90166 0xc1436684b7008e 0x1843af83850dba)) (q (w 0x10a4288851506b6 0x168c2d087ff083a 0x102406f81a50aee 0x27c30481850fb2) (w 0x184432987a70602 0x1b541f085431026 0xf262a086d711ca 0xcc445e883f0db9))) (q (q (w 0x1e9e2a085770d9a 0x110c09b821d05c9 0x1f4c24886e30b3a 0x12dc1c488e70aaa) (w 0xf2415a87e50f4e 0x16f420486530c56 0xf8440987d90c22 0x1b5c47286d5013e)) (q (w 0x37c0d285430aee 0x40c0ef43c98d96 0xa8c152835f07f6 0x18443ec861d0ca6) (w 0x1b1c03183e50c12 0x1f94366809f1026 0x15fc36a82b505ae 0xf1408a85c70626)))) (q (q (q (w 0x150c2bb85330792 0x37c06d85410a7a 0x124a0efc25908f6 0xfa425b832f101e) (w 0xf26288835a8627 0x15fe24a87710921 0x1b142be81150dad 0x167a3d3c1df01b6)) (q (w 0x22d23e9c4250aee 0x1e7c1ad825f0746 0x144424684250ebe 0x15f436b85770fa6) (w 0x150c40986090c2a 0xfa406a425f830e 0x150445e86cd01ab 0x1b142be86d701b6))) (q (q (w 0x101c0448546891b 0x15c41ad804b0746 0x144446384090ebe 0x97c24883130f36) (w 0x123436e84b108a6 0x1b5c30884250ca6 0x1b1436a857d1026 0x11ec06f85430aee)) (q (w 0x1e9c0ef80db0532 0xd6c20885208097 0xc0444640898a2e 0x102446383b30d9a) (w 0x22427a84550b26 0x27c40986110ca6 0x167c2e386d505ba 0x14cc08a875f0ae2))))) (q (q (q (q (w 0x36c2a085430aee 0x1b14470842501be 0x22602586e10af6 0x42418484cb0e3d) (w 0xecc1ad81f51056 0x102420c841105ca 0xe24222843f026e 0xa8c45e86cd07d2)) (q (w 0x170c329862b054a 0x182430885bd0c3a 0x27c40986c700c6 0x1b5415a82d70fca) (w 0x150c29981150b8e 0x109406d85410a7a 0x15ec36286cb11c2 0x22436e804b0dc2))) (q (q (w 0x22616785a28097 0x12c06d81151195 0x1b1c16384e283bf 0xb243ab84110c12) (w 0x171c1ad8813056a 0x14f42a1875f0c4a 0x36c46281df0daa 0x12c422987d70e16)) (q (w 0x204a0fac04b01be 0x1b7445e86550c26 0x22406a86cd03ea 0x77c36a88c5084a) (w 0x36c2a085430aee 0x1b1206ac04b01be 0x1b84212857b0112 0x12c2bb80d511c2)))) (q (q (q (w 0x190c41987448097 0x69413882470ab2 0x36c2e388c481ab 0x1b2c45682cf09d2) (w 0x238206fc04b0516 0x1b2c16780df0b8e 0x12e025828b115a 0x14fc29984a903d9)) (q (w 0x1ce400f81cc81bf 0x77e01e888901f6 0x3d20f6c4b10f25 0x9d446f88670e72) (w 0xf414981a504de 0x97e022806083eb 0x3fa163c7e5106d 0x14cc3b443138072))) (q (q (w 0xb92246c53f0a86 0x6743a644a98e4a 0x138e3f287ee8997 0x2372312c1a70925) (w 0x13dc1cb83310682 0xf242d043978e26 0x1b941ad47138ffe 0x1b323a2c51d0e4b)) (q (w 0xe24280851f0956 0x110c2cf84e106f2 0x1d1420884230b26 0x18742f082a303ae) (w 0x14f42a186090c1e 0x1d7c38982b50ae2 0x176c3d0874d8aee 0xb5c16e87e50d8e)))))) (q (q (q (q (q (w 0xe5c371821f0e26 0x1ab42bb85330ebe 0x1aec47082890096 0xe243f28712872f) (w 0x75c392471386fe 0x176c40582a30832 0xad416b82dd0d8e 0x12142cf85a10846)) (q (w 0x1384389834906a2 0x9c366846707e6 0x12344588301060a 0x14f42bb821f094e) (w 0x187411786d50a7e 0x93c30786f90c12 0x14cc2a1804b0d5a 0x203446e448d8512))) (q (q (w 0x1b8c366838711b6 0x183c37c848d01be 0x14cc11786d5049e 0xa2429f85430aee) (w 0xe5c3b286dd11c2 0x14aa06fc6cb0d76 0x21e2117c52900ee 0xe8c2ed835b0832)) (q (w 0x167c1ea82dd0a22 0x15dc21283eb0b8e 0x37c02586ad019e 0xccc2ed87e2849f) (w 0x171c1e982dd0fca 0x1ab4067842507d6 0x37e06f824f0096 0x158c127c5150afd)))) (q (q (q (w 0xe5e0d284e300c2 0x9d413781df1069 0x1bd4138448d8526 0x104c464883b0aca) (w 0x88c373453d8ae6 0x1c4e0bb86dc8dcf 0x32c1cb88870962 0x1c960af81a50526)) (q (w 0x156441a81ed0e25 0xa4c39282750ac6 0x13ac3e24713834a 0x1b7424b86e3011e) (w 0x1b5436686e701ea 0x10c0a381ed03ea 0x156441a83ef07e6 0x9d424683970ac6))) (q (q (w 0xa4c29f85770fb6 0x7b647081a50dae 0x202c4338417015d 0x204436a41f5896e) (w 0x20fc47586dd0a7a 0x1be40fa86cd0662 0x3fc04782550c1e 0x17438985430a66)) (q (w 0x1b8c0d280c7028e 0x15dc1cb80430dce 0xa4c47081ed0196 0x1f120fac04b0d5a) (w 0x1b7425284eb0146 0x1b543668331107e 0x1b8c0fa83ef07e6 0x32c1cb80430dce))))) (q (q (q (q (w 0x1b5c149853f03da 0x12c35688e1034a 0xfac24641ed8aee 0x1842b2884683eb) (w 0x3f21cbc0cf09c6 0xe5c246c043028e 0x7b406782930aee 0xe5e0d0804b0d5a)) (q (w 0x12c35683eb03d9 0x7b406781f5072e 0x12c2bb86ad01be 0x334021806081bf) (w 0x21e207cc0f901fe 0x144428a85db0de2 0x15dc0f6c4250b3e 0x15ec370804b0d5a))) (q (q (w 0x37c362857d0dae 0x51409f806081bf 0x20d40d4888903eb 0x6a6148827304de) (w 0x20d400481a704e1 0xb3c06781a8872f 0x20c446982c68a7b 0x6401c83310992)) (q (w 0x2a407f803d007e 0xb3c0d480c7072e 0xfe3a682548033 0x1aec07f8169011e) (w 0xe5c03087310072 0x14cc0d480c70196 0x1b8c44085430aee 0xb3c17e82130fea)))) (q (q (q (w 0xa443e782b10d8e 0xe606f804b0d5a 0x1c407a80211081 0x20d40d284870462) (w 0xb1e229827304de 0x1f2c18f878f0e89 0x1b54051803e890f 0x1cc435d8169090e)) (q (w 0x3ac065839700c2 0x1b1c01c82c7018e 0x1b8c15882130f76 0x1fd439f87cf05fa) (w 0x14cc16782910e76 0x12c35685430aee 0xe606f85711102 0x1b142be81ed0dad))) (q (q (w 0x15dc02586ad007f 0x13b402881f083db 0xe601c81ec80a3 0x28c35d877f04a9) (w 0x6406586d50e62 0x15dc299853d0352 0x1b8c16782fd0a86 0x1b7414881770fea)) (q (w 0x1ab444081f50072 0x1b5200cc0df0096 0xfcc36641a987de 0x95430786f91022) (w 0x5dc00c81a90146 0x150c29987f50dc6 0x22040fa80390dba 0xfc06f804b0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x662bb804b0d5a 0x6b4216879500c1 0x9bc12285a3107a 0xb3c14880cf04e6) (w 0x2384370857b0d8a 0x15dc06f86ad0032 0xc7c3bc40198096 0xa4c0d2826e8073)) (q (w 0xe62ba8038807f 0xca025c02108ed 0x1892019c33f0eda 0x193c39940df88b6) (w 0x2c20f6c56f0dd2 0x210c3b940b1860a 0xc14422846a858f 0x15ac058431f8892))) (q (q (w 0xcfe1d5874e8163 0x6521cbc75304dd 0xf320cac5af0bee 0xea203dc39b00f6) (w 0x115426f4405880a 0x15242a286fc885b 0x8e416344878ada 0x13260548008858f)) (q (w 0x12f41a684cb117d 0x15ac3d544cb8dba 0x14ce0bb824c89db 0x14f62e5830b0069) (w 0x175a29fc0a30ded 0x92c3824543831e 0x15de32683ac8a93 0x11ba2e5c56d10e9)))) (q (q (q (w 0x2302234c4690a6e 0x11be0e88493004e 0xc2c3a880a50ed5 0x53c0cb40a5814a) (w 0x65e1cf8852829f 0x115447145378ae6 0x17de0c788b28baf 0x732312c5cf0c95)) (q (w 0x1b1a325c8a50446 0x16243dc46e7847e 0x1c1614486ba8dfb 0x6ae1c983df0355) (w 0x1652389c55b09bd 0x1c962cb84111106 0xd6c399c4190b25 0x540e6473b9106))) (q (q (w 0xe4c1f0816a8e8b 0xf7c276416b8c12 0x1d3611b881289db 0x38a3a8c58b0f39) (w 0x5623a9c13d013a 0x162406f4159840e 0x1da62c088ea81bf 0x1caa1ecc58107b1)) (q (w 0x1614461472b8b0a 0x175e2b885d68ed7 0x235a324c0190c91 0x15e42f747738b0a) (w 0x1de61f888508bdf 0x14d20d5c5790355 0x6440c45358032 0x1e4e00c88608eff))))) (q (q (q (q (w 0xf1a3cdc1710f65 0x12742a143c78afa 0xa0e14185f68a87 0x13422fbc0190d31) (w 0x15e442b44d18b1a 0x1d0e24d87428d33 0x2922efc56d0bbd 0x15cc41d40a58ad6)) (q (w 0x3562c480d48f3b 0xb1a18fc56b063d 0x150400042c78032 0xda41b585988003) (w 0x138e2c284e28a83 0x13422a1c57b0a85 0x15e43a144d189ca 0xc7e24d831e89cb))) (q (q (w 0x1012000c3930001 0xfa4199408b8116 0x1d0e1f48586880b 0x1f608e807d0189) (w 0x3162c481a504f1 0xc4a089c11305c9 0x1a5c3fb411d8152 0x8c00443138bba)) (q (w 0x1e7e05488d88d2f 0x1922053c0a70991 0x8ea264c1870c2a 0x26c2fb423b88aa) (w 0x1eae227847c8f4f 0x17062e0864706f9 0x4ae1ed812b080d 0x191e04d87bf0499)))) (q (q (q (w 0x1c461c9871105d1 0x223d9c1710f81 0x112437047b9833a 0x64c0c887c28f7f) (w 0x9323e1c26104c6 0x1c1c23a47c58146 0x66e0cd815c8e0f 0x79a142c2850d89)) (q (w 0x100c39041e789b6 0x168421488d08e43 0x2fc30547d38b46 0x27c3a683e10faf) (w 0x13b442581aa8fb3 0x46e08d811e8fb7 0x1364348808b0ee5 0xa74395411f89b6))) (q (q (w 0xd6a3fac243018a 0x1fde1b9859509a6 0x1b8a344c6890a3d 0x1342e447258e4a) (w 0x1b5c15a85c6901b 0x204e2e386d6901f 0x1b323aec8830eb9 0x15c41b386dd0a36)) (q (w 0x136402b8773086e 0x1d74371851706ae 0x4bc39080610006 0x79c348808b0806) (w 0x71c0e481a10386 0x1dac3708335053a 0xeac06d87f50e56 0x7241a5408b878a)))))) (q (q (q (q (q (w 0x9cc13c836b053a 0x165c269855906b6 0x1b343ff82b30b32 0x1cbc19483390602) (w 0x194c013840910b6 0x18443e48645030a 0x1b1c17482390c12 0x107426780b30116)) (q (w 0x1b142c285a30b42 0x15bc15a82e301b6 0x27c1f080190726 0x4f4145880f0fb2) (w 0x1d2c27e8876804f 0x4f404e81188117 0x4be11c86448233 0x70e1fe83f50881))) (q (q (w 0x71e27c84b90a51 0x107a0e4c2d704e1 0xf1c36241e78242 0xd9e3a686c48697) (w 0xff62c287e50fa5 0x100e1c384250e2d 0xe3a21bc12705c1 0x10ac09544d986d6)) (q (w 0x149426c412b8746 0x2084376859f0886 0x10ae2c185c7084a 0x1af21a5c34b0dad) (w 0xb8226cc2370472 0x10ac093859f0422 0x10ae2c185c7084a 0x4aa28dc1770f5d)))) (q (q (q (w 0x1cec20887e10666 0x160c2128787104a 0x9c06d86e30696 0x101620283d48d7b) (w 0x165a376c4fb0e65 0x10441d184070552 0x109441285c706b6 0xd6a38bc6ed0b06)) (q (w 0x4c419983db0746 0x1c5c21b82e10806 0x84441287870dda 0x171c21285830b3e) (w 0x10ae21585928807 0x12a2372c4f30dc9 0x4f40138367043a 0x10141ed43678d7a))) (q (q (w 0x161437a87fe880b 0x142c37a85a08953 0x12a41b385850e76 0x12a61b386e30e4a) (w 0x91c068848b0a8d 0x3461d18407021a 0x694245c76b0565 0x1ce403781d28a8f)) (q (w 0x46410a807c8d7b 0x17a42e182e50ea6 0xba40f686110c52 0x102404e813d004e) (w 0x1b1c03184d30b26 0xb7416b87e50a2e 0xf1421285c70b3e 0x12a428c858504b2))))) (q (q (q (q (w 0x20f4245407d86ce 0x1fdc28c82e30a2e 0x4662c285a10ffe 0x164c0f6c409025d) (w 0x46408f84d30d8e 0x168c20e84cf0166 0x27409e83ab0b42 0x23841b384a90b0a)) (q (w 0x46603e86d70726 0x1b1c0f6836711ce 0x1b5c1c9811905ae 0x1f61b3809d00fa) (w 0x165408cc2e30565 0x10942cf851709a6 0x204c36b82dd05ae 0x14642c2807d07c2))) (q (q (w 0x1b6203ec3670952 0x1b3431484a5060a 0x10fc10e83e905ca 0x10943af83850dba) (w 0xd6a08fc59309c2 0xb5c16f811f01a2 0x167c28885c70fca 0x14443788585084a)) (q (w 0x3462c284250b3e 0x208c2a386a50d75 0x102c18580b30172 0x17ac3f8872f0ea6) (w 0x18a4315864f0cde 0xb8c1ae821d05ca 0x27403e80d10dae 0x13842cb8027027a)))) (q (q (q (w 0x1d1c1b384a90b26 0xf6208fc6dd0756 0x147408f835b0dea 0x164c2cb807d0846) (w 0xb5c08c411f86ce 0x16142cb811f0b46 0x4bc363411986ce 0x10441ad83d905ae)) (q (w 0xe4c08c84090832 0x4f401380d10dae 0x1f41b384a9013a 0x167c20c83c881a3) (w 0xe242128783087e 0x1b3436b87e5065e 0xf741f283e11026 0xd9c2c2807d01a2))) (q (q (w 0x3461c587a480fb 0x1b0203ec28b00f9 0x101208cc5570aa6 0x194208fc5570aa6) (w 0x1b743f086cd060a 0x154c41285710de2 0x10943c3811f0166 0x57c23741ed80fa)) (q (w 0xc1425286bb0f5a 0x167c36e848510d6 0x1b341ee81870ae2 0xf5432486e30532) (w 0x1be408f874307b6 0x2cc30a85e30ca6 0x14d430486110c1e 0x155406d86c50e9a))))))) (q (q (q (q (q (q (w 0x109404f85570aa6 0x183c37c81d4823f 0x1b8436382e9042b 0x206c2e382d70dc6) (w 0x59c0bc809485bb 0x22f43d68465072a 0x184430786530df2 0xf9418284a505d2)) (q (w 0xb5c37186cd0d8e 0x47c16e81190b8e 0x7b401382e3084a 0x25603e881b013e) (w 0x19e41e5881f08fd 0x4662a98559030a 0x107406887db0d99 0x8ac3ff85a31106))) (q (q (w 0x12fc45d872e81a3 0x18443668653008e 0xb5c36382e90e22 0xff41c6809f01a2) (w 0x1074280811881a3 0x4662a985a30b42 0x17cc3da869f0b51 0x1b1c163858d0b1e)) (q (w 0xc24315811905ae 0x1ecc32b86090b7a 0x34435d8765093a 0x15a419a86e10892) (w 0x117c04f80190aa6 0x9c03e834b1036 0x1b5c1f083930a32 0x1c9c36640d1812a)))) (q (q (q (w 0x108c36388830e22 0x14343a4859f05ae 0xd2c40d855301a2 0x25436b802700fa) (w 0x46433681d481a3 0xe4c00c84490932 0x133a08cc6d707c2 0x47e36b80b3027a)) (q (w 0x47c13980c50539 0x168c20e81190dc2 0x154c2ac82e301b6 0xf841c9809f0032) (w 0x87c01b40c58dae 0x173c09e80e705ca 0x1baa01bc02708c6 0x113422583fb020a))) (q (q (w 0xd7c01b8375054a 0x18742f686530c56 0x182430885bd014a 0xba411c8711025e) (w 0xb5c3f286c700c6 0x27c00c8569018a 0x9c03e834b1036 0xf841c980d10dc6)) (q (w 0x9e14580950dae 0x1c8428b80870fe9 0xb5c2c285a30b42 0x1f60bc887a806f) (w 0x14ec043c3e70e59 0x1b5405980bf0dae 0x2963eb86f6812b 0x3162b681770db5))))) (q (q (q (q (w 0x7c41f1804f1019 0x39e05985f681a3 0x45c350809910dd 0xb9c0ed81eb0b52) (w 0x17c430f86270542 0x8fc13186170c2a 0x15f409e8701056e 0x10fc1f686cc8133)) (q (w 0x26c370852504a2 0xaa43a485a5046e 0x101c08080990d8e 0x220c36b839f0846) (w 0x25430684170806 0x15cc36282e30e4a 0x1b8c09e80270daa 0x10ac38086d68133))) (q (q (w 0x15cc36282e30d8e 0x40601386d5082e 0x12c436682510dc1 0xf8c3664117897a) (w 0x1b842f684b701c6 0x1b7406286df0c22 0x73a08bc237022e 0x814004811982f6)) (q (w 0x160428b878b041e 0x42c3ff85a50ab6 0x13d4211869b0552 0x105c2cb860d0a3a) (w 0x344071411f8ae6 0x17b430282b90576 0x184430780e10bee 0x1b74062856d02ee)))) (q (q (q (w 0x26c36b8117023e 0x40414c8115046e 0x36c04a860d09c2 0x9c36a86c505c6) (w 0x26410e8519027a 0x145401b40958d76 0x7540eb86e10d22 0x183c30286f903de)) (q (w 0x1b7410e8177049a 0x220c28e84d30dc6 0x1bd415987ff0b42 0x105c306859709c2) (w 0x26c2b9858505c6 0x25401386d501b6 0x25630586f6806f 0x69437e85630925))) (q (q (w 0x3460b881ba8133 0x93a070c12501ad 0x105c1dc41018346 0x13b208bc55d0aa6) (w 0xd6427f411f8ce6 0x1604466413d86aa 0xa9c10481e482cf 0x116c197889e82f3)) (q (w 0xe7c1ad41cf800e 0x183434184f509fa 0x1c320f5c41707da 0x140c3d541ed8472) (w 0xa7608285b0849f 0x722150c2b10b29 0x7a40ae41c98b0a 0x15b439e8254856f)))))) (q (q (q (q (q (w 0xb1e42488708573 0x137a16ec56d0e19 0x6da104c5a10412 0x6cc0a742df82d2) (w 0x66405b8792829f 0xc34049862f0bea 0x24e01383630b5a 0x13bc0f8836308d1)) (q (w 0x6ce29b835a816f 0x105c1c38423087d 0x1bb4279835b07da 0x1832172c5730c1a) (w 0xd641aa82e509fe 0x105c1f6839f0d06 0x784300863285cf 0x20a40fb8093061a))) (q (q (w 0x75423480b702c2 0x21a401481ef03e2 0x183c2df86050df2 0x5dc01b87c1094e) (w 0x1b74145821d0ada 0xeac356851d0dc6 0x1834270808f066e 0x1efc23640938d96)) (q (w 0x5dc16e860f0df2 0x78626c86dd0ada 0x1cfc2d081170602 0x15441ad84d307b2) (w 0x138413d82f305d6 0x24c0f582b107da 0x15cc20b860d0b2e 0x22b427081e085d3)))) (q (q (q (w 0x168408b83010d5a 0x183426983d90e7e 0x105c2b985970562 0xd24440833483c3) (w 0xe8405580151116 0x45c1dc82f50296 0xfb43a5875b06fe 0x45420b85730b2e)) (q (w 0xb44177880a802b 0x541ad81e1022b 0xfb404981eb05d2 0x5620b85730b2e) (w 0x1d5c1a281170b41 0x364223838901fa 0x10a42b9868f0e7e 0x52420b823d0882))) (q (q (w 0x11a436e409387da 0x1fa4126860f0df2 0x57400441e189c2 0x45c18081e083d7) (w 0xa541ec85a10d6a 0x134c049827b05d6 0x5242a8835b09ea 0xfb42b9860d0b2e)) (q (w 0x157c1574093882e 0x78616c84d30b42 0x111c22083890e42 0x51c08781e0847b) (w 0x16820f0c23d0282 0xd4419a848505b2 0x21640a380ef0692 0x1d2c3ad837f022e))))) (q (q (q (q (w 0x24c15981e106b6 0x18342cb80150d1e 0x23c20b857307da 0x6040a9857e802b) (w 0xb9417380148127 0x1b8436f86dc802b 0x572077c6e30d8a 0x1b6c04986090992)) (q (w 0x15b436280ef04fa 0x2436586dd02ee 0x15742b2869d08c2 0xc542b983bd0742) (w 0xfb420b83bb062e 0x168437a8115056a 0x18342cb84d709a6 0xeec2ae83110366))) (q (q (w 0x105c1728015077a 0x1e9a00ac3ed0ae6 0x1682049c8ad017e 0x1c0c12b40ef912a) (w 0x51416241158bde 0xf5a08bc2ff05ee 0x1bf2064c3a50192 0xea0a2c4b511be)) (q (w 0x17e40a7403b82fa 0x1942e480590656 0x46c0fc8287001a 0x1f7412980e501c6) (w 0x184c2e286b704ca 0x193432a8615030a 0x2fc04f82370032 0x12425b81d0801b)))) (q (q (q (w 0xbe4166873080b3 0x160c2d0411b85fe 0x16c0388538829f 0x47e08f881080b7) (w 0x2ee05d813901c5 0x462014c21b0051 0xf444840e3833a 0x54e14a81168233)) (q (w 0x39a044c5850111 0xb12073c3d3056a 0xac408b82f9044e 0x5dc08f4117852a) (w 0x4ae2c1812a82bb 0x19120d9c4f10a51 0xb720f0c2370146 0x11ec2634215842a))) (q (q (w 0x8f625686e0844f 0x1302129c47b0665 0x11ec261425788f6 0xabe23d8334850f) (w 0x1b82162c4530dc1 0x143437042dd88b2 0xb9e24786e085cb 0x1b82174c4930dc1)) (q (w 0x125437042f58922 0x6be23d81ae85ff 0x6b2184c47b0a2d 0x12cc37041ad88f6) (w 0xc5e25786e08623 0x1312199c5890dc1 0x12dc370433588f6 0xd2e25886e0868b)))))))) (q (q (q (q (q (q (q (w 0x1b821b1c4b50dc1 0x69437043678b02 0xdd622d86e0834b 0x1b821bfc5090dc1) (w 0x1454370438b8a22 0xcbe19786e0872b 0x1b820d3c1a70dc1 0x1224370419f833e)) (q (w 0x68e0d186e0874b 0x1b821dcc78d0dc1 0x1f1c37043c98efa 0xf5e41c86e087a7) (w 0x1b821edc6630dc1 0x34c37043e590c6 0xfee2c386e081a7 0x1b821fec57f0dc1))) (q (q (w 0x1da437040df81be 0x101646e86e08807 0x1b821ecc3d90dc1 0x11ec369403f807e) (w 0x35606a86e08857 0x2382226c7190dc1 0x2154370445388f6 0x116e44986e088b3)) (q (w 0x1b82230c6fd0dc1 0x22c37044639152 0x119637286e08117 0x197204cc0990dc1) (w 0x59c370446d88f6 0x73e0e786e082cf 0x1b820a2c1450dc1 0x404370405980b2)))) (q (q (q (w 0xd8623d83608203 0x11be28782d10b49 0x20d406782911111 0x9240f1819a88f7) (w 0x61433c88268337 0x1f7444e836c83c7 0x2aa23fc32b0af2 0x96c24140ab803e)) (q (w 0x1f9c2ff8282890b 0x69402c428382d2 0x32c13744898526 0xb7e10d82de8917) (w 0xb820a9c2b102a5 0x4d416c82030fca 0x16842cf852b045e 0xd9c1728363045f))) (q (q (w 0x12462c288a2891f 0x167a249c6971141 0x5b4408449585ca 0x12a616285668933) (w 0x722256c88f00c1 0x12f43d144af8486 0x12ce0d682708963 0x22e2161c3330585)) (q (w 0x31c39544b5848e 0x6840768734896f 0xd041df40ed83ea 0x17fc16f43438686) (w 0x177440e854285bf 0x183c2f0851e877f 0x130e1f8879e8983 0x71a262c2810e99))))) (q (q (q (q (w 0x15b40f641c78702 0x46e147811a83db 0x14fa1c0c4eb0a35 0xa5407644c784fa) (w 0x78613e81e081db 0x252264c56d10f9 0xa0405240958502 0x36140800c814b)) (q (w 0x111a140c57b0f85 0x165a267c3f30292 0xe1c29844f1882e 0x1e742ae859e8a07) (w 0x10fc1c384f70a4a 0x109441244f7882e 0x1d421f45098b06 0xb1431f40758882))) (q (q (w 0xe343ab450d862e 0x105620a84468a23 0x111228ac4290b49 0x18228bc3890296) (w 0xe241a4451b8286 0x5a440b88b68a53 0x1ff229ac28d0436 0x18d4198405f80be)) (q (w 0x5fa29bc45b034a 0x111a0bfc003000e 0xf7c1d745398706 0x1f7c2ca453b8726) (w 0xc3431886408a87 0x12561b38494861b 0x14d20d9c37f0365 0xb2c3d4437f8136)))) (q (q (q (w 0x52407e847b008a 0x140a23dc0cf0522 0xe342224503897e 0x151e1c3834e8a6b) (w 0x1baa2a8c42507a1 0x46a2bdc1050212 0xa022bfc2cb0296 0x1c4c289428180c6)) (q (w 0x1112289c20303fe 0x109428b846f0a36 0xbb428a4581870e 0x108c24a42ed8eee) (w 0x16061f485808a2b 0x1a1c06180670b71 0x1b3c13287970372 0x53c30a85bf0a0e))) (q (q (w 0x182430782b503fa 0xefc2ee83130a02 0x9fc0c782370856 0x133424e81710d86) (w 0x6ba033c6c3077e 0x194160414f8402 0x17b405d80e5012a 0x7e404d86f70c22)) (q (w 0x694161406584ba 0x19bc2644095851e 0x16d433240bb8dd2 0x50c39882f681cb) (w 0x46e147811b0afe 0x63e02483f101fd 0x1a0a0bec17d0961 0x8840fa41b987e2)))))) (q (q (q (q (q (w 0xe6c06083ca83f3 0x8061f9868483fb 0x9761f784170d1d 0xfbc0dc838f087d) (w 0x9961c484468373 0x10da160c1470fc5 0x168c3f282d90422 0xc4e2a982c38b3e)) (q (w 0x221dfc57309e1 0x160c2a843a18742 0x1821f3c3e7073a 0xfc06580cf0202) (w 0xccc1eb82cb0ac6 0x47a01fc2cf0f2a 0x1b7436b86d50146 0xf400443d78d9a))) (q (q (w 0x1b721f8c247048a 0x23c11486e31136 0x10ac05387468857 0x127601088348857) (w 0x3d424e84770855 0x9dc09f80cb038a 0x158c01f82930e62 0x9142af8559046a)) (q (w 0x29c36a427787e2 0x3b413482fc8857 0xa4c1f88277039a 0x9de43f873081db) (w 0x3b427182cf0f29 0xa4c13b82fc81db 0x1241f980fc84ef 0x10c165826e87e3)))) (q (q (q (w 0x11de0768293037e 0x3d400f88350ec5 0x1cd40fa829308ee 0xb3c13b44b181da) (w 0xc9433a86d48993 0x5ec2a9855d0dba 0x20d436b80090fde 0x5c02180e90596)) (q (w 0x3b40af803f0526 0x5e25880c7066e 0x5e00b81490991 0x3a6224849b114d) (w 0x6a419587dd113a 0x114c44286dd064b 0x31c00b83dd0dae 0x57c01f84b10166))) (q (q (w 0xfac07e401781da 0x33c39a847703ea 0x95200bc293002e 0xfcc13b403f8472) (w 0x1b3402482cf0292 0x6c2234017802e 0x3b611c889a8037 0x19fa13bc2cd0915)) (q (w 0x28c0764477803a 0xb5411d81e88917 0x32c452826f0aa6 0x200c07181ff0446) (w 0xa4c122819d02f6 0x51c1c6847681c7 0x1f942d041e98456 0x7342c2822b0a4e))))) (q (q (q (q (w 0x51c1cb423b83a2 0x20d41ea8889084e 0xa4c3d4856507d6 0xb5636b858b019e) (w 0x77c0a382690785 0x162c06782931112 0x77e36b83eb05aa 0xfc409a82530ff1)) (q (w 0x69424683c300c2 0x77c41a87510342 0x162c067829307d6 0xa9209ac2d50dae) (w 0x1c7a0efc54d0a8a 0x151a081c1090206 0x1862084c04907e6 0x9a61af830f0be6))) (q (q (w 0xb561f780a901f5 0x1e0200dc1470035 0x1f942b1826f0202 0x4d41e2829309c6) (w 0xbfa080c1a50666 0x59c17283110662 0x108c208844282cf 0x1b1c24586d4861f)) (q (w 0x159412187790e9e 0xf41f984cb0ab2 0xa4c09a83c5055e 0x8407f43118006) (w 0xc4427181470a52 0xa4c24482af07e6 0xe5e01e8135078a 0x11042c984230a39)))) (q (q (q (w 0x14ec36e84091036 0x1f7432c864f0e52 0xf14229848d0166 0xf7c1c981470656) (w 0xf5620485968787 0x77c282829d0b75 0x1204241812108a2 0x193430e867903c6)) (q (w 0x4861c983af109a 0x3b4090881b07a9 0x1b1c15982b5030e 0x3ac395827304ea) (w 0x10ac3a783df0786 0x1614149808f0152 0x18c0058005002e 0x4d419583c508a6))) (q (q (w 0xc3c1ad4121893e 0x942eb806d00a6 0xe4c05183b10602 0x1d3c029c1d50dba) (w 0x1f7432c864f0cde 0xf741f780b30daa 0xa4c09080ff01ea 0xcac1e28453007a)) (q (w 0x1aec1cb86cd026a 0x19bc029406d828e 0x3ac3ee86590c9e 0x114c35d803d0166) (w 0xf7c0a3832b078a 0x11e4236859e80a7 0x3b442686dd083a 0xacc047849d07aa))))))) (q (q (q (q (q (q (w 0x14642c2829301ea 0xcac1e28453007a 0x1b1c00b85590ac6 0xe5c36683df0486) (w 0xf0a075c33f026a 0x3ac02980ff011e 0xf41498135067e 0x51c02e83970d9a)) (q (w 0x472029c6bb00da 0x14c036c6d507de 0x14e35d8293028e 0x1b741d5817707ad) (w 0xf141cb833108b6 0x3ae35d8053026a 0x3ac36a842b0635 0xcc4201800506b6))) (q (q (w 0x1ac09a83c5072e 0xa4c02981a5039a 0x1b2075c6bb007a 0x23c0ae406d8526) (w 0x1b41d58321004a 0x1cc03580eb06aa 0x69422d81cd0dba 0x1b3401e829300a6)) (q (w 0x4d41e283970662 0x10742d140538d76 0x23c15983d5109a 0x114c2ac87e50b0a) (w 0x90c080832b078a 0x4d41cb86cd07be 0x1ae00b84e3067e 0x15642b1837100a9)))) (q (q (q (w 0xf4035802509c6 0x13ac32d84e480ab 0x1b3428c86dd04ae 0x18409480f480db) (w 0x138c14981a104da 0x476211835a81d7 0x8140ff85a709be 0x7440e684710466)) (q (w 0x1b402a831d01d6 0x14642c2829300d6 0x138c2b187e5007a 0xe5c00b8101026a) (w 0x95c1f7803880ab 0x1ae01e829303a2 0x1b54035826d05a9 0x138c080856500aa))) (q (q (w 0xa4c01e839700a6 0x3ea029c5190d76 0x2421580c707de 0x138c0218293033a) (w 0xada02ac6d5106a 0x11e2035c3750806 0x1a4c26b80ff076a 0x15d43dd83ef06ae)) (q (w 0x161412b84571006 0x1ac0e680730a32 0x138c02181d10ee2 0x1edc2578135078a) (w 0x15b4076406d8526 0x63c265808f01d7 0x1b1c035806d0e46 0x12bc3b880730012))))) (q (q (q (q (w 0x1540e881cd096a 0x161409a83c50daa 0x138c02182930f6e 0x28c0754055906a) (w 0x12dc3dc81c880db 0x152076c8350526 0x15607686c700da 0x165c2ca84110a39)) (q (w 0x1b7415980fb9036 0x5c07680550243 0xcc4035800880ab 0x1540d28059096a) (w 0x14c41a87b701da 0x161409a83c50526 0x104c1eb40538d76 0x80202ac15f0566))) (q (q (w 0x1af415984130fda 0x190c1c58055068a 0x138c44283fd0526 0x16140ce8135078a) (w 0x6a202ac157002e 0x1661ee84eb08fe 0x164366806d0e45 0x1ae0a380fe80b3)) (q (w 0x154075808f00b2 0xa4c09a87410166 0x138c02186c70b0a 0x138a02ac8850dba) (w 0xfbc1eb406d828e 0x7c03680ff0402 0xa4c44280550012 0x14c0af8135078a)))) (q (q (q (w 0x15635d84e30086 0x1c001845f0305 0x5c02980550242 0xde434440558d76) (w 0xe04280867f0ce2 0x26436a83fd0396 0x9ac1f784a500b2 0x1b3419880b304da)) (q (w 0x51c10080f501fe 0x161409a83c50526 0x5c3658563043a 0x20d400f801d007a) (w 0x91c44286dd09d6 0x45404b8194803b 0x7640ed83110d9a 0x3ac33b860703de))) (q (q (w 0x15b400e810103aa 0x221400586dd09d6 0x1b1c02a8247106a 0x1b2c10e813504b2) (w 0x14c0af86bb002e 0x1b341f9834c8017 0xabc275856d022a 0x6fc0e080230dba)) (q (w 0x3b44428187034a 0x2c12184b70392 0xf14149805302be 0x8ea005c6bb026a) (w 0x12d44428009007a 0x12ec07185850526 0x15640be8834803b 0x13e402b40538ac6)))))) (q (q (q (q (w 0xe3408c853100f2 0xa4c27180430456 0x740d085db0976 0xf402580f480ab) (w 0x91c41a826d110a 0x176c02a85630ab2 0xa4c25d801d0342 0x5dc07486d4803b)) (q (w 0x20d4136803d05aa 0x17bc33d866f0526 0x1baa025c187026a 0x1ec008816507f2) (w 0x6ac27784e7075a 0x139418284ed01d2 0xfbc36a87470726 0x8ac1c6801b07ba))) (q (q (w 0x19bc31d804b09c6 0x17bc33d86810c9e 0xf1422982930656 0x12e0c386dd026a) (w 0x88a02ac4bf0211 0x20d413788970196 0xa4c38484e30fca 0x168406588d080b3)) (q (w 0x8ec0f487e504de 0x16141498835007a 0x57c1ee8324807b 0xe34059864b0036) (w 0x138c13a80430456 0x154366804b007a 0x1b7422985850526 0x4d41e282af003a)))) (w 0x6e35d800b0dc6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,487303126885849985665942617435662641807364),(5,100615582523432),(6,103065206163136839428792345),(7,26599504347340331592785925),(9,129659803073003585993244677),(10,1745097),(11,106115154387097),(12,119),(13,100615582441512),(19,5704785945),(20,89464680084048367610699781),(24,7379517314305567694857),(25,54503702640835042062978554688285376516),(27,35737886326809),(28,8449581680390569140357),(29,70126147015730145602445445),(31,1387172460864241684),(40,1351142015785893924),(41,1031434827868823721),(44,8892375579258210533529),(45,4381530368342878068671140659871889),(47,131953274978463),(50,2352977410815645660933185998217241),(51,524941586914355323686628261929),(53,7969822186296535294088),(58,122060556402833),(62,218259836411922),(63,130869245464505973024653331),(65,999920078253367443),(67,118211795894422),(68,14899749047),(69,1099005867796832358),(73,6715137308219968774169),(74,869297544702009446),(76,609136624331711182028036972646),(82,35062095787624625246248980),(83,117108861247637),(85,90719911059602),(86,14228324501),(88,6957158679035360798901875314835497),(90,32644317926366662577430553),(91,107605466460576114031329316),(93,15385052987364913643556),(94,26295833830209098598187012),(98,169331569205303),(100,9076770979995400216723),(104,89464348029144242426552328),(105,7933005281335363051622),(106,69218013764448477974298726),(111,1044943977483362406),(112,963858841145106578),(114,192971404951628),(115,4503229787094710693585857590779924),(116,13134545706773861965860),(117,508963389520175124),(119,9076897091780888477874),(124,534855083523274103454310801556),(125,15369470052),(129,3911052049636785348624),(137,96716463925153882662150157),(139,869297543762411673),(140,70126146975193350909665413),(141,106115490046121),(142,15705301196),(143,34155881038276065239531540),(149,8117553798961385881752),(151,27808540860944496162439188),(158,131957302001883),(162,72844791223292365968318566),(167,819752450168995943),(169,869297544232247449),(172,100067035119783),(173,9076897086833085964451),(176,107598678076773038303813667),(179,9076883576034472280166),(181,93393873388691400723472406),(183,14648101966986046939156),(185,732891939054749633958316810245),(188,105016045428898),(190,9003042556543233237125),(191,11275640979),(192,15302197413),(194,3383639),(203,1098998720098902164),(205,8338770590665645785251),(207,92919941062758),(209,96218610196582),(210,100616656707686),(211,100616522457190),(213,12618036868861838139465),(214,783718705347706983),(215,819750800901554279),(217,8892389116999154401382),(218,66498742336053757865033856),(220,4868345348517894121299778548736144),(225,72845971977059714811035800),(227,1085498367449604297),(231,4990076943131761683682655915499622),(234,195720653889637),(240,3394597273064513740855),(243,192420910940183),(245,68310876614819996096413828),(246,169331569156152),(250,106114550341785),(252,869292046204280985),(253,3791284591385592259336257910984269128706162692),(254,103367511432038939214929939),(256,7416419872882147139732),(260,9076870070734558085295),(261,16040419490),(266,508963389520150578),(268,89464347826474012052168712),(273,132503030800542),(275,1080992017096704103),(279,9076883582633018982592),(286,132506789388390),(294,169328549068820),(295,108203214796076295335501894),(296,2089303612807920178335212470714388),(297,13423403111),(302,134154714030227),(303,905319193217540233),(306,990910678767501457),(307,19275915564512635014459288806314246164),(308,6896306499370721649891021934542868),(311,855785096552431766),(315,7121271975399778410649),(320,6287906010875538095277028935933956),(321,4280153588487720198185),(322,100059920670745),(323,1080992018975752295),(336,134156257861819),(343,14362927207),(348,31435797993673398105178132),(351,1783460091014864912),(352,999917878022185105),(353,1108007567010046096),(354,15369789542),(355,93393319986369189638496281),(357,106115691372688),(364,12819325072),(366,15772442726),(367,11400596801488758841382),(370,16175194214),(371,9076870068534930620518),(372,9076843043636752203878),(374,1085498365033554097),(378,9076870068534930358374),(383,9076870065234516426854),(388,1080995317913337959),(390,32039855012065095822385156),(391,14698545312),(393,1103503967382675600),(395,128108474212454),(399,255046176864330879080394727460),(401,954875284611965077),(403,1026937276964839561),(406,1112518866104737967),(407,118210990497894),(409,16577388646),(410,1049464070926041191),(417,73752334255338614129483924),(418,128106594902118),(421,128108473950310),(425,224307486343244),(431,102762974708232082422341652),(432,1080995317913362535),(433,132506788896870),(435,2023526),(438,13134568225872584286281),(441,16376242364),(442,15235047526),(445,1022641235424445851597449682964),(447,62127306252313),(448,1603343596529557577),(453,16040943718),(458,16040452198),(460,3911101602428839280644),(464,117112149655684),(466,128106460668006),(476,1031441426146426982),(477,990910679573102740),(479,1745084),(480,9003002016999425630355),(483,391859900986613785),(484,9003074083387744739430),(489,9003074083389892231270),(492,15772139622),(493,16174538854),(498,855784545454309478),(499,14430150854),(504,7416419872882147139734),(509,8191327264457543041126),(510,74357719574409954863661158),(514,1085497266528657510),(522,972894631460708512),(533,89070710726740),(534,1071986469458714794),(539,7084410014100092207265),(550,9076870066881837711462),(553,14362271847),(556,9076897091780888379494),(560,7010591510958326489190),(561,9076870068531105128550),(562,132506923122790),(564,13134568226422339960868),(566,1080995318114664551),(567,132506050896047),(573,7969961824276283056281),(575,267426182052135883570458206230),(578,7261394825205866787596874396655639),(579,4538385488073688809508),(583,1085497265454653542),(584,15973441719),(585,487803992560157214805417148549),(586,16175054950),(588,13134590742770135670825),(593,3800421132487614603289),(596,9076897088482353496166),(598,1108018012437594256),(601,4989943235330579381135807675121767),(608,93393689024846101723349040),(609,990909029500002437),(610,169330495381529),(611,1387172462609309751),(615,990906280721260697),(616,15495773987504701325371),(620,12483739699),(628,11274756121),(630,12544240881519320178708),(635,1085497817224118485),(641,1085497266058690729),(644,16175161559),(646,1062975420436652134),(648,132505178480831),(649,1071986469458288815),(650,16175030374),(651,999917878022512785),(653,106114550341776),(654,15906676954),(656,16175112412),(660,7969898772232433442952),(665,169331569131540),(666,1085489570483798161),(667,69218382699329952165290086),(668,1085488470972539040),(669,102762974726247580644745236),(670,982954919705807997295122317321),(671,1387172462609236023),(672,14027432124),(673,130857723216060),(676,9076897086833690108051),(679,257522661221276436268543426585),(699,124523639479311455545344068),(701,3911052049635980042244),(704,132505581199553),(726,25390246441303525124358148),(727,216056316706820),(728,218255339962372),(729,1697253593662491852804),(730,220459195646028),(731,124521868339641412000743429),(732,224853215133712),(733,217706389553168),(734,3449141),(735,3481897),(736,4132435505865285681168),(737,3514653),(739,1761470),(740,21762362033678585266511876),(741,13134568226422339960873),(742,3318025),(744,126033542186047456325828627),(745,215507366297616),(746,129660319644891343849947155),(747,129207985799332),(748,124824616366432827151122451),(749,11678261401),(751,3984960646211978018857),(752,3481969),(754,132506923532476),(755,4381530368342878032642343640907921),(758,3514649),(763,4279923879067529691156),(765,255046175757382102974789394468),(770,3481901),(774,1933525),(777,3547445),(778,3383607),(781,391859900516605960),(785,1071986469458567338),(786,2760969),(790,999920077985357984),(796,19275996696640531701773554442528407620),(798,986391133604241540),(802,27808540860944495961063444),(803,3246879178345370820616),(809,3514709),(816,990909029164671124),(819,1112493574183149722),(821,1022575349041176431039385059378),(823,3416421),(824,3449189),(828,3383655),(830,3449191),(837,102816350904452),(838,12550824068),(842,93694961032856553415655449),(843,108312969625746),(844,1022572628662875835702933266454),(852,14228324373),(856,105565331456057),(860,12214280233),(879,508963389520224311),(883,12482699315),(885,3911115109376611991556),(887,15705284826),(888,1917149),(889,105565935607991),(890,12819341495),(892,3481957),(893,2924853),(895,19275915559573569796012425065751937032),(898,11274821689),(899,604186074354943536047022768328),(901,12953436321),(903,1387172460663029801),(906,9076798002144061595846),(909,8560320691077555454115),(910,609131183648982553635815882898),(920,106114751733918),(921,16376496333),(923,122060489269402),(924,12819243169),(927,15973490871),(930,55617081717386495296446597),(931,15302557813),(933,16376242373),(935,1736821),(938,8560118009301034098824),(939,12953575568),(940,1085488469965807769),(944,16577691836),(945,869295895434641558),(946,15301156901),(947,1607848842404184100),(950,99135754527523827993837585),(951,103367511432038939215175702),(954,131403519107230),(955,132504104607902),(957,73753182918166990569373865),(959,3136194211403266203670),(962,132506923630800),(964,1949911),(965,8560320698775009304709),(967,120410819035284),(968,122607426191521),(970,869299193029795985),(972,15839486165),(973,3984960646211910893609),(974,8412706208291128754376),(976,1387172460864405545),(979,4279923879067529715734),(984,7896030720696392024215),(990,1607848842001416212),(994,169330495389732),(997,15369674957),(998,135805861069005),(999,106115490054327),(1000,693273021577830176428195479560),(1002,70125113957525223174881425),(1005,31133566520765790011596820),(1006,103367511405016791560798230),(1010,12819292304),(1013,8560284664479895593158),(1014,116559306727570),(1016,102762974726247580644352020),(1017,2353017022478571493482564220649492),(1020,8191327264457341984921),(1021,1085497266528452783),(1024,881506399539432153216383746068),(1026,9076798003793194598579),(1027,58337459959424590292328581),(1028,869295895434625184),(1029,990910678767616160),(1034,1351139264590807057),(1037,2007140),(1045,10478164997470417002516),(1046,1076460377775333538),(1047,886439421420138608910144364614),(1050,12282388612),(1063,7121289990348245041297),(1068,9003002018649968648388),(1069,103367511432038939215175750),(1070,963870386419851413),(1071,1026942225304035460),(1074,8560176560494236450949),(1075,8560118005452541960325),(1078,881506399539432153216383909924),(1081,15369732284),(1089,16175177946),(1090,125905424130194),(1091,8560118005452542083217),(1099,8560118009301034123397),(1100,74356059205296692592320662),(1104,59546385810566066260443269),(1109,100066832883737),(1110,12214280217),(1111,1351139266201468969),(1113,732894659211671279963491057700),(1115,169328549109780),(1118,12544240880419607224345),(1124,15705284821),(1127,8191345281055679996051),(1130,1031444725688344777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486800,get4 s2486800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6c0d2836300b1 0x2e35d800b0dc6 0xa3c11482cf0289 0xa2c01b401b8d96) (w 0x2c356801b003b 0xe0200dc6bb0dc6 0x8e40bb86a90f7a 0x25436386d50ad6)) (q (w 0xf600586bb0036 0x14dc1658885110d 0xa3c0d280d50696 0x164c1ec88c88097) (w 0xa3c16784610ab2 0xcdc02586dd007a 0x1f5202ac6bb0016 0xa3c16682cb0e62))) (q (q (w 0xd0c1f6835080b3 0x1b540b5825480db 0x5dc2b6806d0d52 0x1b600c83290d5a) (w 0x219403680d50db9 0x20d4059804110ce 0x26411a85590aca 0x1b5c02c846104de)) (q (w 0xccc0d280d3068a 0x4cc0444041851e 0xb34036c26f00b3 0x1ee14781a50e62) (w 0x20d4330801f0e89 0x9d41e0871c803f 0x232427f836f003e 0x13541fe40958ae6)))) (q (q (q (w 0xccc0d2809509a6 0xa3c2c887ce812b 0x7c01188a0812f 0x69422c8835012e) (w 0x1ec2b9828f0666 0x7c16782708047 0x8c46484ff06de 0xf403d8095073a)) (q (w 0x1b3402580550dba 0x694005828f0082 0x6c28c83330d76 0x7600e86ca8037) (w 0x6e00586ad0036 0x76005801d0d59 0x8e14780590ec5 0x26c23a80eb0db9))) (q (q (w 0x1ab4371873f08da 0x158c2ac82430d8e 0x1cc40de81c50046 0xb3403682290442) (w 0x1aec00e828f0e62 0x159a011c01b0016 0x52c17e403d88ba 0x20d444288068083)) (q (w 0x9c2025c28f048e 0x7a02ac28f0b0a 0x91441a8493082e 0x8c1678055048e) (w 0x7e35d801d051e 0x1b7402cc0eb0dc5 0x94c3bd806d897e 0x10642c883d106b6))))) (q (q (q (q (w 0x46c21d84330822 0x1b1c029806c80f7 0x14e41a88970486 0x156417e807b01c1) (w 0x90c36385650abe 0x225c12382450926 0xa3c13786a9106a 0x112418282b880db)) (q (w 0x12c40386dd02be 0x12e41a8235051e 0x112418281770571 0x1ee36684970dba) (w 0x3840868421080d 0x11e428e82fd024a 0x9bc036807b110a 0x14c366804b0596))) (q (q (w 0x20d444b8493092e 0x15941238243048a 0x6c2b182350ab2 0x1aec00e828f0046) (w 0x7c00586a90daa 0xc1c01580128017 0xb3c02a4013809e 0x2e00e86bb0016)) (q (w 0x6e020851b05f9 0x2c0d0828f059e 0x2e35d8023003a 0x22f200ec4170f39) (w 0x15c4254401f801a 0x11bc38584428047 0x115c12485668083 0x137c15385a08097)))) (q (q (q (w 0xaec13140538a16 0x1b61f688d480ab 0x45a03dc70b1015 0x2c362409583f2) (w 0x26645686ac812f 0x2002069c4e90d59 0x111a06ac6130cde 0x1ddc11740e18bb6)) (q (w 0xf6c1b382e50a56 0x16c406185ba81c7 0xdf4312803281db 0x3d604d85328067) (w 0x82c0f2820705e9 0x42610185a08203 0x6aa08ac7e50b45 0xcac0c28679105e))) (q (q (w 0xd0421f41178af2 0x21642c184250e2a 0x10fa08dc573082e 0x113c2684121870e) (w 0x4a62148444824b 0x6ba018c0310d5d 0xdd400441338eaa 0x51601386aa826b)) (q (w 0x136c2ca85590555 0x106c2c9415789a6 0x45c336415d8ae6 0x1bec0f6416586da) (w 0x11240b2416b8702 0x60e212808882cb 0x14c20c7c4230111 0x3fa0cac3870972)))))) (q (q (q (q (q (w 0x1c3a040c0fd0102 0x2540a940fd85be 0x11041b4838e812b 0x197c1e64153888a) (w 0x414048839b00fe 0xea401e407f8482 0xaf400785c8807b 0x24c30d813b0272)) (q (w 0x27411f8259014a 0x844184400f8726 0xb601682188123 0x15da049c1450d91) (w 0xe4c2248305022e 0x24e04986d0820b 0x1afc36180270d4d 0xedc010885e828b))) (q (q (w 0x1c12384b28043 0x15b41c9801e833b 0x4cc0e9401f87c6 0x1db4019833c8267) (w 0x45c0b283650c6e 0x11241ef832b020a 0xd6a019c49b060a 0x177a082c79902ba)) (q (w 0x19e361823700ce 0x131202ac0c300a9 0x15641564117858e 0x59610885da82bb) (w 0x14d20d0c58d0cd5 0x5a402841a58296 0x2042f340518436 0x1d9c24c40438086)))) (q (q (q (w 0x16a0d4c1710ad6 0x1e2436b405b8102 0x137c15382b2835f 0x16942a1855b05da) (w 0x6f6279852d0b3e 0x1842aa85530411 0x13cc218838d0b26 0x14c15941bf8852)) (q (w 0x17942c985550aa6 0x6fc29684290eee 0x1b2a0e0c50b09e6 0x19c35941c5804e) (w 0x19e3568093038a 0x124414b86b101fe 0x8442f800503ca 0x146415783350692))) (q (q (w 0x1ddc3c2860d0a12 0x18403887910446 0x6fc29684290a26 0x704217850b09e6) (w 0x12440f240938ae2 0x3fe0b38159034e 0xb8400382450079 0x24c2ca805302f2)) (q (w 0x14241ac85a101fe 0x88c3bb85130c1a 0x142c27981bf0a5a 0x1b5201ec4dd0852) (w 0x1834029c6ad038a 0x13cc0df852d0eee 0xa5c02d84290a16 0x1ddc284803d0b0a))))) (q (q (q (q (w 0x18403887910446 0x6fc29684290a26 0x704217850b09e6 0x3dc3588066807b) (w 0x1e443bb851901b2 0xd2442f80030042 0x10bc3c28223066a 0x10a4289806100e2)) (q (w 0x119415781bf0a5a 0x137c22a860d0a12 0x704279850b007a 0x158c07785950dea) (w 0x137c31185550ab6 0xe279850b007a 0x164c20481e10d95 0x1b341ef83930aa6))) (q (q (w 0x161421b8445070e 0xa9c36a81af065a 0x150c2cf855b09be 0x142c279860d0b4a) (w 0x167c2c286c50006 0x1d5a010c50b0006 0xc2d28021034a 0x10e40de40218a16)) (q (w 0x167c2a985930042 0xe28584f30006 0x1a436280c30b81 0xc7c37f8639081a) (w 0x15ac224830508fe 0x1b7419583930a32 0x125c19a81cd02be 0x8340d7852f09c2)))) (q (q (q (w 0x3c42cd852d03e6 0xb0c39c843701e6 0xb641ee85210886 0x1ab41f986cd0fca) (w 0x1bc424a86cb004e 0x49c0a640218006 0x1b5420b83ef0886 0xacc1df40218042)) (q (w 0xaa439b403d8daa 0xd6c01e86d5077e 0x1b5201ec00309f6 0xf6001803d020a) (w 0x51c02dc6f10885 0xc01e80270d5a 0x292010c6cb0042 0x1b3c0a2874f0d52))) (q (q (w 0x19e25186cc807b 0xc60b480310c8d 0x1aec01880670dad 0xf41f682990266) (w 0x1ab42918027050a 0x176c039806f0b26 0x154c24a81370876 0x1694365850f0b0a)) (q (w 0xf7401085c70b46 0x16a018c00300b6 0x101c1ad403d8006 0x10ec09187cd00b7) (w 0x143c0188061007a 0x842d185a50aba 0xb6415940218006 0xefc30685250b4a))))))) (q (q (q (q (q (q (w 0x10e41c6843d0386 0xc1ad812b0042 0xe1c12984390706 0x452018c4950042) (w 0x14942c9403d8b0a 0x19e2d185a50aa6 0x126c2b583050c71 0x138419586dd0892)) (q (w 0x154c2cd8593035e 0x16a034c521092a 0x164c0308557025a 0x1a42cf85250a1e) (w 0xfbc36680670daa 0xe1c21c803d0062 0x841bc8383071a 0x3a2010c3dd0006))) (q (q (w 0x2c433780330022 0x1f6c19581ab0cb2 0x146436685530ad2 0x10bc2c9841d07ba) (w 0x109422983f301b6 0x206c30686d50042 0x1b5c010842f0b26 0x17f2008c021084a)) (q (w 0x1aec18281b70176 0x1c140bb86d50d9a 0x84c40d83f30c1a 0x61c21a82e50a5a) (w 0x125c2a9855502ce 0x164c008848f01c6 0x1b2c0108425085e 0x108c441860d00a6)))) (q (q (q (w 0xf7c03440118042 0xde429282c3035e 0x1d403386d50d9a 0x13dc090843f0882) (w 0x4444184230822 0x1d418985928043 0x4421184110882 0x42429640318042)) (q (w 0xc1ad40338a1e 0x176c02940318062 0xe0c3e685390066 0x8430680310832) (w 0x1bc403d40118022 0x86008800300ba 0xc6030870b0251 0xc2019c2250ff5))) (q (q (w 0x441c380330042 0x10a437780408043 0x1c2c187800300c2 0x1bc402040318022) (w 0x16d201ec0110006 0x182409781a10816 0x1b1c0b783930472 0xd6c1ae86dd0dae)) (q (w 0x16ac04e86a10d46 0x10bc2cc82b1036a 0xc41168195007a 0xc28c802107ba) (w 0x13a4306874f05c6 0x160422986ad0362 0xcc385830f080a 0x183436a83870022))))) (q (q (q (q (w 0x111c21283f48043 0x1c2c37880318082 0x4430680030066 0x10a425640218042) (w 0xf62c980670aa6 0x841c687570de2 0xf2010c0110006 0x1bc4008838d0eae)) (q (w 0x1bc2029c003007b 0x140c35d405b8006 0x10401884290eee 0x14c019870b00b6) (w 0x86008860d0042 0xb942ce87950669 0x1ddc030852d0a62 0x148402087590852))) (q (q (w 0x1bc400880330042 0x86001803d0006 0x44020851100cd 0x8427d811d00b6) (w 0x76408140038006 0xdea008c2a3054a 0x139c2334021813a 0x35c1f240318896)) (q (w 0x14743064033800e 0x1060ac84de807b 0x3d2029c0850155 0x1ae435d405b89d2) (w 0xfcc022806a80bb 0x19e04d88b6808b 0x5541d5842b00a5 0x5a410d826680a7)))) (q (q (q (w 0x164a034c2370d72 0x1b7440d84090a3a 0x1b5c371811f0a76 0x194c0c1818f0006) (w 0x15bc363803f0c22 0x1ae051800b02d2 0x1b8c1c080fb0db9 0x1be403582b30006)) (q (w 0x15bc363803f0c1e 0x1ae051800b02d2 0x15b43a7803d0db9 0x1b742fd86ba80df) (w 0xc37140738d8a 0x2f408385d480f7 0xc342d683990a9a 0x119c0b086d703ee))) (q (q (w 0x22bc05b85cb0062 0x46c0b9802d036e 0x16fc30286f907da 0xdfc308860f0d9a) (w 0x85c0b4809b00ce 0x183409e806f09c2 0x129c00180270daa 0x1ec14580370dba)) (q (w 0x1b8c1bf86cc8063 0x13d41ad806d00cf 0xc30680310f96 0x9c14586d5006e) (w 0x1d3c05180688063 0xde25086c50daa 0x972034c4f50859 0xa4413b406d8ae6)))))) (q (q (q (q (q (w 0x2162b784c680df 0xb02049c23d0365 0xfcc23d409d87e6 0x2ae2be81fc814b) (w 0x22a058c56f0a7d 0x15f402a408b8ae2 0x2de11c821480ab 0x1fa006c3e10019)) (q (w 0x15b4436407f8172 0x62a580008173 0x168a007c3e1001d 0x1e2048c59f0122) (w 0x109419840798712 0xb741c5859f05fe 0x2f61f187d08177 0x172a06bc4230121))) (q (q (w 0x21a06cc1710ece 0xdd40ad4087873a 0xd1c193834e81b7 0x3be28a835a81c7) (w 0x2e2078c3670b41 0x38a05cc5bd0ce2 0xedc19140e38fd6 0x219c0a7811881e7)) (q (w 0x8b417e4005800a 0xb9c3c4833081eb 0xe2c02082fe81ef 0x1294366404186ce) (w 0x1cc207dc6e30dba 0x52c42740ff8852 0x15bc00687f08207 0xe542ed400d813e)))) (q (q (q (w 0x4162808788813f 0x137a05dc3670175 0x129c37141078716 0x5942d141098dba) (w 0x45621287890882 0x36440a853d0b75 0x13ac11b80550316 0x9c2b586e30d8a)) (q (w 0x13b430286090c2a 0x6dc30886530146 0x183c2df821701a2 0xd206cc1710f8a) (w 0x66418585f90b9a 0x20540b085cb03ee 0x1b8c0ea84eb115e 0x3440db80d904b2))) (q (q (w 0x1814013856b042e 0x16fc37c86d709da 0x28c00181090c1e 0x5c43e286110ca6) (w 0x1f1201ac6cb0dba 0xd436a40d182e2 0x1e241c586f0806b 0x160c366811501d2)) (q (w 0x183c37c817107d6 0x1cc1fd40d981a2 0xad41088061019a 0xfac2c187890b46) (w 0x109404e86dd02e2 0x1124082847c80e7 0x33c3fc83fb0652 0x1ca04ec3eb084a))))) (q (q (q (q (w 0x36404e86e3043e 0x34408486090cf2 0x1b2c36e80190006 0x1b2c14486d5006a) (w 0x1843788264806b 0xfcc1ca838b0bb6 0x9c01a86ac80e7 0x44a01ac6cb0daa)) (q (w 0x184c2d0824d056a 0x172c1ad867709a6 0xef4180874b0aba 0x18ac20b83ef0776) (w 0x129c05c860303e2 0x87c30684e102e2 0x61c09a81ea813b 0x16fc37c81b703aa))) (q (q (w 0x2a434585330c1e 0x6040eb809d011e 0x180c159813d115e 0x1b430684e10172) (w 0xd42b98171077e 0x87c36e84a70a32 0x1b2c144807b0d96 0x23e01886ac806b)) (q (w 0xd635d86cb006a 0x196204ec13107e1 0x1ca054c65f01aa 0xd9c2d185a10852) (w 0x54406085b2819b 0xad4130826303ee 0x1b34027804d019a 0x1540f781f10702)))) (q (q (q (w 0x183c30a86050df2 0x1b7c06282370c12 0x9c356817704fa 0x15f410e86dd09d6) (w 0x1cc0a0809c809b 0x1561b380cd0b3e 0xc371804d0dad 0x1b540d8800b0d8a)) (q (w 0xe2a026c0350d96 0x1e2408a86f10dbe 0x1b14026858307d6 0x1b8c0d886dd0016) (w 0x1b5401386ad0006 0x382013c0350d96 0xbfc27f839506d6 0xeec053819f0176))) (q (q (w 0x7423485610602 0xc36e833101f6 0x45401a860d09c2 0x9c20b83ef06ce) (w 0x118c16d8072803b 0x130c1a280cd0012 0xd9c37c82b3003a 0x5dc06286df0c1e)) (q (w 0x1b8c1df84170dba 0x9c03686cb0006 0x25c365808f006a 0x1b5a00ec0350362) (w 0x9e05980bf010e 0xad416486e70d29 0xd6c1c48414806b 0x10a4211870b00c2)))))))) (q (q (q (q (q (q (q (w 0x16842d183950716 0x42026c3ed06ce 0x180c151805103ba 0x5b405c84870c42) (w 0x91444c401189d6 0x1b6065806f035a 0x1cc417e82950d59 0x10e14a804280df)) (q (w 0x152c15f807d08d5 0xf3c017833b0672 0xf8c05e80ab0796 0x1dd2017c57d017e) (w 0x1ce17c82f70286 0x65c041810d080d 0x4203ec40f073e 0x1b8c3628109047e))) (q (q (w 0xad413d80030d76 0xb24363875700c6 0x13fa041c6dd003a 0x6a436a40878a82) (w 0x1841c2844707de 0x10a4211839506b6 0x168c2d086cd0de2 0x1e6c1b380cd07b2)) (q (w 0x1b1410d84eb046e 0xc36e86bb0dc6 0x13fa047c01d0292 0x82a04bc2a106e6) (w 0x574155810f000e 0x1e0ab80970ab2 0x23a04bc4d309fd 0x20e14d827b0106)))) (q (q (q (w 0x25e2ca8373012d 0x1ae36a806b0d99 0xc14382af01c6 0x10c421782cf0b8e) (w 0x1bc204ec01d0112 0x74167809d07b2 0x64054876e813b 0x1b5c36a87650212)) (q (w 0x2cc3a386dd0d76 0xf740128009011a 0x18417d844700e2 0x10741ca80330e16) (w 0x44404d80ad0302 0x138404b85570ab2 0x13fc1bb836f06d6 0x1c04e859909a6))) (q (q (w 0x171c04484290006 0xefc167818f0e7e 0x1b1c02c801d0d5a 0xc36e80070136) (w 0x10a4167873f031e 0x1e356801d0112 0x82012c4170139 0x182430880b50ca6)) (q (w 0x16c10d84eb07c2 0x1aec37186d70daa 0xce36e87470043 0xfb402cc0670d75) (w 0x134c27f836b088e 0x1b1c01280330c1a 0x1ab400382b105e6 0xb3c148873f0b8e))))) (q (q (q (q (w 0x1e001801d0106 0x1b5c362800d0da9 0x1bc4075838a801b 0x26c0068789004b) (w 0x1b8c36e84090d8e 0xa54356828f0006 0x741648007077e 0x1b141e386d4801b)) (q (w 0x134c04340338dae 0xcc21287890886 0xad4178800d0b32 0xa54356828f0006) (w 0x3600e8007077e 0x5dc2fb80650efd 0x1b1436a80bf07c2 0x1b7414f809b0dae))) (q (q (w 0x1ab4147827b05c6 0x1c1df8747052a 0x16e00e800d0b8e 0x1b1436a801f001d) (w 0x16c363801f8dae 0xefc3a3800d0b8e 0xa3c0d8827b0dba 0x7400382950d5a)) (q (w 0x9ec3a3801e801b 0x1b1c14a86ad051e 0xac436e80070362 0x7400682eb0b8e) (w 0x1b3420e802e803f 0x6142f686f90b46 0x18443078367009a 0x7b405b85f70c12)))) (q (q (q (w 0x1b14013856d0136 0x7c017c5c70dae 0x3415882eb0d8e 0x1b8c14a828f0d5a) (w 0x7436e827b000e 0x136400840078006 0x1b1c35d86e30212 0xb3c15a80030dba)) (q (w 0x74164875700c6 0x3600e82cf00ba 0x16942d084330ec1 0x34008c2f900e6) (w 0x23a00fc007003a 0x82026c00d00ba 0x171c15886c70006 0x1ab436e856d001a))) (q (q (w 0x8600e801f009a 0x22ac010802f0dc5 0x1b1c001804d0d5a 0x1b7400e801f0562) (w 0xe540784021801a 0x28c01284ce805f 0x1cfc36386d500d6 0x111a026c0030dc6)) (q (w 0x1dc02683ef082e 0x524404820500c2 0x13604484290e7e 0x16e13887b104dd) (w 0x1aec06981090fe5 0x61c107801b0426 0x134356809b00b6 0xc2b681770472)))))) (q (q (q (q (q (w 0x7c15886c7000e 0x161400685c70dba 0x8404484290e7e 0x1d5c008400d803a) (w 0x109442e40118206 0x1541f882010852 0x183c37c83810d9a 0x1b8c051803f01d6)) (q (w 0x6e0bb856d0006 0x109403780430ead 0xfbc20b84410852 0x52400b801b0daa) (w 0x1b7435680950d8e 0x6e00e800d000e 0x5ac012862d0d99 0x22b436a84250f12))) (q (q (w 0x1b1c00186e30066 0x4415a809b0562 0x168c0758366803f 0x7c17e87310852) (w 0xac436380030dc6 0x202200fc0110136 0x1b72010c08901fe 0x34010801b003e)) (q (w 0x1e9a00fc01d000e 0x22b436280270ada 0x3401086dd056a 0x7400f801b000e) (w 0x168c23683668043 0x1cc411084290b4a 0x7c306802105fa 0x340038003003a)))) (q (q (q (w 0x1b7404d80ea803f 0x7c38582ef005e 0x4400d82b10d8e 0xc003800d0dc6) (w 0x160c36b4007803a 0x3d40368060801b 0xa44167858503ea 0x6e11282fc8023)) (q (w 0x76092867d049d 0x1d5a00fc2950d75 0x242010c2b50502 0xe2c17a402587fe) (w 0x1b5a017c36705ba 0x17c17e4033806a 0x10e06080ec806b 0x1a026c45f000d))) (q (q (w 0x12f400340558aea 0x17618a800680b7 0x1a02fc571000d 0x11d4003406188aa) (w 0x19e239800680cb 0x1a036c4fd000d 0x5ec003406f8632 0x1ce27a800680e3)) (q (w 0x1a03bc78b000d 0x1340fd40838a3a 0x21e38d8006809b 0x1a044c77b000d) (w 0x175c00340398072 0x23e3838006811b 0x1a04ac1c7000d 0x8f4003403b8076))))) (q (q (q (q (w 0x2761dc8006812f 0x1a053c317000d 0x22c00340a987a6 0x2ae1e480068117) (w 0x1a056c2c5000d 0xd2c00340b3889a 0x2e60be8006816f 0x1a05ec1b9000d)) (q (w 0x143400340938126 0x8e0118006817f 0x1a025c04b000d 0x21cc00340c5910a) (w 0x1a603480068197 0x1a01ec03d000d 0xc43654005800a 0x41c1ad40078d5a))) (q (q (w 0x8a018c0ad0f32 0x20c1cf878f00a6 0x14e02e80bf013a 0xe7c1d080830155) (w 0x2b405b807700aa 0xa84080803080bb 0xd9c02a80ad0156 0x2012018c0b70116)) (q (w 0x8c04184230d1a 0x2dc03b805d0062 0x1c001805300b2 0xc605683670d5a) (w 0xb9a029c18f0105 0x17605682e9105a 0x1de211840f0881 0x152402580390011)))) (q (q (q (w 0xba01cc055073e 0x2ca025c0bb014e 0x36c02e409d8346 0x1dc01e405d85d2) (w 0x176056805c8157 0x10605680730081 0x108c01c814100f9 0xfbc1b3803d00ee)) (q (w 0xc60188055015a 0xe61b383950139 0x29c19783a300b9 0x2b417280f680ab) (w 0x24c077405d86ce 0x25c02e8387012a 0x204057405d85ca 0x1f6038808680ef))) (q (q (w 0x2062d183d90239 0x11c03c408786ce 0x8a023c0b900ae 0xec00483a7119e) (w 0x1044211859705d6 0x1f4047807306b6 0xb4c3ab8731008e 0xe4045870b010e)) (q (w 0x17c01880ad016e 0x1b4399400986ce 0x564034403980be 0x167a017c38b005e) (w 0x10442118441013e 0xe94017403b86ce 0x168a020c0410096 0x185421180550066))))))) (q (q (q (q (q (q (w 0x10402c860906b6 0x1c04c80090162 0x1b1401886d50d5a 0xe402f805d06ce) (w 0x1c40bc80688067 0x1654054838b005e 0x33401d808306b6 0xe402f80a707e6)) (q (w 0x1e8425584c0805f 0x1aec363827f0436 0x1b8c36280090592 0x1b34018874f00ba) (w 0x164c27085a3005e 0x110c1bc850100be 0xd9c2cf83950bb6 0x2620884230066))) (q (q (w 0x147c0c3849705d1 0x183c30a85e104c2 0x87413e80850c12 0x110c1bc80090d96) (w 0x14041ca83310bb6 0x167c1f584e1056a 0x108c01d85930b46 0xc436a80ad0822)) (q (w 0x17c02e86e306ce 0xbc36282370032 0x2dc02040098066 0x24041835b011e) (w 0xc40568033005e 0x1f72004c03900be 0xe9c041402f83ce 0x91c0bf80230152)))) (q (q (q (w 0x20a011c05f0666 0x17c2ca80cb0822 0x20d40e780de8067 0x19c208806f0d2e) (w 0xc405680a90b26 0x8c053805f0666 0x14c004800b0362 0x1bcc01940238012)) (q (w 0x240118007019a 0xe416b80808047 0xccc018802300d6 0x134c04740098012) (w 0xc6030835a8047 0xa4400b801b0021 0x1da008c009059e 0xa540248201000a))) (q (q (w 0x145c3ab400580b6 0x1b5c1f484250b8e 0x2643628037001e 0x1b8c356874f066e) (w 0x1b1c00a86d50006 0x3e00480330562 0x174c06e85d90b5d 0x138405a401b809a)) (q (w 0x20ac204840b0b26 0x144000857b0036 0x494014802d0376 0x170c32985bf0c0a) (w 0x16f40c681890cf2 0x3f430486110c1e 0x5a4250821b116e 0x8e4007800b051a))))) (q (q (q (q (w 0xcc36a82b10d8e 0xcdc3a7809b0dc6 0x54356800300be 0xd6401240018012) (w 0x3e20086670012 0x1200dc13f0069 0x40a483f3002a 0x1bc05740058012)) (q (w 0x8c412f80450a52 0x202400d8205033a 0xc16785850e7e 0x5c0a483f3002a) (w 0x405282af0522 0xdc35d40018012 0xc3718015000a 0xfa000c0010012))) (q (q (w 0x3c041400582ea 0xac416482a10b2e 0x284002400f80be 0x127c2428698800b) (w 0x23200ac0090656 0x24406487ed01e6 0x160c1f580f900ea 0xe412983e7084a)) (q (w 0xfbc055401b8012 0xc40118360804b 0x17c01c80250e7e 0x2024008818f0002) (w 0x8e00481490522 0xc0c1e781850b6d 0x107c0ba802b009e 0x741fb85af06a6)))) (q (q (q (w 0x1834363808300fe 0x16e42e98669001e 0x64412881390276 0xcac1f1854f0326) (w 0x94c1f380270dae 0x1ec24f85190032 0x8dc04c80010d9a 0x24356809b0d8a)) (q (w 0x840ba8012804f 0x45c30a86d70b8e 0x1b5405886090c22 0x26411b809b004e) (w 0x1ab400086cd0d8a 0xdfc00540138012 0x1b34356807b0026 0xbc42d40138002))) (q (q (w 0x9e0a480248043 0x171c0a982d10035 0x524000842507d6 0xdc00f86bb0a32) (w 0x24009807b004e 0x61407280208037 0x1914304840b081a 0x28c11b80190162)) (q (w 0x14021401f8726 0x195422880630c26 0x169413484810eae 0x1414061825b083a) (w 0x543ee81ab0a02 0xe4c05181850cf2 0x127c00c801d003e 0x56004832b07be)))))) (q (q (q (q (w 0x30401085d10cb1 0x16d42bd86eb0cca 0x14ec1af81630816 0x18243268255000a) (w 0x3c363801d002a 0x1b5c195839307be 0x1b543a780a30036 0x1ec28c849f004e)) (q (w 0x436686c5046e 0x1600480130032 0x5c00882270045 0x40098149000a) (w 0xd6406b40018012 0x436540058012 0x1e0008006801f 0x9421181470179))) (q (q (w 0x1c20b8003007a 0xe01e8039073e 0x4e05180118daa 0x2200ac49f0011) (w 0x94c00440178656 0x7600183a88037 0x42010c3b30021 0x31c003402387be)) (q (w 0x9e0678006804b 0x1d3a014c3930021 0x22cc00440038006 0xb63e280108057) (w 0x1a017c24f0011 0xa0c004403587e6 0xde04280108013 0x1a01dc3eb000d)))) (q (q (q (w 0x415940078bb6 0x4600f80108003 0x42c31e80c50335 0x110420380b9000e) (w 0x14211855b0aba 0xd402f85930106 0xa40068566800f 0x314010824b0722)) (q (w 0x18404480650602 0x1c20486f10b22 0xcc28c805f00b6 0xc03d80090d76) (w 0xdc30886530026 0x42003c00f0d8a 0x640118017005e 0xdc304867904fa))) (q (q (w 0x1c36680150d8a 0x171a004c00f00f6 0x1b5c01d842501ce 0x4c003801b0012) (w 0x3c362827d0006 0x159a001c0330002 0x940028031003a 0xb5c1218279004e)) (q (w 0xac0c385190b0a 0xb430785bf00f6 0xc00581690512 0x4007803900be) (w 0x66 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h48 h60 h62 h63 h90 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u30 := (R u26 (R u22 (R u14 Z1517 14) 22) 26)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have good : Claims4 f s2486800 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1161 71),(R u101 Z2311 101),Z3525⟩,⟨(R u65 Z415 65),(R u26 Z1397 26),Z2618,Z3791⟩,⟨Z599,Z1712,Z2806,Z599⟩,⟨(R (R Z912 u86 86) u90 90),Z2049,(R u127 (R u121 Z3036 121) 127),(R (R Z912 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1213,(R u112 Z2409 112),Z3593⟩,⟨(R u26 (R u14 Z457 14) 26),(R Z1468 u30 30),Z2654,Z3889⟩,⟨(R u7 Z723 7),(R Z1759 u97 97),Z2885,(R u7 Z723 7)⟩,⟨Z948,(R u121 Z2100 121),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z948⟩⟩,⟨⟨Z183,(R u57 Z1254 57),(R (R u112 Z2484 112) u128 128),Z3665⟩,⟨Z509,(R Z1577 u63 63),(R Z2694 u124 124),Z4038⟩,⟨(R u112 Z791 112),Z1845,(R u57 Z2921 57),(R u112 Z791 112)⟩,⟨Z1000,Z2168,Z3336,Z1000⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1363,Z2559,Z3733⟩,⟨Z567,Z1600,Z2753,(R (R Z4159 u60 60) u124 124)⟩,⟨Z868,(R u37 Z1911 37),(R u121 Z2942 121),Z868⟩,⟨(R Z1049 u5 5),Z2227,Z3408,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1169 71),Z2329,Z3563⟩,⟨(R u65 Z430 65),(R u26 Z1405 26),Z2630,Z3828⟩,⟨(R u14 Z609 14),Z1729,Z2833,(R u14 Z609 14)⟩,⟨Z921,(R u112 Z2055 112),(R u121 Z3040 121),Z921⟩⟩,⟨⟨Z155,Z1226,(R u127 (R u112 Z2418 112) 127),Z3615⟩,⟨Z481,Z1476,Z2663,Z3951⟩,⟨(R u71 Z740 71),Z1765,(R Z2906 u128 128),(R u71 Z740 71)⟩,⟨Z961,(R Z2112 u97 97),(R (R (R (R Z3285 u48 48) u60 60) u62 62) u63 63),Z961⟩⟩,⟨⟨Z187,(R u121 Z1279 121),(R u57 Z2490 57),Z3694⟩,⟨Z523,(R u127 Z1583 127),(R Z2699 u124 124),Z4073⟩,⟨(R u112 Z803 112),Z1866,(R u57 Z2925 57),(R u112 Z803 112)⟩,⟨Z1005,Z2192,Z3351,Z1005⟩⟩,⟨⟨(R u7 Z341 7),Z1378,Z2564,Z3757⟩,⟨Z574,(R Z1632 u30 30),Z2765,Z574⟩,⟨(R u26 (R u22 Z875 22) 26),(R u101 Z1933 101),Z2946,(R u26 (R u22 Z875 22) 26)⟩,⟨(R (R Z1073 u69 69) u86 86),(R u112 Z2254 112),Z3433,(R (R Z1073 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1175 71),(R u126 (R u112 Z2358 112) 126),Z3569⟩,⟨(R u14 Z441 14),Z1426,Z2642,Z3853⟩,⟨(R (R Z649 u69 69) u78 78),Z1749,(R u127 Z2843 127),(R (R Z649 u69 69) u78 78)⟩,⟨Z932,Z2064,(R u126 Z3204 126),Z932⟩⟩,⟨⟨Z161,(R Z1231 u86 86),(R u112 Z2463 112),Z3635⟩,⟨(R (R Z492 u78 78) u90 90),(R u126 Z1530 126),Z2677,Z3984⟩,⟨(R u71 Z748 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2911 u128 128),(R u71 Z748 71)⟩,⟨Z970,Z2141,Z3321,Z970⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R u26 Z1311 26) u30 30),(R u57 Z2503 57),Z3712⟩,⟨Z535,(R u127 Z1588 127),Z2722,Z4134⟩,⟨(R u1 Z823 1),Z1870,(R u57 Z2929 57),(R u1 Z823 1)⟩,⟨Z1020,Z2217,Z3382,Z1020⟩⟩,⟨⟨(R u71 Z366 71),Z1389,Z2579,Z3778⟩,⟨Z590,Z1638,Z2780,Z590⟩,⟨(R u26 Z879 26),(R u101 Z1938 101),(R u126 (R u121 Z2977 121) 126),(R u26 Z879 26)⟩,⟨(R (R u22 Z1102 22) u30 30),Z2264,Z3452,(R (R u22 Z1102 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u22 Z1194 22),(R u126 (R u112 Z2369 112) 126),Z3577⟩,⟨(R u14 Z451 14),(R (R Z1443 u90 90) u124 124),Z2648,Z3868⟩,⟨(R (R u14 Z675 14) u30 30),Z1754,Z2859,(R (R u14 Z675 14) u30 30)⟩,⟨(R Z943 u3 3),(R u57 Z2076 57),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z943 u3 3)⟩⟩,⟨⟨Z178,(R u57 (R u26 Z1242 26) 57),(R u112 Z2472 112),Z3653⟩,⟨Z497,Z1558,Z2685,Z3995⟩,⟨(R u14 Z759 14),Z1822,(R u57 Z2917 57),(R u14 Z759 14)⟩,⟨Z994,Z2164,Z3328,Z994⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1341,(R u121 Z2525 121),Z3718⟩,⟨(R Z545 u67 67),(R u127 Z1594 127),(R u101 Z2738 101),Z4153⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u121 Z2934 121),(R u65 Z849 65)⟩,⟨(R u22 Z1025 22),Z2221,Z3388,(R u22 Z1025 22)⟩⟩,⟨⟨Z386,Z1393,Z2592,Z3784⟩,⟨Z595,(R Z1655 u128 128),Z2791,Z595⟩,⟨(R u26 Z884 26),Z2011,(R u57 Z3013 57),(R u26 Z884 26)⟩,⟨(R u7 Z1146 7),(R u37 Z2278 37),Z3505,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1163 71),(R u101 Z2317 101),Z3530⟩,⟨(R u65 Z418 65),Z1399,Z2619,Z3805⟩,⟨(R u14 Z602 14),Z1725,Z2807,(R u14 Z602 14)⟩,⟨(R (R Z915 u86 86) u90 90),(R u112 Z2051 112),(R u127 (R u121 Z3037 121) 127),(R (R Z915 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z71 65),Z1215,(R u127 (R u112 Z2411 112) 127),Z3610⟩,⟨(R u26 (R u14 Z459 14) 26),(R Z1469 u30 30),Z2657,Z3890⟩,⟨(R u71 Z733 71),(R Z1760 u97 97),Z2886,(R u71 Z733 71)⟩,⟨Z950,(R u121 Z2102 121),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z950⟩⟩,⟨⟨Z184,(R u121 Z1274 121),(R (R u112 Z2485 112) u128 128),Z3666⟩,⟨Z512,Z1580,(R Z2695 u124 124),Z4041⟩,⟨(R u112 Z794 112),Z1849,(R u57 Z2922 57),(R u112 Z794 112)⟩,⟨Z1001,Z2169,Z3337,Z1001⟩⟩,⟨⟨Z334,Z1364,Z2560,Z3752⟩,⟨Z569,Z1606,Z2754,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u26 (R u22 Z869 22) 26),(R u37 Z1912 37),(R u121 Z2943 121),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1060,Z2232,Z3410,Z1060⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1171 71),(R u14 Z2336 14),Z3564⟩,⟨(R u65 Z431 65),(R u26 Z1406 26),Z2632,Z3829⟩,⟨Z644,Z1732,(R u127 Z2834 127),Z644⟩,⟨Z922,Z2056,(R u121 Z3041 121),Z922⟩⟩,⟨⟨Z156,Z1227,(R u127 Z2420 127),Z3616⟩,⟨(R (R Z487 u78 78) u90 90),(R Z1495 u125 125),Z2666,Z3954⟩,⟨(R u71 Z742 71),Z1773,(R Z2907 u128 128),(R u71 Z742 71)⟩,⟨(R Z964 u67 67),Z2117,(R (R (R Z3288 u48 48) u62 62) u63 63),(R Z964 u67 67)⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1280 121),(R u57 Z2493 57),Z3696⟩,⟨Z525,Z1584,Z2700,(R (R Z4076 u60 60) u124 124)⟩,⟨(R u112 Z804 112),Z1867,(R u57 Z2926 57),(R u112 Z804 112)⟩,⟨Z1009,Z2193,Z3353,Z1009⟩⟩,⟨⟨(R u71 Z363 71),Z1379,Z2565,Z3763⟩,⟨Z576,Z1633,(R u22 Z2766 22),Z576⟩,⟨(R u22 Z876 22),(R u101 Z1934 101),(R u57 Z2954 57),(R u22 Z876 22)⟩,⟨(R u22 Z1079 22),(R u112 Z2256 112),Z3434,(R u22 Z1079 22)⟩⟩⟩,⟨⟨⟨Z61,Z1182,(R u126 Z2361 126),Z3570⟩,⟨(R u26 Z443 26),Z1428,Z2644,Z3854⟩,⟨(R u14 Z663 14),Z1751,(R u127 Z2847 127),(R u14 Z663 14)⟩,⟨Z935,(R u57 Z2067 57),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z935⟩⟩,⟨⟨(R Z162 u3 3),(R Z1232 u86 86),(R u112 Z2465 112),Z3641⟩,⟨Z493,(R (R (R Z1547 u78 78) u86 86) u90 90),Z2679,Z3990⟩,⟨(R u71 Z749 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2914 57),(R u71 Z749 71)⟩,⟨Z973,Z2142,Z3322,Z973⟩⟩,⟨⟨Z286,(R u26 Z1312 26),(R u121 Z2516 121),Z3713⟩,⟨Z538,(R u127 Z1589 127),(R u101 Z2729 101),Z4135⟩,⟨(R u65 Z840 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2930 121),(R u65 Z840 65)⟩,⟨Z1021,Z2218,Z3384,Z1021⟩⟩,⟨⟨(R u71 Z368 71),Z1390,Z2588,Z3780⟩,⟨Z591,Z1644,(R u126 Z2781 126),Z591⟩,⟨Z880,(R u101 Z1939 101),(R u126 (R u121 Z2978 121) 126),Z880⟩,⟨Z1129,(R u112 Z2267 112),Z3456,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u22 Z1195 22),(R u126 Z2372 126),Z3579⟩,⟨(R u26 (R u14 Z452 14) 26),(R (R Z1444 u90 90) u124 124),Z2650,Z3875⟩,⟨(R u7 Z713 7),Z1756,Z2862,(R u7 Z713 7)⟩,⟨Z944,(R u57 Z2080 57),(R u127 Z3255 127),Z944⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1244 26) 57),(R u112 Z2474 112),Z3656⟩,⟨Z499,Z1559,Z2686,(R (R Z3996 u60 60) u124 124)⟩,⟨(R u14 Z769 14),Z1828,(R u57 Z2918 57),(R u14 Z769 14)⟩,⟨Z996,Z2165,Z3329,Z996⟩⟩,⟨⟨(R u71 Z320 71),Z1349,(R u121 Z2529 121),Z3721⟩,⟨Z546,(R u127 Z1595 127),(R u101 Z2742 101),Z4154⟩,⟨(R u65 Z851 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2936 121),(R u65 Z851 65)⟩,⟨(R u22 Z1028 22),Z2222,Z3390,(R u22 Z1028 22)⟩⟩,⟨⟨(R u1 Z389 1),Z1394,Z2594,Z3786⟩,⟨Z596,(R Z1656 u128 128),(R u126 Z2793 126),Z596⟩,⟨Z894,(R (R Z2033 u39 39) u48 48),(R u57 Z3014 57),Z894⟩,⟨(R u7 Z1148 7),(R u37 Z2285 37),Z3508,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),(R u101 Z2320 101),Z3531⟩,⟨(R u65 Z421 65),Z1400,Z2626,Z3823⟩,⟨(R u14 Z605 14),Z1726,Z2813,(R u14 Z605 14)⟩,⟨(R (R Z916 u86 86) u90 90),(R u112 Z2052 112),(R u127 (R u121 Z3038 121) 127),(R (R Z916 u86 86) u90 90)⟩⟩,⟨⟨Z87,Z1217,(R u127 (R u112 Z2414 112) 127),Z3613⟩,⟨(R u26 Z460 26),(R Z1470 u30 30),Z2659,Z3940⟩,⟨(R u71 Z736 71),(R Z1761 u97 97),Z2888,(R u71 Z736 71)⟩,⟨Z952,(R u121 Z2106 121),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z952⟩⟩,⟨⟨Z185,(R u121 Z1276 121),(R (R u112 Z2486 112) u128 128),Z3670⟩,⟨(R Z519 u3 3),Z1581,(R Z2697 u124 124),(R (R Z4047 u60 60) u124 124)⟩,⟨Z801,Z1857,(R u57 Z2923 57),Z801⟩,⟨Z1003,Z2170,Z3339,Z1003⟩⟩,⟨⟨(R u7 Z339 7),Z1365,Z2562,Z3754⟩,⟨Z570,(R Z1627 u30 30),(R u22 Z2757 22),Z570⟩,⟨(R u22 Z871 22),(R u37 Z1913 37),(R u121 Z2944 121),(R u22 Z871 22)⟩,⟨(R (R Z1070 u69 69) u86 86),Z2238,Z3427,(R (R Z1070 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),(R u14 Z2347 14),Z3566⟩,⟨Z436,(R u26 Z1408 26),Z2639,Z3830⟩,⟨(R (R Z646 u69 69) u78 78),(R Z1734 u33 33),(R u127 Z2837 127),(R (R Z646 u69 69) u78 78)⟩,⟨Z924,(R u112 Z2057 112),(R u57 Z3123 57),Z924⟩⟩,⟨⟨Z158,Z1228,(R u127 Z2427 127),Z3620⟩,⟨(R (R Z489 u78 78) u90 90),(R Z1496 u125 125),Z2674,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u71 Z745 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2909 u128 128),(R u71 Z745 71)⟩,⟨(R Z966 u67 67),Z2138,Z3317,(R Z966 u67 67)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R u26 Z1309 26) u30 30),(R u57 Z2497 57),Z3707⟩,⟨Z526,Z1585,(R u37 Z2703 37),(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z805 u78 78),Z1868,(R u57 Z2927 57),(R Z805 u78 78)⟩,⟨Z1017,Z2194,Z3357,Z1017⟩⟩,⟨⟨(R u71 Z364 71),Z1381,Z2566,Z3775⟩,⟨Z577,Z1634,(R u22 Z2769 22),Z577⟩,⟨(R u22 Z877 22),(R u101 Z1936 101),(R u57 (R u26 Z2955 26) 57),(R u22 Z877 22)⟩,⟨(R (R u22 Z1097 22) u30 30),(R u112 Z2260 112),Z3437,(R (R u22 Z1097 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1191,(R u112 Z2366 112),Z3572⟩,⟨Z444,Z1437,Z2646,Z3861⟩,⟨(R u14 Z667 14),Z1752,(R u127 Z2850 127),(R u14 Z667 14)⟩,⟨(R Z938 u3 3),(R u57 Z2070 57),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z938 u3 3)⟩⟩,⟨⟨(R Z163 u3 3),Z1235,(R u112 Z2466 112),Z3651⟩,⟨Z494,Z1553,Z2680,Z3993⟩,⟨(R u71 Z751 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2915 57),(R u71 Z751 71)⟩,⟨Z976,Z2152,Z3324,Z976⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R u26 Z1313 26) u30 30),(R u121 Z2519 121),Z3715⟩,⟨(R Z540 u67 67),Z1591,(R u101 Z2732 101),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),(R u121 Z2932 121),(R u65 Z845 65)⟩,⟨Z1022,Z2219,Z3385,Z1022⟩⟩,⟨⟨(R u71 Z369 71),Z1391,Z2589,Z3782⟩,⟨Z593,Z1646,(R u126 Z2784 126),Z593⟩,⟨(R u26 (R u22 Z881 22) 26),(R u101 Z1940 101),(R u121 Z2980 121),(R u26 (R u22 Z881 22) 26)⟩,⟨(R u7 Z1132 7),(R Z2273 u124 124),Z3498,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u22 Z1197 22),Z2382,Z3589⟩,⟨(R u14 Z453 14),(R (R Z1446 u90 90) u124 124),Z2651,Z3881⟩,⟨(R u7 Z716 7),Z1757,Z2881,(R u7 Z716 7)⟩,⟨Z945,(R u121 Z2093 121),(R u127 Z3257 127),Z945⟩⟩,⟨⟨Z181,(R u57 (R u26 Z1245 26) 57),(R u112 Z2479 112),Z3658⟩,⟨Z500,Z1564,Z2689,Z4034⟩,⟨(R u14 Z770 14),Z1839,(R u57 Z2919 57),(R u14 Z770 14)⟩,⟨Z997,Z2166,Z3333,Z997⟩⟩,⟨⟨(R u71 Z321 71),Z1358,(R u121 Z2532 121),Z3722⟩,⟨Z555,(R u127 Z1597 127),(R u101 Z2745 101),(R (R Z4155 u60 60) u124 124)⟩,⟨Z859,Z1905,(R u121 Z2937 121),Z859⟩,⟨(R u22 Z1032 22),Z2223,Z3401,(R u22 Z1032 22)⟩⟩,⟨⟨(R u1 Z398 1),(R u26 Z1395 26),Z2615,Z3787⟩,⟨Z597,(R Z1657 u128 128),(R u126 Z2796 126),Z597⟩,⟨Z906,(R (R Z2035 u39 39) u48 48),(R u57 Z3015 57),Z906⟩,⟨(R u7 Z1149 7),Z2299,Z3509,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),(R Z2325 u125 125),Z3534⟩,⟨(R u65 Z424 65),Z1402,Z2627,Z3825⟩,⟨(R u14 Z606 14),Z1727,(R (R Z2830 u39 39) u63 63),(R u14 Z606 14)⟩,⟨Z917,(R u112 Z2054 112),(R u121 Z3039 121),Z917⟩⟩,⟨⟨Z141,Z1225,(R u112 Z2415 112),Z3614⟩,⟨Z470,Z1475,Z2660,Z3943⟩,⟨(R u71 Z739 71),(R Z1763 u97 97),Z2892,(R u71 Z739 71)⟩,⟨Z958,(R u121 Z2109 121),(R u127 (R Z3263 u125 125) 127),Z958⟩⟩,⟨⟨Z186,(R u121 Z1277 121),(R (R u112 Z2487 112) u128 128),Z3689⟩,⟨Z522,Z1582,(R Z2698 u124 124),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u112 Z802 112),Z1865,(R u57 Z2924 57),(R u112 Z802 112)⟩,⟨Z1004,Z2191,Z3341,Z1004⟩⟩,⟨⟨(R u7 Z340 7),Z1366,Z2563,Z3756⟩,⟨Z572,(R Z1629 u30 30),(R u22 Z2760 22),Z572⟩,⟨(R u26 Z873 26),(R u101 Z1932 101),(R (R u121 Z2945 121) u125 125),(R u26 Z873 26)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u112 Z2250 112),Z3432,(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1174 71),(R u112 Z2356 112),Z3568⟩,⟨Z440,Z1425,Z2641,Z3833⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1735 u33 33),(R u127 Z2841 127),(R (R Z647 u69 69) u78 78)⟩,⟨Z926,(R Z2060 u103 103),(R u57 Z3124 57),Z926⟩⟩,⟨⟨Z159,(R Z1229 u86 86),(R u112 Z2462 112),Z3632⟩,⟨(R (R Z491 u78 78) u90 90),(R Z1499 u125 125),Z2676,Z3982⟩,⟨(R u71 Z746 71),Z1799,(R Z2910 u128 128),(R u71 Z746 71)⟩,⟨(R Z969 u67 67),Z2140,Z3319,(R Z969 u67 67)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R (R u26 Z1310 26) u30 30),(R u57 Z2499 57),Z3708⟩,⟨Z529,(R u127 Z1586 127),(R u37 Z2710 37),Z4132⟩,⟨(R u1 Z814 1),Z1869,(R u57 Z2928 57),(R u1 Z814 1)⟩,⟨Z1018,Z2195,Z3359,Z1018⟩⟩,⟨⟨(R u71 Z365 71),Z1388,Z2567,Z3776⟩,⟨Z583,Z1635,(R u22 Z2772 22),Z583⟩,⟨(R u26 Z878 26),(R u101 Z1937 101),(R u57 (R u26 Z2956 26) 57),(R u26 Z878 26)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u112 Z2262 112),Z3439,(R (R u22 Z1098 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u22 Z1193 22),(R u126 (R u112 Z2367 112) 126),Z3574⟩,⟨(R u26 (R u14 Z446 14) 26),(R (R Z1442 u90 90) u124 124),Z2647,Z3866⟩,⟨(R (R u14 Z673 14) u30 30),Z1753,(R Z2855 u103 103),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z940 u3 3),(R u57 Z2074 57),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z940 u3 3)⟩⟩,⟨⟨(R Z164 u3 3),(R u57 (R u26 Z1239 26) 57),(R u112 Z2468 112),Z3652⟩,⟨Z496,Z1554,Z2683,Z3994⟩,⟨Z758,Z1818,(R u57 Z2916 57),Z758⟩,⟨Z992,Z2161,Z3327,Z992⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R u26 Z1314 26) u30 30),(R u121 Z2523 121),Z3716⟩,⟨(R Z541 u67 67),(R u127 Z1592 127),(R u101 Z2736 101),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R u121 Z2933 121),(R u65 Z847 65)⟩,⟨Z1023,Z2220,Z3386,Z1023⟩⟩,⟨⟨(R u71 Z370 71),Z1392,Z2591,Z3783⟩,⟨Z594,(R Z1654 u128 128),(R u126 Z2790 126),Z594⟩,⟨(R u26 (R u22 Z882 22) 26),(R u101 Z1941 101),Z2999,(R u26 (R u22 Z882 22) 26)⟩,⟨(R u7 Z1141 7),Z2276,Z3500,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1200,(R (R (R Z2406 u39 39) u48 48) u63 63),Z3591⟩,⟨(R u26 Z456 26),Z1447,Z2653,Z3888⟩,⟨(R u7 Z722 7),Z1758,Z2882,(R u7 Z722 7)⟩,⟨Z947,(R u121 Z2096 121),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z947⟩⟩,⟨⟨Z182,(R u57 Z1248 57),(R (R u112 Z2482 112) u128 128),Z3663⟩,⟨Z503,Z1565,Z2692,Z4035⟩,⟨Z790,Z1842,(R u57 Z2920 57),Z790⟩,⟨Z999,Z2167,Z3335,Z999⟩⟩,⟨⟨(R u71 Z330 71),Z1362,Z2541,Z3724⟩,⟨Z564,(R u127 Z1598 127),(R Z2748 u125 125),Z4158⟩,⟨Z864,(R u37 Z1910 37),(R u121 Z2938 121),Z864⟩,⟨Z1038,Z2225,Z3403,Z1038⟩⟩,⟨⟨Z410,(R u26 Z1396 26),Z2616,Z3789⟩,⟨Z598,(R Z1658 u128 128),(R Z2802 u86 86),Z598⟩,⟨(R (R Z911 u86 86) u90 90),(R u112 Z2048 112),(R (R Z3024 u60 60) u63 63),(R (R Z911 u86 86) u90 90)⟩,⟨(R u71 Z1158 71),(R u101 Z2304 101),Z3512,(R u71 Z1158 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
