import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s35216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 1107975676205760544) (lf 57349)) (node (lf 7046750217) (lf 7379517370382741323804) (lf 7046750217) (lf 7046750217)) (node (lf 59928551661581) (lf 698136016963354636) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 1153011673687425032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83572078723204) (lf 14362001475) (lf 9002758795676143108132) (lf 83572078723204)) (node (lf 1450158) (lf 117659958689846) (lf 1450158) (lf 1450158)) (node (lf 9003002017000365523092) (lf 90170355646496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 1071933684510359564) (lf 17114783987) (lf 17114783987))) (node (node (lf 83418980840614172431630340) (lf 139646432993344) (lf 7305793449980110340134) (lf 83418980840614172431630340)) (node (lf 499755) (lf 900815587818078254) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 1130533259983028262) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 9076689875064563744782) (lf 3350935) (lf 3350935))) (node (node (lf 237595) (lf 7527082313574408159256) (lf 135253889826872) (lf 237595)) (node (lf 1630403) (lf 963886874261880896) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 138004682899566) (lf 7852564517) (lf 7852564517)) (node (lf 3424585) (lf 9076897043945958047764) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597579) (lf 1135014318682636312) (lf 127555160834080) (lf 1597579)) (node (lf 24741897609229) (lf 9371846795140289593372) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1098975075229401096) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5167620109) (lf 94562496806956) (lf 1062939679261130788) (lf 5167620109)) (node (lf 64325255864341) (lf 139651399532616) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 16846028832) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 1044931879969292300) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136348821) (lf 963886881576763476) (lf 107763951239224) (lf 117110136348821)) (node (lf 1564827) (lf 900818886352961588) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 138004548419692) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1107966880112705556) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 1143997876692058136) (lf 9002902928456405270596) (lf 8117414155484147122316)) (node (lf 8412634141899923931268) (lf 9371954905720602493000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1130538762238869612) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 9076536757075279380502) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 918841536836894748) (lf 1044942872669356064) (lf 11074117765)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329734856) (lf 1062934733740933134) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 8781532959386884407304) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828892453707908) (lf 107214463828020) (lf 1071971071530221604) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 810742495222071340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634376) (lf 96768030367780) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304224719085) (lf 666610813934665742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879251) (lf 6715317487938654404632) (lf 1044943977013116998) (lf 118207768879251)) (node (lf 8389107765) (lf 7896161325630509187124) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 129750627352632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440941) (lf 8560036929110215540756) (lf 3440941) (lf 3440941))) (node (node (lf 1400995) (lf 9371954879332323426328) (lf 1044949476047650886) (lf 1400995)) (node (lf 1646665) (lf 698136016694919176) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 7231790284410349322248) (lf 860233) (lf 860233)) (node (lf 3195235) (lf 1071939182068695062) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 1108013059601661984) (lf 11208302727)) (node (lf 97318524477583) (lf 123156980039726) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852499029) (lf 1071941933398343700) (lf 7852499029) (lf 7852499029)) (node (lf 16980549861) (lf 9003056017858387312648) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 1144021519950659638) (lf 114361021808678) (lf 1543675923)) (node (lf 1107989974220161174) (lf 7896107278036934131756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 1130537657895387172) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 747675607227482126) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1677910025) (lf 123155503644696) (lf 1099009162774216814) (lf 1677910025)) (node (lf 12819292335) (lf 7822338321638029361206) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 1071938082557067284) (lf 3408193) (lf 3408193))) (node (node (lf 3691372583) (lf 7527046286976412385308) (lf 1062977069367787624) (lf 3691372583)) (node (lf 128106595147913) (lf 1130511267736879112) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501005) (lf 891787497707929608) (lf 8389501005) (lf 8389501005)) (node (lf 3277175) (lf 140751448227862) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460899) (lf 882796790993436704) (lf 77978150488493595035746308)) (node (lf 7046897673) (lf 9371765730346996776988) (lf 7046897673) (lf 7046897673)) (node (lf 12249124504285601153036) (lf 96767426265100) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909419) (lf 7305658325498614562824) (lf 909419) (lf 909419))) (node (node (lf 109961364447366) (lf 15033172035) (lf 891809494249029668) (lf 109961364447366)) (node (lf 12282405043) (lf 13422362688) (lf 12282405043) (lf 12282405043)) (node (lf 6376054855) (lf 11811422235) (lf 6376054855) (lf 6376054855)) (node (lf 17114783959) (lf 7231862344203410636812) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108257235091) (lf 1135017070347386952) (lf 8560181054193896308774) (lf 117108257235091)) (node (lf 516139) (lf 1135002771931004974) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 140754334040102) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 1153052356020912142) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 819738699360550936) (lf 1071986461069115448) (lf 1286173)) (node (lf 46734412161093) (lf 1008923970718318656) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 17181925584) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 114359275880470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 10469531676) (lf 135251742343200) (lf 1089541)) (node (lf 11068532865973856059428) (lf 9298077833243826683932) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898132620) (lf 1130485979371716622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 891787497708126216) (lf 7449976937) (lf 7449976937))) (node (node (lf 95118293049483) (lf 918841537910636588) (lf 7305793448880598712356) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 138552156323916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 138004547862560) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17181868264) (lf 1107962482066391052) (lf 17181868264) (lf 17181868264))) (node (node (lf 7822230220957885309074) (lf 1144030866671910996) (lf 129754184122424) (lf 7822230220957885309074)) (node (lf 2056371) (lf 1008905279020466228) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 138005085290612) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 738671706507608084) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 9298059816646293913624) (lf 1062963874422947908) (lf 4362346525)) (node (lf 5839069255) (lf 9371909871923351961676) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 8559919828922833928200) (lf 16040927463) (lf 16040927463)) (node (lf 3391835) (lf 7305658333195195957270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1008913529384468508) (lf 114362497417248) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 116559775957036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034097864) (lf 85222083526676) (lf 15034097864) (lf 15034097864)) (node (lf 2007157) (lf 936857583271591944) (lf 2007157) (lf 2007157))) (node (node (lf 9597698182) (lf 963877534721294388) (lf 8707908128071660404772) (lf 9597698182)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054145536024) (lf 882795697320525860) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445872513900345000124) (lf 8781325797102559870990) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782145171) (lf 8264843990133075312664) (lf 1107994371796418630) (lf 118209782145171)) (node (lf 12685058221) (lf 9298122882434240004148) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 138005084799032) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408175) (lf 96766955814932) (lf 3408175) (lf 3408175))) (node (node (lf 3020201989) (lf 98966515908636) (lf 1107999870830952518) (lf 3020201989)) (node (lf 4899528713) (lf 1130485978969063432) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 9076464691784659927048) (lf 1925227) (lf 1925227)) (node (lf 3375473) (lf 7305793441184017317910) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355835527) (lf 1335360) (lf 1099009158747635744) (lf 13355835527)) (node (lf 131403519221903) (lf 12080119860) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 85222217744406) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 1153052355618258952) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 112163272884288) (lf 1098975077242667046) (lf 12013723795)) (node (lf 35737953558581) (lf 7896125292435443646508) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 138000521805862) (lf 1826971) (lf 1826971)) (node (lf 17249067261) (lf 1071953477867782158) (lf 17249067261) (lf 17249067261))) (node (node (lf 1677893641) (lf 774702703086764056) (lf 114362363183160) (lf 1677893641)) (node (lf 11806208975238779568160) (lf 9371954895824997842998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 1044943975603830854) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 9297933718055750565916) (lf 1108015264664830060) (lf 127005875364007)) (node (lf 128107132035209) (lf 138002669043720) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016824868412175078228012) (lf 1071931485487104008) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3187075) (lf 1153051257046138902) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1071947978161569824) (lf 1335429)) (node (lf 3154485291) (lf 963856087936139292) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 891797947766325260) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735087) (lf 9002758780282980319240) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 16913031292) (lf 1071953479344177188) (lf 9597722763)) (node (lf 16308953267) (lf 15033172032) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 16844783648) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 954875284275494988) (lf 1153030367398641702) (lf 86321931657349)) (node (lf 94905178124558540946620442) (lf 9371954891426951331886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 138001864065092) (lf 16980386013) (lf 16980386013)) (node (lf 3408145) (lf 1153003977911222292) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 8264961083723387158552) (lf 1108016358136594488) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 1144052852273938496) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901)) (node (lf 3408207) (lf 1107967979624333334) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 810737553593761820) (lf 13959102496) (lf 2483200005)) (node (lf 97318390292645) (lf 9298113862040845713436) (lf 97318390292645) (lf 97318390292645)) (node (lf 5033746447) (lf 138000521609230) (lf 5033746447) (lf 5033746447)) (node (lf 24696963176) (lf 1071931485487300616) (lf 24696963176) (lf 24696963176))) (node (node (lf 112710479093893) (lf 1144008874291871788) (lf 1153029267752779812) (lf 112710479093893)) (node (lf 103915996881045) (lf 138552693194836) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167513) (lf 135250333057056) (lf 5839167513) (lf 5839167513)) (node (lf 2089211) (lf 8560181039900245147660) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1144031966183538774) (lf 891820490170613828) (lf 1237015)) (node (lf 9224227824150015983770) (lf 7822320306140008218676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 108862053597240) (lf 17114603743) (lf 17114603743)) (node (lf 3326245) (lf 8560027921910960783380) (lf 3326245) (lf 3326245))) (node (node (lf 6509830169) (lf 9371864807339775852568) (lf 8707908145663846449220) (lf 6509830169)) (node (lf 118210990497927) (lf 9298122900026426048596) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 7305550239107557474312) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 891809493309505558) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 1144021518205829148) (lf 1107994367903711264) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 139649520484396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309199059) (lf 96766955577364) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101522781798484) (lf 9002902895471056437256) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95667109314694) (lf 1144013272338382900) (lf 1153051257985663012) (lf 95667109314694)) (node (lf 100617327796375) (lf 8264961094718503436332) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 114360216412196) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 114358739009550) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 963870386017198226) (lf 95667712540696) (lf 130855843790958) (lf 963870386017198226)) (node (lf 16980091053) (lf 918834384642506806) (lf 16980091053) (lf 16980091053)) (node (lf 942187) (lf 1130512371275055172) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 1062946279015677972) (lf 3424565) (lf 3424565))) (node (node (lf 125906229502117) (lf 112160655638556) (lf 1153049061244076102) (lf 125906229502117)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 936831194992132104) (lf 16040943819) (lf 16040943819)) (node (lf 3506545) (lf 8560181045397803286550) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 140753998102560) (lf 7305658333200028598407)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319253) (lf 138000521674774) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298262528114529304756) (lf 8707502790911056789516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220629) (lf 117653516058659) (lf 891803990382542886) (lf 1220629)) (node (lf 35737953558553) (lf 9371900847131911159852) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 1130511269750145062) (lf 2056395) (lf 2056395)) (node (lf 141304291885280) (lf 1107963581578018830) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 3825475609) (lf 9297933715856727310360) (lf 114362497417272) (lf 3825475609)) (node (lf 1441187619047669792) (lf 963880277192015936) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990819) (lf 1071965573368102982) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 8560181044298291658772) (lf 3260741) (lf 3260741))) (node (node (lf 1035923583015338118) (lf 7379508363183486566428) (lf 9076870070726705397868) (lf 1035923583015338118)) (node (lf 1044949476249747592) (lf 1130533257969762312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 792723703497785352) (lf 139104127590605) (lf 139104127590605)) (node (lf 3416479) (lf 747687700647411744) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 107212584779800) (lf 11811618848) (lf 1335431)) (node (lf 15772000427) (lf 7822320292945868685340) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1044920335097200652) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 891809492369981448) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 783720904101576748) (lf 882795691481956388) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 116561655005256) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 108856349032475) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896681) (lf 96766418944012) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108257235077) (lf 1008918479804039244) (lf 9076861025044543668262) (lf 117108257235077)) (node (lf 1548443) (lf 7896026217641687826484) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 16846028976) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 882786895388737556) (lf 3277077) (lf 3277077))) (node (node (lf 846763051944411276) (lf 954846689523925016) (lf 936857587298123844) (lf 846763051944411276)) (node (lf 125908377247941) (lf 9298113886230101524552) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1130534364192292972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424597) (lf 738672806019235862) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 85766403784732) (lf 135247849521184) (lf 10000343173)) (node (lf 97318390243469) (lf 9371954881531346681884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1504262753647902734) (lf 891797947900542990) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852679219) (lf 7305793433487435923464) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 1144009973803499566) (lf 9002902910864219226148) (lf 918820095354028164)) (node (lf 846776247694688404) (lf 139652339056726) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510256201) (lf 17180876832) (lf 6510256201) (lf 6510256201)) (node (lf 14020088513050675347548) (lf 1153051256375050252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546404981246148614) (lf 1144052856904466556) (lf 1071964475265761348) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 7896125296833490157620) (lf 4362575901) (lf 4362575901)) (node (lf 6510321697) (lf 127553751547960) (lf 6510321697) (lf 6510321697)) (node (lf 3457321) (lf 792724803814735892) (lf 3457321) (lf 3457321))) (node (node (lf 319523) (lf 8265105198911463276568) (lf 9003083072441500418116) (lf 319523)) (node (lf 963880284776317062) (lf 9371954913417183887446) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 666607513789169672) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 882787994900561942) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764917767) (lf 11677491246) (lf 130855843250208) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 109962840309806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 138002669142036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 1062963870396416008) (lf 16980549875) (lf 16980549875))) (node (node (lf 2214699017) (lf 1008913531129298998) (lf 1153055656032239652) (lf 2214699017)) (node (lf 135802505322663) (lf 963864884029161516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 140747018076174) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1253401) (lf 109961363914776) (lf 1062977067220303976) (lf 1253401)) (node (lf 4362592303) (lf 7896107283534492270646) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 891794094777892884) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284114751620) (lf 138548935098396) (lf 1153052359779008582) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 138000521560072) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 747672307484590088) (lf 7315742797) (lf 7315742797)) (node (lf 3309941) (lf 1044949472826425366) (lf 3309941) (lf 3309941)))) (node (node (node (lf 598025) (lf 14228414548) (lf 7305658340891777351716) (lf 598025)) (node (lf 8781505959783715618958) (lf 12214337590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364932) (lf 1130531059885998102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390070) (lf 96766418747404) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46732801155093) (lf 123158389325888) (lf 1071947978161717286) (lf 46732801155093)) (node (lf 3825639449) (lf 9371954890327439704108) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 138002669289510) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 8560172033800502018062) (lf 3260675) (lf 3260675))) (node (node (lf 10268885140) (lf 7895990173451506008088) (lf 1107994367903711288) (lf 10268885140)) (node (lf 581699) (lf 963882476215304256) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 138004280246376) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 9076843000750429503508) (lf 3211591) (lf 3211591))) (node (node (lf 2617548809) (lf 8264952078723155656732) (lf 1153055660998295662) (lf 2617548809)) (node (lf 13758980235) (lf 1107970729612066824) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 936838891573641224) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3539325) (lf 891802890870751264) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 140748494503968) (lf 155653)) (node (lf 3825508361) (lf 7527091322972686172188) (lf 3825508361) (lf 3825508361)) (node (lf 12249124504285601153092) (lf 698139315498287116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413527748780) (lf 792724803009429512) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 900803497552822404) (lf 14362894422) (lf 1153012775078117412) (lf 900803497552822404)) (node (lf 1450156) (lf 123157516910646) (lf 1450156) (lf 1450156)) (node (lf 1098999269653250196) (lf 137999715434528) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 1107962482066194444) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371656237060) (lf 139651063988288) (lf 8560172046994641551398) (lf 83418980840616371656237060)) (node (lf 499739) (lf 954858784151830574) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 1071947981182058534) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 140751448162318) (lf 3416479) (lf 3416479))) (node (node (lf 1286299) (lf 7822230218754297856024) (lf 17181573176) (lf 1286299)) (node (lf 1663171) (lf 1008922871206674496) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 134154378182683) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 96767089836054) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 1143997876692082712) (lf 129754184122400) (lf 1335443)) (node (lf 59926403964965) (lf 7822338307344378200092) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 1107970729880502284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 1107982274484158472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5167751181) (lf 107213926957100) (lf 1098968476816965668) (lf 5167751181)) (node (lf 64324987297813) (lf 116561923440716) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 127553751547936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17181884660) (lf 1062946278478807052) (lf 17181884660) (lf 17181884660))) (node (node (lf 117110136283269) (lf 1008922871206674499) (lf 108863462883384) (lf 117110136283269)) (node (lf 2056383) (lf 918833285130879028) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 130853696135278) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 140747420729364) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 7822320290746845429784) (lf 9076689904751377694788) (lf 2214830105)) (node (lf 8412670170696942895236) (lf 9372081006510169096264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663)) (node (lf 3293529) (lf 1153011674626949142) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221601413) (lf 954870333855924252) (lf 1098986069003108384) (lf 13221601413)) (node (lf 103915460010125) (lf 11543248940) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329734856) (lf 1071941932995690510) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 9002893888271801679880) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 918833290969448500) (lf 1098992669294493732) (lf 1171471)) (node (lf 1098981675319459988) (lf 7379508371979579588652) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12691792315561036808216) (lf 138000521789476) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224653533) (lf 7305577264003856629774) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615582834823) (lf 702645109048705048) (lf 1062958375522631750) (lf 100615582834823)) (node (lf 4094009373) (lf 9298113875234985246772) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 138004547862584) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457325) (lf 8781397857995132813332) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 9372080980121890029592) (lf 1062963874557165638) (lf 1466531)) (node (lf 4899528773) (lf 698139315229851656) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 7305577260705321746440) (lf 15638257865) (lf 15638257865)) (node (lf 3260771) (lf 1098960780235571222) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 140753058463776) (lf 13355786375)) (node (lf 131403519221927) (lf 138550143057966) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 1130534358286712852) (lf 7852433477) (lf 7852433477)) (node (lf 16980549845) (lf 8781713103371979554824) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 109964249595968) (lf 1044931881714122790) (lf 10134659219)) (node (lf 1107986125593821334) (lf 8265042159511796252716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827027) (lf 1130538757407031332) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 7305658328797149446158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410071) (lf 138548666662936) (lf 140753461706862) (lf 3825410071)) (node (lf 17114325175) (lf 9298077847537477845046) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 140750642700356) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 1098959680723943444) (lf 3473729) (lf 3473729))) (node (node (lf 6912663591) (lf 7822194192156302082076) (lf 1099005866386817128) (lf 6912663591)) (node (lf 128107132035269) (lf 891797947497889800) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389500973) (lf 114358336356360) (lf 8389500973) (lf 8389500973)) (node (lf 3309943) (lf 9076843001849941131286) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1106053) (lf 878287699444989976) (lf 891803990382395424) (lf 1106053)) (node (lf 1333122668064718856) (lf 900805692213428252) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 100344827939107644646129676) (lf 85221546852364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 936839991085285384) (lf 8523735143) (lf 8523735143))) (node (node (lf 109961364447364) (lf 15033983072) (lf 114361021792292) (lf 109961364447364)) (node (lf 12148170899) (lf 13690830912) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 11812429856) (lf 7986667591) (lf 7986667591)) (node (lf 17114783927) (lf 7305649320498383061004) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339626131) (lf 1144024264971190339) (lf 8781541983078813581350) (lf 99516339626131)) (node (lf 516123) (lf 7822320302841473335342) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 11812429880) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9076897040647423164430) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 7379517368183718068248) (lf 1108015258624950328) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 1135024762163740736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445)) (node (lf 3490125) (lf 1044917583901622294) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 13087506460) (lf 17181311008) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 9371864809538799108124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 85221680873486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522370664) (lf 114358336552968) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112710479093899) (lf 954870334929666092) (lf 936856485638996004) (lf 112710479093899)) (node (lf 99517816152213) (lf 139651667968076) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 130852286480416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 140746884055052) (lf 1024123) (lf 1024123))) (node (node (lf 7822230218758660702340) (lf 1008923977362178134) (lf 134152230699064) (lf 7822230218758660702340)) (node (lf 1400987) (lf 1135006070465888308) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 138005219508342) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 7231862348601457147924) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 9371846792941266337816) (lf 1098992671441977412) (lf 6509830173)) (node (lf 6912794631) (lf 9298167931624653324364) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 8707493781512778776584) (lf 16577798375) (lf 16577798375)) (node (lf 3473755) (lf 936839992024809494) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 1134996726765027356) (lf 1044943972181000224) (lf 1105927)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329734856) (lf 137998641659924) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329415221) (lf 8560181037701221892104) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95667109314694) (lf 1008913530995081268) (lf 9003056033251550101540) (lf 95667109314694)) (node (lf 65424767508503) (lf 9297969755648862617644) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054011318296) (lf 1130511269615927332) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445872513899808129212) (lf 9076473702282449567758) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782145159) (lf 9297861658262689251352) (lf 140750777352262) (lf 118209782145159)) (node (lf 12685058205) (lf 9371909858729212428340) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 138005219033144) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 891809493175287828) (lf 3457327) (lf 3457327))) (node (node (lf 3557072901) (lf 100066027552796) (lf 8707908146763358076998) (lf 3557072901)) (node (lf 57729259986953) (lf 85221278220296) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 675614713043927048) (lf 7449976939) (lf 7449976939)) (node (lf 3408241) (lf 9076680872263355498518) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208417415) (lf 548928) (lf 1108016358136594464) (lf 11208417415)) (node (lf 131404458746023) (lf 109963242962996) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726246480931749908) (lf 1130493676490096662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 9076897037348888281096) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161207443) (lf 116559171977280) (lf 1107982276497424422) (lf 14161207443)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 91269867438118) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 140749300678670) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3825410069) (lf 7379472332187444281368) (lf 1044942872669356088) (lf 3825410069)) (node (lf 1441187619047702584) (lf 9372080996614564446262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1130531063107223622) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 936856484565254164) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427527) (lf 6715398554930970476572) (lf 140753327751276) (lf 127005338427527)) (node (lf 1044949476249747652) (lf 1044920334828765192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639757) (lf 1107960283042938888) (lf 139104127639757) (lf 139104127639757)) (node (lf 3219847) (lf 9076897045045469675542) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 819744752580083736) (lf 1098969576328445984) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1008892084880932892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 1153012773199069192) (lf 909359) (lf 909359))) (node (node (lf 11476770955) (lf 17046986878) (lf 1098975077108449316) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 16912449600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 107756703186971) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 1153011673955860492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339658901) (lf 963882483530252364) (lf 1044949473900167206) (lf 99516339658901)) (node (lf 1564861) (lf 819754092523339828) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 108863463579718) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 747678904554356756) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 9371765728147973521432) (lf 140753461166136) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 7822338331533634011208) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 140747554947094) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 878300893853155356) (lf 127550328602656) (lf 4630683653)) (node (lf 97318390292621) (lf 9371900838335818137628) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449698319) (lf 85221681070094) (lf 7449698319) (lf 7449698319)) (node (lf 24696946792) (lf 1098953083654176776) (lf 24696946792) (lf 24696946792))) (node (node (lf 112711552835717) (lf 1144021519279570988) (lf 936857585150640164) (lf 112711552835717)) (node (lf 134702859460773) (lf 139652204838996) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510272585) (lf 138005219033120) (lf 6510272585) (lf 6510272585)) (node (lf 2056435) (lf 9076689873965052117004) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 1135030264486920288) (lf 114362364067908) (lf 47832447000599)) (node (lf 1548349) (lf 9298059832039456702516) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 138001997414456) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 8707601874500905631764) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293657) (lf 7896161310237346398232) (lf 9076843027138708570180) (lf 53330676293657)) (node (lf 127007083520135) (lf 9371909876321398472788) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 8559928836122088685576) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 114361021677590) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617368583) (lf 11544059948) (lf 140750776483872) (lf 2617368583)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 96767426330644) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781667380) (lf 9076689871766028861448) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1006739465) (lf 100066497396790) (lf 9003083054849314373668) (lf 1006739465)) (node (lf 135801968418983) (lf 900814488306450476) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 138002669273124) (lf 761883) (lf 761883)) (node (lf 14093884496544902529086) (lf 1062927584633028622) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 134154378674292) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 954863182198341686) (lf 16980091037) (lf 16980091037)) (node (lf 942147) (lf 138002669535300) (lf 942147) (lf 942147)) (node (lf 3424567) (lf 1071953478270435348) (lf 3424567) (lf 3424567))) (node (node (lf 125906229436549) (lf 116558702215196) (lf 9076861042636729712710) (lf 125906229436549)) (node (lf 7047028745) (lf 747682759421771784) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 8707538817509052563464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539313) (lf 8707754997987748134934) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 13691543628) (lf 792724804888477732) (lf 1122313)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206597) (lf 137998776074262) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 792716007184711692) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 117653516083264) (lf 114360349818918) (lf 29139004465171)) (node (lf 3825655833) (lf 8265105209906579554348) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 140747018272782) (lf 3187075) (lf 3187075))) (node (node (lf 3825410057) (lf 9371720692151699734552) (lf 1044943972181000248) (lf 3825410057)) (node (lf 1441187618913452064) (lf 1135017065582231616) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 8929278100447367282850) (lf 1130534361642156102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 8707754996888236507156) (lf 3293509) (lf 3293509))) (node (node (lf 1035927981061849222) (lf 7527082315773431414812) (lf 1153052362329145452) (lf 1035927981061849222)) (node (lf 1044949476249731208) (lf 1071941932593037320) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 738665109437841416) (lf 139104127590573) (lf 139104127590573)) (node (lf 3441021) (lf 96768029392928) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 918823944382414872) (lf 107763951239200) (lf 1597575)) (node (lf 11745452171) (lf 7896107269240841109532) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 1130531059214909452) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 114361021562888) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 878300894926897196) (lf 891802890870915108) (lf 1155085)) (node (lf 29140480991253) (lf 117661166649416) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 108862053597216) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249001705) (lf 882802293383659532) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136316053) (lf 1135019269370642508) (lf 1153051258119880742) (lf 117110136316053)) (node (lf 2056381) (lf 8264961099116549947444) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 127555161251944) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 114359141662740) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 963853888912883736) (lf 8560181070686570725444) (lf 990878240020267148)) (node (lf 117111747289221) (lf 9371900862525073948744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1099008061853302892) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 7305649325995941199894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 107212853215260) (lf 17180327968) (lf 11074084997)) (node (lf 130304007577765) (lf 9372080982320913285148) (lf 130304007577765) (lf 130304007577765)) (node (lf 1504262754990112782) (lf 1130512367651176462) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7986896979) (lf 936856483759947784) (lf 7986896979) (lf 7986896979))) (node (node (lf 918828891447050372) (lf 1144021519413788718) (lf 9076689887159191650340) (lf 918828891447050372)) (node (lf 1098981675319574692) (lf 138553498501216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510256153) (lf 17181925408) (lf 6510256153) (lf 6510256153)) (node (lf 14020088513050675347516) (lf 1153052355886694412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10256777044238889312262) (lf 85772107743256) (lf 1107993272284790852) (lf 10256777044238889312262)) (node (lf 8389140541) (lf 8265060178308352278580) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348640) (lf 138004279394360) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162411) (lf 747678905762365460) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 9298122867041077215256) (lf 9076870048736472842308) (lf 352291)) (node (lf 1035937878814244998) (lf 9372081019704308629600) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 6124985639985762959368) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 891795194289520662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 134154378182688) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 112161863598126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 1130531059751780372) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 1107999866670202888) (lf 16443662549) (lf 16443662549))) (node (node (lf 149535728975884) (lf 1135007172595253302) (lf 96768163774502) (lf 149535728975884)) (node (lf 135801968320663) (lf 1008900880973955116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130533259848810532) (lf 1810643) (lf 1810643)) (node (lf 141304358887647) (lf 792723703900438542) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1677910037) (lf 112160387203096) (lf 1099008063262589036) (lf 1677910037)) (node (lf 8523358271) (lf 8265042165009354391606) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 114359141859348) (lf 3522875) (lf 3522875))) (node (node (lf 1026919682161262724) (lf 139648446742556) (lf 9076897071433748742214) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 85221278416904) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 96766150311944) (lf 8389501029) (lf 8389501029)) (node (lf 3342709) (lf 1071971070590697494) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4899151881) (lf 14227767363) (lf 936839992964333604) (lf 4899151881)) (node (lf 8781505959233624260750) (lf 109963377180726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 1062934734277804054) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386258998) (lf 76969572302860) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 29139004465157) (lf 138549404860480) (lf 1098969576328593446) (lf 29139004465157)) (node (lf 4362543129) (lf 9372080991117006307372) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1044926383417786406) (lf 6510321741) (lf 6510321741)) (node (lf 3285391) (lf 1153029266276384782) (lf 3285391) (lf 3285391))) (node (node (lf 84122707067016) (lf 9371729699350954491928) (lf 140750776483896) (lf 84122707067016)) (node (lf 614467) (lf 1008918473160097856) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 129756331606043) (lf 7852630117) (lf 7852630117)) (node (lf 3260743) (lf 9076861015148939018260) (lf 3260743) (lf 3260743))) (node (node (lf 7046750245) (lf 9297969746852769595420) (lf 1153056760509939822) (lf 7046750245)) (node (lf 15772246155) (lf 1130538755527983112) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 8560027915313891016712) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359103) (lf 114360215437344) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 96768163627040) (lf 155655)) (node (lf 7046897701) (lf 7822239228152575868956) (lf 7046897701) (lf 7046897701)) (node (lf 12249052438445024641036) (lf 85221546655756) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 747672308692598792) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 15033172003) (lf 96768029556772) (lf 109960357789828)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 91269867290656) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 140746883858444) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 918844288233209928) (lf 8707745999584586399782) (lf 86321931657363)) (node (lf 1007677) (lf 963865983540789294) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 1130537658029604902) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9076861011850404134926) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 9297969744653746339864) (lf 1062977062656868408) (lf 1269907)) (node (lf 1728707) (lf 1135023662652096576) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 138005085552756) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 82467130441750) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 1144021517937393688) (lf 130853695766560) (lf 1597587)) (node (lf 59926403915789) (lf 7896125283639350624284) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 140754333827084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663150) (lf 140749300629512) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 42334217805837) (lf 900814494413422636) (lf 1107975676205924388) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 117661435084876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 138004279394336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16510779624) (lf 1098975075497836556) (lf 16510779624) (lf 16510779624))) (node (node (lf 6641530511650192507012) (lf 1008922877850550356) (lf 13960085560) (lf 6641530511650192507012)) (node (lf 1466539) (lf 954862082686713908) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 138004682637422) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 6125057704176870785044) (lf 3473693) (lf 3473693))) (node (node (lf 35736342732825) (lf 7896107267041817853976) (lf 1153030369411907652) (lf 35736342732825)) (node (lf 8412670172895966150788) (lf 8265096220299510841420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631)) (node (lf 3342681) (lf 792724803948953622) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074183301) (lf 963877533110681628) (lf 1107993268392067104) (lf 11074183301)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027423944) (lf 1130534357884059662) (lf 14027423944) (lf 14027423944)) (node (lf 16309182643) (lf 9076680864566774104072) (lf 16309182643) (lf 16309182643))) (node (node (lf 122887) (lf 918841538447507508) (lf 1107999868549251108) (lf 122887)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 1549291054145634328) (lf 90170355810340) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445872513900345131228) (lf 9076464695083194810382) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118207768879239) (lf 7379400274593406222360) (lf 1071965574777389126) (lf 118207768879239)) (node (lf 8389107757) (lf 9371900851529957670964) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 130852286480440) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522861) (lf 9002758786880050085908) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 94568469331996) (lf 1071971073811923014) (lf 1351717)) (node (lf 57729259987013) (lf 1130484879457419272) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 8559955857719852957704) (lf 15638241481) (lf 15638241481)) (node (lf 3244397) (lf 1107967979624529942) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 1108015258624950304) (lf 10134610055)) (node (lf 105015240155279) (lf 139649654702126) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704818709) (lf 1130537656821645332) (lf 5704818709) (lf 5704818709)) (node (lf 16980549813) (lf 9076861008551869251592) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 112161125400640) (lf 1062946280223637542) (lf 12013707411)) (node (lf 1107989974220062870) (lf 9298059827641410191404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 140754334023716) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 96766553161742) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338296188949) (lf 139648178307096) (lf 140753864360052) (lf 31338296188949)) (node (lf 17114325167) (lf 8265096208204882935862) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 140754334285892) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 1107966880112902164) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 7895981168451274506268) (lf 1071986467645800556) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1130512367248523272) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 1044909887320227848) (lf 7315497005) (lf 7315497005)) (node (lf 3342711) (lf 1153049058022850582) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1138821) (lf 10939990040) (lf 114360349671456) (lf 1138821)) (node (lf 1333122668064702472) (lf 918820090991345692) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12249124504285601103884) (lf 137998104985612) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909415) (lf 8560036922513145774088) (lf 909415) (lf 909415))) (node (node (lf 1138699) (lf 16912769148) (lf 1044931881579905060) (lf 1138699)) (node (lf 16308936883) (lf 14227767360) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 16845766688) (lf 5839052823) (lf 5839052823)) (node (lf 16577781975) (lf 936838891842076684) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 1144024269602144328) (lf 9002902911963730853926) (lf 117108525670547)) (node (lf 1007679) (lf 7896107279136445759534) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 16845766712) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 675621310113693716) (lf 3383707) (lf 3383707))) (node (node (lf 85835946946058649289785356) (lf 7822239225953552613400) (lf 140753326932024) (lf 85835946946058649289785356)) (node (lf 97926681115941660810297348) (lf 1144031961552699456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413)) (node (lf 3539277) (lf 1062931982679539734) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 774708756574732316) (lf 107756703383584) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 7896161312436369653788) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898083468) (lf 738675560569667598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317522370664) (lf 1044909887320424456) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112711552835723) (lf 1008900885470511148) (lf 8560172045895129923620) (lf 112711552835723)) (node (lf 134702322573477) (lf 117661971955796) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272597) (lf 138004682096672) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 7305793435686459179020) (lf 1040507) (lf 1040507))) (node (node (lf 7822230220957683957892) (lf 1135024766928781398) (lf 135251742343224) (lf 7822230220957683957892)) (node (lf 2056363) (lf 1144013269854847028) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 107762541953080) (lf 1040479) (lf 1040479)) (node (lf 3260709) (lf 7305649324896429572116) (lf 3260709) (lf 3260709))) (node (node (lf 53330676293661) (lf 7896125281440327368728) (lf 1107999870696734788) (lf 53330676293661)) (node (lf 98531217821732469624815622) (lf 9371954907919625748556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 792711608869699592) (lf 15638257863) (lf 15638257863)) (node (lf 3490139) (lf 8560036930209727168534) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1062958370958917664) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1130493676355878932) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 8707754990291166740488) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11678113930) (lf 1135006073083625524) (lf 9076843009546522525732) (lf 11678113930)) (node (lf 65424633159703) (lf 819749694476828716) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 96766552965134) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819738705199775878) (lf 9371648634557661675544) (lf 127557308907624) (lf 819738705199775878)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 17181925432) (lf 942183) (lf 942183)) (node (lf 3522863) (lf 114361021661204) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 10469507100) (lf 9003056051943247773766) (lf 88255274414894044026257412)) (node (lf 7047028805) (lf 137997836353544) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 792716006916276232) (lf 16040960235) (lf 16040960235)) (node (lf 3457393) (lf 1153029266813255702) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355901063) (lf 1597504) (lf 140753461166112) (lf 13355901063)) (node (lf 131403384938639) (lf 112162266251316) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 1130494776001740822) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1153055654153191432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 116553870237760) (lf 140749300875302) (lf 14161436819)) (node (lf 31339772813337) (lf 9298077842039919706156) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 137999849816102) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 891790796243009550) (lf 17249067233) (lf 17249067233))) (node (node (lf 31338296188937) (lf 7822194189957278826520) (lf 1098986069003108408) (lf 31338296188937)) (node (lf 11806208975238779568160) (lf 918844280247222336) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 1062958374113345606) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 8560172037099036901396) (lf 3195205) (lf 3195205))) (node (node (lf 819750800901554310) (lf 9297942725255005323292) (lf 140753864622196) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 1130531058946473992) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 140746615422984) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375485) (lf 1153055655092715542) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 89620398735384) (lf 1107976775717404704) (lf 1138823)) (node (lf 11745468587) (lf 1134992876326354972) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 114358605537292) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735147) (lf 96766150508552) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624254603) (lf 17046683715) (lf 1107982276363206692) (lf 13624254603)) (node (lf 1482805) (lf 17046683712) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 107762541953056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 792724803277864972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108525703317) (lf 1008918477656555596) (lf 8707908129171172032550) (lf 117108525703317)) (node (lf 1548467) (lf 7379517383576880857140) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 138001998282822) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 96766955618324) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663780156267462668) (lf 900803493190172696) (lf 1108019656671526968) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 7896161336625625464904) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 140754334580840) (lf 16443547813) (lf 16443547813)) (node (lf 3490127) (lf 6125057705276382412822) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 878301993364799516) (lf 130849266139168) (lf 4630814725)) (node (lf 95119232770189) (lf 9371909845535072895004) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449665551) (lf 882790748645785614) (lf 7449665551) (lf 7449665551)) (node (lf 1990771) (lf 1107960283043135496) (lf 1990771) (lf 1990771))) (node (node (lf 112711552966797) (lf 95668450885678) (lf 8560181053094384680996) (lf 112711552966797)) (node (lf 134702859460757) (lf 123159664394326) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510272537) (lf 17180131355) (lf 6510272537) (lf 6510272537)) (node (lf 2056427) (lf 1153030365653811212) (lf 2056427) (lf 2056427))) (node (node (lf 10256777027746147745798) (lf 1144037461594194016) (lf 1044942877501489220) (lf 10256777027746147745798)) (node (lf 4362575925) (lf 9371846808334429126708) (lf 4362575925) (lf 4362575925)) (node (lf 139653010940118) (lf 13959913528) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260711) (lf 9002749779680795328532) (lf 3260711) (lf 3260711))) (node (node (lf 6510092321) (lf 9298113859841822457880) (lf 9076861041537218084932) (lf 6510092321)) (node (lf 127008023044231) (lf 9371954912317672259668) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 8707502788712033533960) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 1107982275423682582) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764852231) (lf 11543273516) (lf 127557308317728) (lf 4764852231)) (node (lf 61026049777679) (lf 100067235512366) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 138000521658388) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 1153030365385375752) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2214715405) (lf 954870335600754742) (lf 1153052357497307172) (lf 2214715405)) (node (lf 135801968418967) (lf 918828887084367916) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1044925283906158628) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 1071934784021987342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963870386017198214) (lf 100065759117336) (lf 135253890302070) (lf 963870386017198214)) (node (lf 1564735) (lf 1008906378532094006) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 1107982275289464852) (lf 3277113) (lf 3277113))) (node (node (lf 810742502000967812) (lf 117658213859356) (lf 1153051260267364422) (lf 810742502000967812)) (node (lf 12101532526851584983048) (lf 1130494775062216712) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1941613) (lf 1153003977105915912) (lf 1941613) (lf 1941613)) (node (lf 3195253) (lf 9002902903167637831702) (lf 3195253) (lf 3195253)))) (node (node (node (lf 204809) (lf 13690830915) (lf 747687701855387684) (lf 204809)) (node (lf 8781442908838841073806) (lf 138550545711156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330671253) (lf 114359275839510) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 7305586270103599759372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 117660831105088) (lf 1044926379994841126) (lf 29139004497941)) (node (lf 4362543157) (lf 9371909854331165917228) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 1130512369261789222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 7305793436785970806798) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 7379481339386699038744) (lf 1071965570347876408) (lf 84122774184073)) (node (lf 1597507) (lf 1144024264971190336) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130537660177088582) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 8781541973183208931348) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707295297670) (lf 7822230220953321111580) (lf 1153055660864077932) (lf 8486322024707295297670)) (node (lf 630859) (lf 1130534357481406472) (lf 630859) (lf 630859)) (node (lf 130307497500845) (lf 7231862342004387381256) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473789) (lf 90163711868960) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 954870333587488792) (lf 108863462883360) (lf 1204363)) (node (lf 15772016811) (lf 8265042150715703230492) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 1062934733606715404) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 1044931879700856840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946263563) (lf 819749701120606252) (lf 114360215601188) (lf 1946263563)) (node (lf 31339638464533) (lf 123158724870216) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 138001997414432) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985321) (lf 891809492638416908) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626117) (lf 1144026463994478659) (lf 9076897053841562697766) (lf 99516339626117)) (node (lf 1564851) (lf 9297978767246163886132) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 138004279984232) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 1062930883167911956) (lf 3277079) (lf 3277079))) (node (node (lf 990895282651873428) (lf 1008889885857677336) (lf 8707755023276515573828) (lf 990895282651873428)) (node (lf 8412670172896167502018) (lf 9298122893429356281928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567)) (node (lf 3178841) (lf 936838892513165334) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 900809546141335580) (lf 891820483057057824) (lf 13221568645)) (node (lf 103915728511117) (lf 95669054717996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1504262754990080014) (lf 1044920335231418382) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707914) (lf 819754099167117364) (lf 1153030367264423972) (lf 918828892453707914)) (node (lf 1098981675319574676) (lf 139653010145376) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5704851481) (lf 747687708499165220) (lf 5704851481) (lf 5704851481)) (node (lf 14020088513050675216444) (lf 6124985643284297842702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10256777044238822162438) (lf 6346382606463792283672) (lf 140750643134532) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 129749620293659) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 7231871355800711905300) (lf 3375405) (lf 3375405))) (node (node (lf 1351843) (lf 9371909843336049639448) (lf 1153052359644790852) (lf 1351843)) (node (lf 8486466154191170060422) (lf 698134917183275016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 792714907404632072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539297) (lf 114359276077078) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 135253889826848) (lf 9597689991)) (node (lf 97318524510375) (lf 116559910174766) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704933397) (lf 1062934734143586324) (lf 5704933397) (lf 5704933397)) (node (lf 16443662517) (lf 8707908112678497615880) (lf 16443662517) (lf 16443662517))) (node (node (lf 149535728975880) (lf 1135014320695902262) (lf 882802295128490022) (lf 149535728975880)) (node (lf 855784546461073558) (lf 1135001672419377196) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 936838891976294414) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214797335) (lf 116558433779736) (lf 1108015262517346412) (lf 2214797335)) (node (lf 8523341879) (lf 9298059833138968330294) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 1071964473856475204) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1044916484390191124) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 1153055658313941062) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 137997836550152) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 74770549047304) (lf 7315693645) (lf 7315693645)) (node (lf 3211639) (lf 1098992668354969622) (lf 3211639) (lf 3211639)))) (node (node (node (lf 110511187370119) (lf 14228676692) (lf 8560036937906308562980) (lf 110511187370119)) (node (lf 11879694508) (lf 112162400469046) (lf 11879694508) (lf 11879694508)) (node (lf 1098999269653364884) (lf 1130533258909286422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798700558169410289718) (lf 114358604791820) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46732801187861) (lf 138551552344128) (lf 1107976775717552166) (lf 46732801187861)) (node (lf 11511056563710617616408) (lf 819750793988456494) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 8560181040999756775438) (lf 3318163) (lf 3318163))) (node (node (lf 10268885128) (lf 810731500105793560) (lf 127557308317752) (lf 10268885128)) (node (lf 680003) (lf 1135019264605519936) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 129756331991148) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 1153051256911921172) (lf 3293511) (lf 3293511))) (node (node (lf 3825524745) (lf 9371756723147742019612) (lf 3825524745) (lf 3825524745)) (node (lf 1053954476615417994) (lf 140747891343368) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 8707601867903835865096) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3383707) (lf 1044925280483049504) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 91263223513120) (lf 548871)) (node (lf 7046733833) (lf 8264961085922410414108) (lf 7046733833) (lf 7046733833)) (node (lf 12249124496039062568972) (lf 1130494775330652172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735147) (lf 7231871349203642138632) (lf 8523735147) (lf 8523735147))) (node (node (lf 900803497552822404) (lf 15033720928) (lf 882802294994272292) (lf 900803497552822404)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 5839151175) (lf 137999849668640) (lf 5839151175) (lf 5839151175)) (node (lf 17114783975) (lf 792723703766220812) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516071190675) (lf 1008916280780783688) (lf 1153029267886997542) (lf 99516071190675)) (node (lf 516147) (lf 1008901980485582894) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1130538757541249062) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1153051256509267982) (lf 3482023) (lf 3482023))) (node (node (lf 1269899) (lf 9371756720948718764056) (lf 1099005860212703288) (lf 1269899)) (node (lf 1613893) (lf 1144030862041055296) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 138005219770486) (lf 16443580645) (lf 16443580645)) (node (lf 3440973) (lf 891795194289324054) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 134152230699040) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 8265060165114212745244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707800064226900869260) (lf 698139315632504846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630382) (lf 882780298319167496) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 81000834017453136196747268) (lf 918828892922937388) (lf 140748494667812) (lf 81000834017453136196747268)) (node (lf 93091568025198314593337380) (lf 123158993305676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 129752774836256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17181884648) (lf 891789696731381772) (lf 17181884648) (lf 17181884648))) (node (node (lf 7822122132367603810436) (lf 1135023667417153620) (lf 127555160834104) (lf 7822122132367603810436)) (node (lf 1466523) (lf 963869282075672628) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 134152231018612) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 792723704303091732) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777241) (lf 8265042148516679974936) (lf 1044949475913433156) (lf 53328528777241)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1108016360619688046) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 747680005273993238) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 1008895937198424092) (lf 140750642249760) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034097868) (lf 1107970730014720014) (lf 15034097868) (lf 15034097868)) (node (lf 9224480056519836713138) (lf 1153029265873731592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 385039) (lf 954870335466537012) (lf 140751448342564) (lf 385039)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549285556453179416) (lf 137999715598372) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445872513900345131196) (lf 7305586271203111387150) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782161559) (lf 7526974227183351070744) (lf 1098987172541661254) (lf 118209782161559)) (node (lf 8389107741) (lf 8265105214304626065460) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668560) (lf 138004682096696) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359023) (lf 9076545763175022510100) (lf 3359023) (lf 3359023))) (node (node (lf 3557138469) (lf 95667980976156) (lf 1098992671576195142) (lf 3557138469)) (node (lf 7047028807) (lf 698140414741495816) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 9002677715489687502856) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 140747555143702) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 140753326932000) (lf 11208351879)) (node (lf 131404458762415) (lf 100067638165556) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433429) (lf 140754333892628) (lf 7852433429) (lf 7852433429)) (node (lf 16443547861) (lf 9076870015751124008968) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 112155286855744) (lf 1071953479478394918) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9371846803936382615596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 96768164585510) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 882802293517877262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214797333) (lf 6641602569237720039448) (lf 891820483057057848) (lf 2214797333)) (node (lf 139650796011694) (lf 9371909859828724056118) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892515) (lf 138002669551686) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 140747420925972) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 8264916049926136627228) (lf 1099008065410072684) (lf 100617059360903)) (node (lf 128106595131529) (lf 114359612276744) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1062924286098145288) (lf 68726792233005) (lf 68726792233005)) (node (lf 3449251) (lf 9076861016248450646038) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1044926379994693664) (lf 1204357)) (node (lf 1400875) (lf 954848888547180572) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 882790748511567884) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040495) (lf 8707610875103090622472) (lf 1040495) (lf 1040495))) (node (node (lf 1006739467) (lf 16912449603) (lf 1062946280089419812) (lf 1006739467)) (node (lf 12282388627) (lf 14362001472) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 10402332704) (lf 7986667543) (lf 7986667543)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283283) (lf 954875276826345539) (lf 9076689888258703278118) (lf 117110136283283)) (node (lf 417835) (lf 7896161322331974303790) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 107763951951940) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 675621311724306452) (lf 3260685) (lf 3260685))) (node (node (lf 85837127537679366701088780) (lf 7896026202248525037592) (lf 1099009158747635768) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 1135030259721961536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933)) (node (lf 3359055) (lf 1071939182068498454) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 108856349229088) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 8265096193911231774748) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7449698375) (lf 96767426281486) (lf 7449698375) (lf 7449698375)) (node (lf 24696963180) (lf 1062924286098341896) (lf 24696963180) (lf 24696963180))) (node (node (lf 95118293049477) (lf 1008913530458210348) (lf 8707745998485074772004) (lf 95118293049477)) (node (lf 134702322573461) (lf 123159530176596) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167561) (lf 138005084799008) (lf 5839167561) (lf 5839167561)) (node (lf 2072827) (lf 8560172032700990390284) (lf 2072827) (lf 2072827))) (node (node (lf 7822230220957885309060) (lf 1144031961552699459) (lf 17181311032) (lf 7822230220957885309060)) (node (lf 2056347) (lf 7527172400960118521908) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 138001863180344) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 936838892378947604) (lf 3309861) (lf 3309861))) (node (node (lf 4362346521) (lf 8265060162915189489688) (lf 140751448604740) (lf 4362346521)) (node (lf 127008023060679) (lf 9372081008709192351820) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 7231763262812585050120) (lf 15638257831) (lf 15638257831)) (node (lf 3539291) (lf 96767090032662) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764803079) (lf 1144003926019784732) (lf 1071965570347876384) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1130494775867523092) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 8781541966586139164680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11678113926) (lf 1135014320561684532) (lf 9076861023945032040484) (lf 11678113926)) (node (lf 93696104730989123407855638) (lf 7527091331768779194412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 78069083930638) (lf 2089087) (lf 2089087))) (node (node (lf 963853893275631750) (lf 94568200896536) (lf 129756332163180) (lf 963853893275631750)) (node (lf 12684992669) (lf 900819985864589366) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 891820488761327684) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 1044931880506163220) (lf 3391797) (lf 3391797))) (node (node (lf 99517413499013) (lf 109961632350236) (lf 9076843028238220197958) (lf 99517413499013)) (node (lf 4899512329) (lf 738675560167014408) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 675614714654539784) (lf 15906726091) (lf 15906726091)) (node (lf 3482023) (lf 936857584211116054) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 1108019656671526944) (lf 13356032135)) (node (lf 131404458745999) (lf 116560312827956) (lf 131404458745999) (lf 131404458745999)) (node (lf 117112149942421) (lf 96767426347030) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 639588115048153100) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7748434236364146507923) (lf 116561319460928) (lf 882796790993584166) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 8265096202707324796972) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 882796796832153638) (lf 1728667) (lf 1728667)) (node (lf 17249050849) (lf 1098956382189060110) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214797321) (lf 8264916047727113371672) (lf 140750642249784) (lf 2214797321)) (node (lf 1441187619047702560) (lf 954873077803057216) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990851) (lf 1130533262130511942) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 9076680871163843870740) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981531652258) (lf 810733699129049116) (lf 9076861061328427384936) (lf 1035927981531652258)) (node (lf 1044945627757707400) (lf 1062934733338279944) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900154029) (lf 6125057697579801018376) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391869) (lf 1153056754604359702) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 83567380529176) (lf 140748628738080) (lf 1204359)) (node (lf 11611234443) (lf 1144000075715313692) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 138002669076492) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 882802293115224072) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 17047249022) (lf 140749300858916) (lf 13624270987)) (node (lf 31339638579237) (lf 112163608428616) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 138001863180320) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001717) (lf 7305658327697637818380) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516071190661) (lf 1008918473160097859) (lf 9003056034351061729318) (lf 99516071190661)) (node (lf 1548459) (lf 7822239241346715402292) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 13960085659) (lf 16980353237) (lf 16980353237)) (node (lf 3195157) (lf 81367618813972) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 918817891968090136) (lf 140753863868472) (lf 103914386137229)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1071986464089030764) (lf 15369543845) (lf 15369543845)) (node (lf 3539279) (lf 792723704437309462) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9463472261) (lf 89620667170844) (lf 134148203675680) (lf 9463472261)) (node (lf 103915728511141) (lf 9298167905236374257692) (lf 103915728511141) (lf 103915728511141)) (node (lf 1504262754990112838) (lf 1130511268139532302) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7986913395) (lf 140746615619592) (lf 7986913395) (lf 7986913395))) (node (node (lf 774704907278172292) (lf 954870335063883822) (lf 8781541981979301953572) (lf 774704907278172292)) (node (lf 134702322458773) (lf 138552827412566) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839069209) (lf 17181138976) (lf 5839069209) (lf 5839069209)) (node (lf 2072701) (lf 9076861010750892507148) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238889312274) (lf 1144052854756982908) (lf 1062957276011003972) (lf 10256777044238889312274)) (node (lf 4362575917) (lf 7822338320538517733428) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 16846028856) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 9076536755975767752724) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 9371900836136794882072) (lf 1153051260133146692) (lf 303139)) (node (lf 1035945575462789314) (lf 9372081013107238862932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 5534689829625983565832) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 140749300744214) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 129756331606048) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 11677466670) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 137998641856532) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101521842143284) (lf 1044949471886901256) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2214715401) (lf 963877534855512118) (lf 9076897052742051069988) (lf 2214715401)) (node (lf 105015642742935) (lf 954857684640202796) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 1130531060825522212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 1107963581577822222) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963870385950048390) (lf 10201071640) (lf 17181573296) (lf 963870385950048390)) (node (lf 4362592311) (lf 1135007169977516086) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 882786895388934164) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682631049378) (lf 123155772080156) (lf 9076870049835984470086) (lf 1026919682631049378)) (node (lf 114912455614661) (lf 96767426232328) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389501035) (lf 738665108095631368) (lf 8389501035) (lf 8389501035)) (node (lf 3277173) (lf 1153030366324899862) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4899151881) (lf 13691805772) (lf 7231871364596804927524) (lf 4899151881)) (node (lf 8781505959783715651726) (lf 139650057355316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470204565) (lf 138002669158422) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390102) (lf 9076473701182937939980) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46731190542357) (lf 123156241842240) (lf 1062940778772758566) (lf 46731190542357)) (node (lf 35737953542169) (lf 9298167914032467279916) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 114360350629926) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 936856484162600974) (lf 3219847) (lf 3219847))) (node (node (lf 84122707067016) (lf 7822203197156533583896) (lf 1098987168514752568) (lf 84122707067016)) (node (lf 565315) (lf 954875276826345536) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 140750776918086) (lf 7852597349) (lf 7852597349)) (node (lf 3162439) (lf 1062963871201722388) (lf 3162439) (lf 3162439))) (node (node (lf 3825524773) (lf 7896017197248293535772) (lf 9076897093423981297774) (lf 3825524773)) (node (lf 15772262603) (lf 1130537656016338952) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 7305649318299359805448) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506557) (lf 882795691481792544) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 1008913529116033048) (lf 13960085536) (lf 1335435)) (node (lf 1417261) (lf 9298059818845317169180) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1130533258238197772) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663206) (lf 1062946278210371592) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3020136461) (lf 94568939257900) (lf 1044925280483213348) (lf 3020136461)) (node (lf 64325255864357) (lf 138551887888456) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 13959913504) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134952) (lf 114361021595660) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117108525670533) (lf 1144026468625399884) (lf 1153055656166457382) (lf 117108525670533)) (node (lf 1564843) (lf 9371765743541136310324) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 129754184507500) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 1098959680723746836) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873420) (lf 1134990677303099416) (lf 8781541999571487998020) (lf 990895282651873420)) (node (lf 7822338331541218279556) (lf 9371909869724328706120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 1108015261108060268) (lf 7986864231) (lf 7986864231)) (node (lf 3211609) (lf 8560027923010472411158) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10000375941) (lf 900827138327379996) (lf 114362363183136) (lf 10000375941)) (node (lf 130304812916909) (lf 98967589650476) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085556937) (lf 1130531059349127182) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 8707745983091911983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980775231620) (lf 98966985769012) (lf 1044949473765949476) (lf 7527046286980775231620)) (node (lf 1098977826827436180) (lf 139654889193596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510157849) (lf 1130494776941264932) (lf 6510157849) (lf 6510157849)) (node (lf 14020088513050138345532) (lf 792714907807285262) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615582834835) (lf 6641530511643681980440) (lf 114362498285638) (lf 100615582834835)) (node (lf 4094074909) (lf 9371864822732938641460) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 129752774836280) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 9298167903037351002136) (lf 1153055658179723332) (lf 1368227)) (node (lf 1035945575395639430) (lf 1130480481410842632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 666607515399782408) (lf 1908841) (lf 1908841)) (node (lf 3162467) (lf 1044917583901818902) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 17181573152) (lf 10134560903)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734814781461) (lf 1130533258775068692) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 8781695088973470040072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 149535728959496) (lf 1144014371850010678) (lf 891809494383247398) (lf 149535728959496)) (node (lf 1107989974220161190) (lf 1144008871808335916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 1130534359360454692) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 1153011674090078222) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759301641) (lf 117657945423896) (lf 140753327489132) (lf 31337759301641)) (node (lf 8523341871) (lf 9371846809433940754486) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 1062930883168108564) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 7379472334386467536924) (lf 1153056757825585222) (lf 1368103)) (node (lf 114912455614601) (lf 882790748243132424) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 882780298318970888) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 1107999867609726998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370117) (lf 14362632278) (lf 8707610890496253411364) (lf 110511187370117)) (node (lf 11879694508) (lf 116560447045686) (lf 11879694508) (lf 11879694508)) (node (lf 1098995421161226388) (lf 1130534358420930582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086115580952630) (lf 1062926485121400844) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 83418980840616371656237074) (lf 139648916504640) (lf 140748628885542) (lf 83418980840616371656237074)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 1062940781927301158) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 8781541969884674048014) (lf 3326211) (lf 3326211))) (node (node (lf 10268868744) (lf 7379508360984463310872) (lf 130855843250232) (lf 10268868744)) (node (lf 1614019) (lf 1144026463994478656) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 138004548681836) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 9076870022348193775636) (lf 3342663) (lf 3342663))) (node (node (lf 7046897703) (lf 819740898383806492) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 140754333794312) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 9002749773083725561864) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408255) (lf 1071946878649925664) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p35216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d3e26f84d906c61b8a78bc0370102005405d415582e605a478b415182aa005c0a852d38d164b4a9a6c1bd008207529a5c2f905d60bd44c45349a6923c5c0b18f0ca69305ac0ad8f84a68f038c09253458a1a150a301c01d015648c22ffc6030ab217fa9a1c43f0a1e10b29a0c6ab0a0e028c97b85e7045a4cfe3fa87438f9e1d0a3a2c7690e894cf62cb81dca67711bc27a53398c1e1c0a99bc80d035e21a2910c6ad0c1e488299ac95712a60ba44aa533386c20b72998c0e3029d1d2e12c86ad0e953d6e0b881671eb54cbe0518a26a65b038c095532b82420af2994c091017545468a791510c524532992c10d264915261bf850d0a1e0e922a3c54909b2151a3adc8070ea70c443b4875a859f0b3c40087e70ea54c9e1bf8593074a146423b8372a64b14641b95323a6464c940da8956a64b2584991c1b1035e2a420cfc183033d4c8699081af035224ea990c95703462732974d2eb25d14c7e0c38183017111462288646a63b1de43eac7eb0fa94c6e04880c8a6331b6430f53178382085c0135315803215ca989c37900b60eb2988c72d0faf1f1c3eb530f85120cc2986c1bf0b6a15ca985c1bd0ae531966a4829d18c91e663f38798a6131aac910527b836e49ec0e6530786b20daa1c5c37707154c163f48776a607138427984248d771aac35d530180be020a74fc0d91d3d1ae635586b8a5ff1acc31f84f4a5fb19bc36452fb81c6049a060c3f509f6101205ec0bd001a030297cc515072210923d0c3590f414bde1a285e70d7d4bd619d84fd0a464bce0da92f18a760dbc206c7b90f761d92203c40709a21032977c6af0a2e198c36652ed8a0e178491052eb836206ac49d52e9a5d225240d4899ca5d3068c0d78a128d97146c365412f8d5e1b24365863d0b1a15ca094c129001e04ba045c08b00160222973c047073d1bde00e801701911bd600486f70de94b962e883fca5c301b497052e38d621a0437184e30c8d4ab629d86d7000f48643d94001800e000495652e18702127c2db83bea5bf0d9437352dd8b120e7296dc58b0b8d4b6613680cea5af098496ac1bf0b7607c2969c3630dc13b2613082631d9111ce236847309e94b462d781f2a59f06fc2d781f0a59b0a4419852cb8a2a10a2964c66b0d494b1e023812a8f430cec1b746fb8df61e8426352a783064a9a962c33724251b9e35886e68eab1f1c3aa52c3837e07b2960c4c9257f14dc22352bd86fe06f40248026988b113c27a47d98b1e10741d24101800a000408047178fd61c5a37ec6fd0fb1310e6228c4309e94aee2cb8049074149d63d887728203040493a84c6a5731e7c395c7eb0e554ade1ee92b58b5a4a92959c46513451cc607283308e031c0439852b1830e0262957c25f04ba0cc2956c4c724ee0e32955c7c70f414aa604b80c8a54f13d418d81a087730e041dc52a587020eea950c381254148ae15685950c8219c23c9d22b0f254a8e2e6861ea54316ec1dd529f8b7207ca0fac1bf03e94a76071814ca28b18a48a2529b887e150a905c51324154a661a7819ca52f047c0868026a52b042408c8026833b14640ce52938a2a11ea948c5b7251f0e041df528d8f3614ea945c3810b760efa944c1bf0b7607d2943c50f087e10923efc6ed0dd22e3a3c7c7fd0f1d1c663e387188f8b1f7c3e252858a1e109293ad2750e2d4a0e35786caa5031fac3b6527f8b7607ca93ec7150f691c1e38387928e7f1fc439f479ba43a1ed2382c7050f3549c60c19270a4f71dcc3d8872ea4f3131c93bc76d24eb1fac3cf520d8a3a4832938c51f24e11b8635886e0a4e7061c064527186a6067a3e4c7c90c5d49be3a887e70fe549b62d8861ea4d7085413952698ac615a430f52678aae156430f52658e4e1fda931c60f24ae1fee31887c98ff61ff43e4526180ea376a92fc1230736120a92ed23f0bc61fd492dc62f0f9b1c1c3e6523f868648fa92cd2190fd9495e356852d0c1e1b4292ac32504f5494e058819ea4a307040e18330a49f085412652138d5a183c90947338e661fa43b5524d87f213d2925c6af06a217dc366522f8d5648ba924c05d010a0034064524780ca032239dc70d06d91c8e3b087158fe21c8a384c70d06d51bce384871484271bcc39d821295cb0cec19b8ae48e9f1fc43a7524587060e1427a521fa43e18ca921c0f10c9211f2920c5e3045948fe28585e30d7d48f61449216a4770cec19c8a1ea42f08541a483308fdf060428581908e1b48743b047038d560d142f1862f0f921f2c38687030f1e1fbc35f84cd242d48e64e7895914d648de1a5923582260dca919c281049948c60cf819b069604aa917c50b0d7948b608d817e8c4f164c1d146258c4a158431340cd819a00540674767900e0dac385c70b0ecd1d36385874c8f7f1bcc3df85548e971d2c36b522b8f9e200a914c14302f91d2e40187cf0e95489e12c87c90e8f1ff43a3522581c6009a911c44f08f9488631786bf243f1f2c90ec7f10fdd486e02e80c8a4331ff43fd521789a210ea90ac3490491484e1ad852d0dae48461b7920f8ff61ff43af520d830602d4905c34f033d48261ac9207867206041b7809f0eca064c393c7090e4d48160c0809f0326036c388c7230fe21c42901c5250a7506760c1811503390dce0c1819c86e30dcc17f8370a403060427f8339035a06428ffc3f7084547f6178835706e1) (ReplayFast.packedGroup 6 0x1c7c1dfc05f007207b60ba808081131f940f6907b0b7602241ed90ab07820e0438f805f1e5e119491e876d0fd61e7c1df4f9d80be020238fcf9d0e3e016485987e5213a014476e85bb2116094603081bf04c207c2125c24b062e094293fc261211543169b5927709954306031928ea13b3e7483d80570e3f022484e93c3211606fc04c85bb0fca018c0f88263218249fc1628f9d213a058c9b190c5091e1c7a9b1c1bf013216ec3f2806324fe0e049c343bf877e131a91ec03326c5430e0318cd38b664a92668c5cd0bf1026604c93a719a23e743f2803900be02640ac808099a34e9404c477d8b1e4e4a39bc281242e0a0a38ec361247907ce3ae87368133022484e93c30fca01840df8089216616741bc83c701321df40ba8f9d091a0eb43bd87c70e3a33442dc81f3058a04ea668c7e5011242cc1e380990efa05d47ce848d0b3a0de41d6877b0f8e1c7484e90c5059604ea3f4c4db09411df60f6907b0fca01849da80988eef0fe421446358a664b7a04cc09905cb41ec0f6c08903fe427204cd0b3011242741e38f2f0b3a0de43f281bf00c202647ce80e1091a0b941d690c50ef616e49c740998fca01840df90b3275a02241e38f2f0b3a334c6688df92116431424593790efa1ddc3d887e90fc61e74263845b08ce119486190ab0b260dfc01e83a503da0b1409f867d004e18d414083f906fe06fc0f4826304ba09842b980990842174a0f6c7e5211601840df81ed21654eb684e8089275a4f0e0ff907aa75b02241e38f2f0b3a0de43f281bf00c24f0c86285b9278a3e7424683ad0ef64e3e3e3871d271e4eb29e2cf2f278643143f280611bf14f0e04483c709164de43bb87e90f3a131c23290ab0fca00f49e0c06101014ab629392aca53f020400680ca9bf306fc16d929e85cb0de417246f58dea1de23f2c0891bf2082484e471f82761f9438f47a58f4a04e23f2c75d0c1e1f9433d53b784c20332301c51d0c054d8e1bb857926c50da63918368a7630de49d853b3a5fe13d40758458a6f70904141528b80de4a2a99dc0e709e911d623a933a871b0ddc1c641ed83da0984131937aa76312341d653198b9a4c629d7c5cf09e94eb6070815b0271125e24e8496a70b0e04036849f07794db628a847ca17f16b41ddc381077502269b690bf0b5a02241e08381270a0eee03183baa70b4eb49c2907aa75b42fc9b685ad070202241e0806f07754e5e2d485c6a6db42cc9d693af1bf2017476e90bf26da4e5c85953afa1660f2404453ada16602241e083c9078637e4855939d807a02129b6c5a926d94e5e04483c3215642fc1e085890b8d4dde2bf84690ca91d5e3fe875706210226044937700de41ec0319385a70a37e29bbd37701114e560b48467098d4dde8598379009642749bb805f00c23e7483d82c70b4e058c9d65377a13a37e49ce8df900ce4e52863c63727113fee2c293829d1b15a431142e589260b2c1724089a17e4e5c6fc93bf011112a61bb816b2765120e1bb93b281134e5c6fc90bf216642742548e8d1f3a022404083e7007242ac797816b218e120c83d4e8d80b202240408ffb07ce00e48558f2f02c612349d744a9a13a42cc0ac8e8d07ce42ac25481751e5e4ec4863c379037e16bc0f982c505b643142d1848b276512a68598e8d07ce42ac0ac909d1f3a01642468ffb0952168c9bb44a986f20eb43bb90c70fd243143ce86990952131a7fdc2c5058e4eda746d09d1ff6021401b8e8d01aa422c76e92cf27614efe1c085ad07c20eea9dec1bf24fd4eee34882e2a77305d404353b7a0f64b460df92d0890742ac84e8f2f08ca4edc862869921860afc150898308ff11fc26d8482a76f169c1bc848b05924eca9dac03901014ece2328033098e1e7c3d187eb0f621db43f1838d0a9619f29d8d07b26ee169c02d848b05924de4863c77d0f621f8c33e8637218d4ebe07084650272131c3d2c71f0eba1e929d6c48d075a1dec3e3871d02754eae34884a6a75300e49d3cf2f02ce3fea9d2c15d1ff50e8e1bf83a2a74714640cd53a18ab2188a9cfc32504e11c6e3f4871aa72f4e5c85f539d83fa41ea9c9c37f00864e4a9c4c77d271219f29cbd09d03fa41ec9cb908aa7371db423287eb0f3e132a967c261259d4e662b28567004d4e5e9678261272b3b7406b8ffaa72710841d0441f883e104c27a4497892e13d29c8c14702f94e3e16281f2a71b1a042b942d9809e4de2169c2d305b20cc29c5c3d90b8d0efe24283be8f831fac3e08554a7131ec43f14773837e07ca37ec6fd0ee54e1e34883bea70b07f484e40bf803a02fa863d0c30d3a431a9c1c5cd0bf94e062e68622a6ff0874198467f832e04b233dc67f0a9a19ea9bec02b26d54dee86084351db94dde9bb90c4a6f30de42d1848b07594dde34d90c6a6eb098c967537384d20332119c23d04660cc29b8d2810ef14dbe2728422a6db10d4860536b86ee15fc231838c8953118c86144a7894e138c254536980de4a829b3c44f09494d9631e85930ae54d8e232838c85cb0b949b181388c4f0dfc313413586f20eb409a9363a6ba1dea172c5a309260eb2171c2e3063a0b929b0c05102694d7e005814e876f0e041db535d8f8e1c729adc06907750b0e344868b02a10afe1618315057d4d6628693578a5e150a93fc06f24fd4d5608a851908f94d4e21f9344a6a30cec19a83371595)) (q (ReplayFast.packedGroup 6 0x98413e541780920e8aa0ac58907c6033aa09c0491ef54e160239384819f010c067541188121e243d452d78b125052925c06d256947c62c1838aa3a716b48e951ef87c6171a8f4c3f70ba53c1614482e09d6f47c475b915d282e47bc00580091cca3c14a0951d387ba492a782cedd1e0a10d48f491d29d6f47c4a0892d71d6d506e2d685c6a83301ac7bd54178012506473252d780123994a0b91d325ae034c782541587b20e8296bc0091cca4b5ca0a91eea5af01a40048e650402446496b915ca82f002473284351e0a505c8f794198412462aa0bc0091cca50568ae8edd282744640fe918aa82300247329411219e080c8c55411a3160024732820922ba47bc11c93b6a81f0184043540d86960662a05c59503b55026144836105c1501e26c84a4a80b0d2492753ff828203ba9fec03b00c23dea9dbc58b03b14b062718542a3d34adc8f451b588ca0e327f3c66b08fd3dee2d7858b085b1dcc0f881db0e3a076209ac59703b500268ae813522324e8c8f893b71e0a002496041ed807a0f9404241398b2e0762004c135223201840048eb7006e02141ef91e8801304d488c93bd058a01840f68f7b276e3c14047802d23d20f7c92080850116121401e803b02b2051c8da90cf1fce0ddc0db805101c2002409c4135885a47bc9ff8134a0cb08e40ec4135826a017c042803b231607dc8674135885a47bc7f393fd03da3dec0ad80e120ca169c2468134a807056c9fbd3b1091a1bee37d877a8deb0384047802d06f21bd49d8539d80760752832c3c120ca47bc1e383cd23a646d4031939ca0cb0f049db8f0527ee46d41e191d300c6021401b8eb701aa41929fbc3c1276e3c142c493f9272e018c8f892c1886a474a0f6c03925823f9c02f81eca5834194098803923d24fdc8e984a7091a4b048f783e9270e44648c582e3058e2a02960d3f723a6123409884a723d205741e3859d276204d43bc877b00064a049558a9b07ca46d42bc838b07fe4b029fbd1e90072018c9fb540180c60f8404253fda3a64efe03193bea76f462c9fe91ef03fe4edc88c53fda7fa4ffe1f491e8a7fb0174042803b219e462c10281f723de3b7488c53fb87fe11129fcc03d07ce02129fbc3df01094fd6089834b0a3a0dca9f9c05d2635032e13480ca885b07fc8c54427884e13742164fa1891a3e829d8c05927614fc632c8572a7df12347cc53ed8df21ed29f5c28905714fa62dc81f0a7cf0a4422853e5843a15ca9f1c66b0cd20e929f0c47707494f7e2b085f8a7271a6c2a34f9ba7263e6a9eec66b08f14e062d49380a7b7138c23d53d9891a3e529ebc36306614f56955877aa7674de424593b2a7a749a434a53d18a221b129e7c7a70e414e6e9cd8768a79b16cc94753cb81ca0b9a9e4c50d08f54f1e2878422a78b15fc1c653c3807a4ed62c483a09f43122c7d053b38ef64aac26453ad851e03ba92ed25d21094ea628e819aa74f11ec2758424a74b13942a153a380c2494a9c9c48d091e42ea9c7c3a1073e164c23e538780c202129c2c4770c4d4d9603183b8a47f018c91f53638b5e171a9adc3f9256133366668ccf09e900269ae8008a68316142e3533d80be053a97ec0950826482a31ec6a90c7a1a9a97bc58f07414bb62d485c70dda499a973c05f01094b969339396a5bb16a495152cf8dda151a95dc5130335497e271847ca4bb42340ff9072a4a7098c2da81f0a48316ec1de523f8b5a0ef291ed245276504d602c8134a4631aac9765209830648c2902c6ab24b91ff61a192048fe30d149a047e7868a49023f0c1a92411033e1bf80ce8f9f00dc04047c780ba02023e1c37f26c91eee35592f68f731abc97e47b18a2a497a0c8c18103211ebe28e9252839b06dc0e641938302064a0cac181032906360c0818c831f06040c7438f86ee0e3a0f2c1b903c90eb61bc83ac8da71ab436946d58d5a1b52368c6ad0da11eb6355923e8d7b1aac35e46bf8d561afa36bc6ad0dad1da61e6923c8e531da439447598f761d623cac7bb0f711e2e3dd87948ebb1eec3c546ff8eba1bfa3d1c7b10f451e263e787888e731f3c39c47138f9e1c4a3c0c7e70f011d463f387508df31fc437c43118fe20c423c2c7f10f091e9e3fe87a68f571f1c3f045558f86155226bc7af09ad1ea63d584d68f4f1e9c26b47598f5a135a37cc7a909ad0c463ac831080131be400446ff8dfe0022944c183274549fe2d983b685b30f2416c524b87024d6a917c1bd267911463598450a4170e0c97246cb8d5e1b2a859c37f25cd1f661bf87d8a1570dfc96e509d8b5e4b6a845c183241503be0c280ee8c8f1acc32346df8d621b7a371c6b10dc51b9635886e483e306fc0f841ef837e07ba1fec38307f906660c181988337060c0cd41a1830606820eec1bd03b9076e0de81da83af06f40eb41d9837a07621cfc37f073d0e961bf83a48ba71ad42e946c98d5e1b22363c6af0d8d1b1635786c4877b0e041de429383860a4a22cc38508b107560de81d48d9b1abc366507b868e48ba1d0c37f07410e761bf839c9bf301ac6fc4f2f8b6e4e1276ec067259d1f9603792888e3f0dfc95d42e58a36492a067c4190741026622784a081130224859809900b641ec38f87e500aa3b7402f927f019d022604481590fca1c7c02f93a90101022604487e50e3e017c95082e48fd700f4043476d8cc61bc2044c7e50112) (q (ReplayFast.packedGroup 6 0x348c9cc88a70b0a171c1f4955b17ad4e660c281872731348e45380130022345c2c284e906420c9c27795510b8e0f7468992731a46173430f85730d02553c3234d23985e10d4691555d87d2171aaa8c32b0642061c2d485af0b5a348c1398d13086a554268fc9591915229e4538d1f1a1e00f45eb80492aa733041018d0a9a3f302468f88a709e6060c27084ef070e10042159553044a33040228c5308f6119404f8a22aab70364645555389c213cc1c3842b1812347c18c832b049a554aaacd27b0715555e4ac8ca6aaab5554024803d179d55565ef803b1991554e2008a46aaa3034461748a786320cac12684f3030a13840c38d1f1812554c6608225114e554421548a7998208940c28187114e100468b8d0f06fe009c0df855f19ce0e841f281f917ad554e18c832b049a22a60c2818703b206f42ae8026914f06140c388a71152009aaa8c37f10a6009aaa7c69d0dc51ee628b834d0f711bee24586fb26f155362dd806f284554a60da9528aa9702940c95549870a0e0425155478b1e163423c55458d6a174427a4fe789fe516a091c1231fcd550e938803f29f5550610d8276aa7f0dfc1c184228cdb13eca62465f8cbe19b42b9553d80ea037a3a5c211018e1d2aa9dc5230a4e2e323a5c35f0c321d2aa9cc5252a6f13fc0d59535aa5a54ce93e853aaa63164c9c283a32a5f02c40d0422f89d61394252422b845e0c04115552d8686027c0c9552b8a4e2a52a94c1ab1399549e0d58836aa4b44841e78e14aa47146437786632a411d663558758aa430d4c36454cf8a3e533aa7dc51f29f5547e08982beaa3b0cdca68551b9bfa4324100907eaa3316342fd95178ad219c2a8ac59503b9540628f9500aa270d9413cc6890a661b8a13ac279063e09d2a88c1152511539e1a594e6aa1f11343d347598eb21afaa74c69329d1543608a847aaa1705140be55098bca52f2a83c5310dda54161b286e4aa07144c91b5501822653eaa7fc6ef250553f63778546a9f70d4c1b954f986a649c420d86caa9ef0daca7ad20f0da953ce04d8408a9e316e40f754ef84221fc2a76d4cb0a8e143c22254eb80720212a74c14705c1539e0898198a9cb16440ec474d84b21d3421d547981e251e2a71c5070d7d4466108911881cf039c3a0c64308b11cf63ab873d04510a9619e828705d6071c1528741045d538684b915f29bf16440eb54dd8d161b8aa6dc50d288925664ac8a88a9b30d74a4354d78e8e0962a6ac5950b221b32a69c5e529895346108822c92b3256452281a9036a273c54e851329962a84a5e85130baa178c54f86ef299f0d4c94154cd8bc652f2a65c5310dda15123ddc5070f7553261a9819c861f0cdc187876106d60c24183822d05521d063a88740861f1cfc3a7830ea98f110404454c587ea1022a61c5310a890c3e116830f055153063779450a97f16349c154bd86b648e6307852d0f912566544923912b152ee29886e6a667079c999546386b61b5291cca89247206d454e523b85ea4c1a91cd23915422a2429886ed0a8a143c2898511152e48ec54f9463246152e62e6858d0bf1518e30286130dca0d9452c523982b22a24a5c89cf241a4a6454b8a990a0206d454e8513247251a419a86ef153e518c91054b983522a22a43c52d290d52de1a0864f0d7951963e4862f09aa51943e554b582f200dc973548d8a220d4429886eb06c64a0c37186e50bda5232a59c3a7094152c617a836aa95f0a2415e54ad89ca10a2a55c429084a52a62c783a28eb31d643fb54a78e121af2a52c36b29471c3435f54a18c1e1f22a4fc4eb0851527635f949b8eba100aa4cc11b08f952562899494a92f14c43758544a92b422c1b9803f01520414013526f868249bc35e54938b260e82a48c5b503dd523e2898372a91b16c4097548b8a62150a077c45301dd52260fc90e2a90f183c36b54858b22076aa41d2710a3e090494154818baa1afaa3fc113057951f63e68630a8f7113c25154798c920af2a3bc511288951d61fa843aa8e74e94214547181e20afaa37c11b057951b60338026a8d718443e4543d8ab650f2a34c4450a8d519e036929c8f931f2436b54658f0a10229e9c5b127a525660d78958a8c7178454b5461a67e08a2a2fc5b7076d517630c86d6a8b703d40c8526fa4de0aa2a2cc6d70f2610eaa2bc325049151562278478a8a704841b954518cca1b22a27c6630d91513633a86d4a897138c23c54458a5e1512202d4450809512607e8194a88f14342a2474d8e9a1e5aa22c7890e49510e2db83ba8ebb1d743fb544188f250fe02392f6a87b15a42fc543b808a0752a1cc58b03ad50de289819ea86b01b41dc543388ca132c95580330ee246d2a18c175266150be0b58465006649e41c6542d8b1650ae01d81d8a47f0f8491f522580ca4892a14c0e7004d509e0728292a84b00fc05d54178a621b8a9e2c46927894b662428156a317019c96c51198eae1cf41164e8d8ac63a32732c04103b136862ca81d680130024732918b1b4207f488c538b8b124e2a8aec597282d36866d0915c8c831904149467f807e19faa11c597009210b2a10c1f10e3a1dcaa0fc0450b2a0adc0ed520b80860e7a867c59700920e9275bc0952415368675b82630b6a4e8475b82630b6a07c400581ef0012399475b8da11b3e462c10190cf03b2076c11b823105120cc41b18624a83b) (ReplayFast.packedGroup 6 0x31ec0e28591105e08ec02280410052075c14a941d181655545ed8bc3177a2fac0b5876908ca1dc438c810303162f2a605cc3d1816034c60c4c0b8412034c6054c7b98f62fac5e981ff17b530f661e8209186532f611d93830bfd2f3e65e8bcf17a607dc5ed4ca399aa328c5f54cd98dfa4dda662c26319b131ee63d8cee997b331410181fd1979331667581f9198933ce69c82071989120e10484829803035c06c8c0099ab33cc67d81f919a933ce1008207197933be69c820119d5336621a8bf299472f4c0fd8bce98f708240fe8cfa98d308141048bce89072fac1018cd487a30f446348959090655a40df80612ac64a846a748a9828e05e2241c3d118d225644548483194e35f46c58bef18f633cc1e18cf72aa233ba63dc4e90906329c4548d7d1b1631a45f783d112b213cc27084ef03ee33341e180892aa23322634c8a90906329c6348d7d1b160fa467b81f7011131a61e88061037e06140c181872642312403f8026936710d461948a9830e22a490d8c3291530f442418183030e03546058037048202da241c4830016302466c8d169133164412281d88907229c01b89b3273222a41e88185030e31a401381bf09062262634c3d11893060c69f44838b8e061427484e1030e0fa42a18cff110e222c01343d19916328c1e8805f030a35640df8df90b5e4e8cab18cb10ee64d046558c950b3e0b141e083e118f6326c0a79431091605642418c4887a3328c64583d118d235666ac8c8498d3329c01c81850632060c19084e1064e13bc0df80610b5e558c3b982e10d320aec23c812c87a3328c6348d59190a06fc03085af2ac64d041f0817907a1356664781f71ab1362e66a81f719f535f66be820503fe32f26beccc503f633aa6b6c3eb0109328e6478ca3040a35666408ca7191534fe4368d1b835220aa67fc1832a51336620d931e915309144544ca7807620ba63dc4e909de31761f084a0988311ec3384c1d89d213842a14bef8b0a506a1e8c4e909de04c425184e108f6326c64a83d1189126ce0c281872ad922960c281870ad615b40134899aaca346a417c23b29c90f46246846502b626ca1e5cd7d07960f4466c882f17de0fa46c582051a7d20beaba83d187a200ec5f780412afa30721e8c899283e0f2c1e0882f1b1635f41ee8d6d07d22fbc027889918ba05a41e88d5908ca1a6437d8008913320bc6c5858b06320c9c62083cb1afa0f746b683e917de0f041e88d591b364df43b5930505b2367c3b892ab08c613bc270847918de34fc0ac81fd098e33fc2468898905f06f41e88d59079635f40c284e909c213bc0c3882f17de0f7c6b688a51b3611e42318ca718de01f40ba802718f65524ab54ca79afa0f2c4178bef114a0f446ac83df1ada16742bc81bd0782061418c8327030e317401991b50ed64c149d88c7b00be009c2ae8c41857a076a452c3cb1afa20bc5f783df1ada0f446ac8579078234fca0f8c5d285e07fc245848d19fe367c44ccdf918f520be2df882f1ada0e04abb9572905f0f4403985bf07960e9c1f743d19afa0f2c1f28bef07c6362c1048d3e87970f2caab83d1188201a402e882e87a30f446ac8d7d2b0a307406a8ca6905f35b41e48bee87a3555c1e883cf17dd0f461e58063078635b21e5d57f1b160f2c6ac83cd2aad0f2e1e58c1d2afe362c19581850632060c0c3837f257a093c1e8802724e620bc6698d6d078e20f404f88a4905f31040df8cff0656060c1908d9704f60954417809f11310f460c38185257a3364abf8d8b007a081c5f743cbaafe362c6be95851ab20f2c01b8bef07a2555a1e5d57f1b160f2c6b68381030a061cabb802719fe06f40fd8cd8879755fc6c583cb2aad56160219584879735f41e583c517de356401b958588324c7aac1c32b0632060c0c380b9017a0104124557f9afa4adc6b68ca72afe2562ac0c03f016d55fe1e48bef27f20f0c6ac557d81b2329aabdc27b04f955e601b8084aaef06140c381bf00de009aabaccd9040634fa068c26101a155ce67f82011b1503460c3806701a155c628583470d7d55be0d2880ca5ab01bc96a4d698e861d8a6aac5cd06420c9c2c2930d0d0a0b82617c6890941302664588a71812036406a8bd700ba30ba6a7cd4f079a35a26a7cd4f078e35526b4c3c31ad155b62ae855f004d55462c7803d07ca5542ab5c48d124122a601d88a8aad316bc9a05567807205e2ab1c185030e0dfc01e8026a7171ba43644c238cb21b22608c6590c8d303e2d6938a881b10349014c03981e30446118c03009e557e23286faa68f0c641939439268e22a29c1c319064e50e44548665268f011415e53198d321b8a5fec69b17f9349e1e783c91a9d343e2c78d0e9a4716c498c4d1f808e4d1a687c4172705330602783ac98df06140c18045024d314e2e6930c914f348c68d8d0b114e08245eb48a79a46346c68588a7037a31ba453cd231a3630244538d0b18a6322a453cd231a36229c68f83cd2abe558a629c171030a061c6298811004e00ec637c2051981314e0c2818309c213bc0c3807f004e0dfc2ae8d0f040a33040ed8c6f18a611ec0c58465108531be1c08d1306fe343c2748175283e046c63795491a4e12342318920aacb33040fd8ce6aac70f041e68d0f1a2e55862c79550aabf00f4687555b8ac217f2aa8c4170741348e6918d16aa9f118c4884d239812)))) (q (q (ReplayFast.packedGroup 6 0x222cac45599a8fa1d8aacbc6b106ca186c30e8c8b20321c74ac4959585de2362ac5d30b2b16564e2fa938383a217143349382ab17186c30e958aab230cec424850b2611562e1b286b1196e1c74ac4958b11b1563e10a83490306147405a9217049e0aac0d0530b8c3618741b286b1296e1b6498555878b1a1614352530b888e18141a495872b1e1a742e2958909de0c9c323930b0575563e64f95892b1b19a4352558b85de40eaac4c349242e49441468572ab0f0cec9188918ab0b1e24a62557f8a3a0682abec11b26f955de08580268de71bcc3b2557584e6559413b542586e650940cf53e5a4a24f94198557386ae2a0aab6c041276d2bfe1ac8afeaad701a41f7556580ce1dcaab1c19f06e600fc99455618e460dc257fc35715fd557e1468330974b28bc60c8ba485834d1c16042198662494410c8572aaaf03347669555818e2982aa9c0430749552e28e905f0836067aaa4c6430ae554c620d8446aa4314740cf841b203d43061f990c107d54b0e03092c2841b1c4c39c80df041a026c0e2824ea7372abc9cd89d6a9d318143735157888e455aa72c27f2055538e141902aa96f111c82f54a18bc6408aa4cc1210341525e90e949586764f124d7d3c5135d520e30e8572a8ff028ca625479843247a2a36c6a90d461714320473b86ae1ceaa35c70b06d9516e83d80f10c9211faa2bc2812055514e30d91e88fe30cec3dd87f10ff20c24a26c70b06dd50e63a1951ca86308642e95065808241926aac34b1aa9487e2f0921f278950762758422a7c30d2409080b503414f162f094e2a787046c23f539b82424df29c6c50b2a59485610a9214a7070e4c2cc537d872211fa9bbc7ad0a164994a96537585f60dc29b1c573260607a416f5347864a093a98ac24b049e0854140422b838a08aa981c6850d1e15ca95ec34b06e54ace051953ca55b0d7ca3552a18d5a4ab2920c3e926c526361e7898ca45f0f349cd4603801a180a67bc66b19ed33762c98cdca3e30d7ca2e4ccd8a3233328f7c36329d13f9e227950c834f069c7f3474b8a5a1d2a8dac34b28fd369e1a894829b3f0cfca2d4d9b8b1247ba109c033236906ee0dd82129a170d0c6854ceb86ba33aa61ac34d186930ae1a38c2a9817018c6054d97806a47c26c5c503296d35f61e7937c9abb00cc9e24d5980be50c26aac51928a5353e28894968f5f060c3d7441d8b221072072c2af01c9300e2c98c029a8b0e04abb4139809204e269fc51f2a4134e61f393c29a6b01bc9204d31809248ba68bc4fb0a75342e284954a9a07149ca504cff833e550c05d4cfb823e068267bc289265533ce1a3850b0e2a48740c8947920f533be1a6811b0cde0af2675c52b2899339e29883630dc533761ce851d2a613356282952c9833142460c4ccd82423316335847c997b0d3ca4a4c698d160b82630c2ef06e1311e00386d498870d6ca354c3d89b2138c61cc66b293130d633286c6986709cc13b809128d930b61a49457057530ae2858192984f17dc3654c198142064a33fc65d0ae51906343938c883b010412281dc8823104420e84f4832f0c1418187a8817f00fc0cb80bf0cfd0396072864098170f7cabc4c03808e4f82600c0350b060e320a9c05f01c605d40a94bfd80c216e4a114bf98b66187a5f3cc01180a034c6154bdb80164a92303c6070ced2f3e64a83c319352f1e0ab81789787019c98d4bbd80364c524d9c3e32ac126360b492b291330f5c02643d1a51a1afa026c4170e3d00a61e58029009a034460441d799ce07f468540d180822262026c3d12aa62f5a014c3cb0052013406883d1179d03460688605009a08ec417800b06560c84939957a81a301341e880d1179e16a42e6858506320c9c0de882f0476011400981d70bf6197c15e40d1809a263468181fd1a8901364c684f309c255a44d980d1177a01341c0806f07b20f74abb8d4504063374020842519792ef606889b3131a1a645de882f0476002c9a3404d936603444c6804d177903462d7925304c6006c0358d5503dd0136ab483c101a213cc27484e109de20bc0228bcb00164dd46218d711b4e31846ae8d45009a05ccaaf49b3978e16bcab483c101a226340c284e906420c9c27789b3105e08ec02280411796002c3b98cbd26064d1c1ee869909420b840a781591806034c6198c47187230d4613859f091612a24d9d56901a213cc27484e109de26cc6168bc317a70f7404449b3aad2263410189b307ba34d24d9c98d040603444d94bc7931a16bc16281ef04c61dcc005882f177a13a427793bd01a213cc27089b3040630b45e1c43519992ef666e82031a8926ce4d98d30931b2634ab483d101a213a42778bbd178e01ac6fc8bc309420f745f34bc3978216bc947937517e610d45f14bbd931a16bc1e880d117822ef49de81ef198a2f8a5dec3d102620c841938bfd05c126361e8832109c20c9c2778bd3177a2f1c5fc8bc302b62f6c5e782dd02f607dc163882f1796555423d846513192fe61e88bf8977b0f445de8bf9979e01144174bbd87a22ef45e78bcb809220ba5dec3d117862f7c5de8bcb179e20bc005869917b62f4c0c28321064e0b7c5fc81570592169424284a897970f4418c8327179e0af411d9438977b0f441e083c317de2f8a014c0290795120e5de80d5179500a61e880291816120c6794c0b97b631a45f5402987a2) (ReplayFast.packedGroup 6 0x1f863f08aff822653ecae747e195fe573c332834d19aa28e458895d515f2084404f833906de1f843b084f70e7e1b342ea822cabab28e419c866505ca57345d64cd5ab9e1ba4a7295cf0cca0d3437486c90a36136426d8c352b5617cc2f695d119aa574e42488470c821b7c350958d0b5215caae8c24501720aec00f8021063a190437155cf841a2aeaae6d5751831572e078811b03220634282809f15dd57262239030974b146c28b8ba484571b3415f85d5045539be18f824e97771ac43578bba99ab0334aaa8aa7014239ba5d2c339174a306466a8aeaab8b136c251545d8a5a5172ad0ccbb24a10836ad095c5051246d41a581130572165410681d9008229340d087f10a3a2a9aae3c6730d455716ad0820d067655cc1b78761243a29343dd93f5154d5686106959f949a4ddc4eb5597a6ee281aac8c21b066151aea358806820705141d884a681ff040c00180fea943136c275842aa903070c985420dab860832517cc8d2b8908361a495a106761adc14a82c3145e2e8410681132afe2eb42e0921e841b1adc14a82c317421bc410a83491472142ca408b690b8201e41065481996e32ec38e420d8676318417787610ec6083490e9480945f28bc35895a103061c7419d94a12ae60dbaa50ca2f0692044cabf833b2b2131be9328c2a945f1ac435b82950586568451795730e3a112464f4a2f86920cec1b78761145e0a24acb4a2f86760dbc3b095a1145e31bca02d21d0e2a142c61586bf01361754a024a2f86760dbc3b0921d0e2a1d8c35b82950586568410a8349120e03c408d87ef145e287450385030b8201e417786bf0baa0832483c33b2b3e0d24adc82bd057e070c14682390476241c30e861b2941241e1a4833b2b3e0af40e1958b2b720854a2995c70d0e19042e389072b2a170481955c7a5be1124a56c4d929595716645871ca467487438a83490a1633cc61586bf064a026c91955a1ab42570e19d9212ab43568455e55c18692074433482ba8de71bcc06e55bf81e21fbaad9c05d01095686ad0827f0d6e0a5436782c32b6556f62f18211045156ce224901eab4356f4144946d06920cec1b78761243a33cc4eb8113236a56ccad0557f816a55fa919c5d5246556f6066955515060a041778ee4ab7755d43f755b983a219a415f538d949a4e344eb55b782fe4b9e9738178ab6b113c9aa55b389ee141c0d080b5154d56c604d92caab5f140c90e86beab5b06141459216ab53142c1a395a9032156ae0e78117057d1d763dd875d28fd54be08e952eab53499483d55a7aa3a56963a18724ab4702bc01355a18c921af2acdc63711595666085811d004d56160509584aaeb1c8c1b7532b86964caaa3fc5070bce51faaabc021019151b61ac8a6085870b0c1409556a74314549224c6fa8da281a36dc28906c60b7c0ef955514c20d643d086130ebe1d1c12d462d8aae4e822e4c2bd057631bc19841f180d607c2161c62d157a29cc36d95990b92566436d869705060cec345957306de1d843438365058655d41928317236a565e67989d6a7070c9418b832b27c9409e064827a85870b0c80c8f8302c625823eec325062e0aea2e4c63506ca0cec35892df09c613a444585c92ae60dbc3b0921d2b2e1f74ac686a50b8a0a0c35285c30ae60874aba47dd8c9219ac9c145c9858a0a2417082df00d606fc0f4928f0506566cac685c90b8a1a922e4d3e50ae60c5c2e482770192409c8129029203a00342cf863706f2076433c8ff30fba06dc2c087c0ab3719a432e869d27ca0acc8109019040a3fcaaccc6db29c556361468646a7071aec35e85e30a062bba316cabd14e6186c36d93830db218b4ac385faa29f252417d90188c5b2af453993830db218b466cc5c52b1922b666c8d5c8c5b2af453993830db2453c30d861d0c0a1b6c1b286b12b3622b431686a4a943222c2b947d385760af402281d88c5b0cec2df8283294255f4acc85e30c5a1f2c3e9921d0e161afc630850316c95666568959918c122b619d86490cba22b42f183cb0d76565c3fc85730e162364457c35706dd22b645688af0ae5566e36c959b06ca0a2416f826d04c6079c30e86db07821a94a50815923de4a3c7669029203a01549d954a1a94225bc17d8075224a0fa470a559b86ca1b6414482df037e186c32e888b26c551b61779018a7070d949c1861b0c3a51b42e286690d51565e456925126ee0d2c423546d9116221c2b9514f8c0a1b6c19d85ff088e48c457585e30506453a9cdc5e315d54e0e146865d25c51b6e36d959728da4e0c2fa85ef0baa0cec358959b0d0e4b7c274871d2ae60dbc3b0921d0d7e1aec28585030c924e6a9c1d383067651b410a94530d620d94ac7959b0b861a1c96f84e90e3a55cc1b78761243a1a94acfc6490cd61af483d8503145d566e44583650d62566c96f86972b3b0d241b286b12b12190419381bd0575566e274959aa8db0d241b286b12a0a1b842749251111651b42f785f50c8151b6a82888b06920d9435884e924a21b8410a945328da1902acbc447193e565a31ac6890c6951b62ac855f0aba19a4a3655978d620cec38e957306de56463b0921d2b174f14553530b8516009a36dc3650d62181430e861b2616562c36c86db2b2e17542fa80292b12491428e9590ab2f4e0c35883650c361874acb82632b360c9c6478c8519620b7c1648a82ab37)) (q (ReplayFast.packedGroup 6 0x836161820d1291152e32b854b0ca5376eac88ddaab3f0d6ca435597866e08a2a41c61b2905560619b822ca71b1cfc1164e658016049a3e9c34d0fa61b32706c2bd008a0aea6edd5811cc92f0e13b8bc304e5322e00a800b01752d961a6866f0a2e1b32568c037270d120628a842b09d612024b7c4492061083e55d820d2be22b4410782c306c20a24141914f03ce383464595f105860d2cadf937f2c5e376c4b79022841f2af456895f106c20b0c548833b0de232ec65b828916ca5804526834b0ec2178c9bf873f20ce587c1074b65949a2a449c6834516c925be2f1896e96cb1c8cb004ad18586567c5688b55068a55cc2f1959706de35543b095af16c9567e10695f7068a567c6aa8a9112c22abcab982f10bc6140ca52494992920a0c80c494992922d54179899cac63018c042562fac3e1f4ab16c35d247158ae1d783f08447088c35d54718c9251c2b14c58b0b0e0afab13c5c10c6558960998ab4ac47113cb10c3912525587e2c685fa83a704740e982beac3b01ac13a546ba8d61b5ab0dc1c1037e09ca3f3c3450bc61f9c99fd33f0d75586615c960303b1585e2c885faac2b0a24334865d26c54dfe35a937eac27113cb08c515072211e2b07c5610bf55836b04806b04e1582e28a9222aabf1accaaf560984ee09c49c5c5b50ee54cbe28d8dd9869a19949c54c458a2a31126ebcde51bb207ec6eb49e7a65e279c0508aea92df01d44b756078cca1ba469f532f813e4cbaa97c51d069654bab02c45709e955de19b836e8f5f35541a581830a3a4fd43d786032aee4af248ac9151232009a090c66b0a320482732d6031cca0ae2a6ec36329b9580e15c85950579083e15d8331038a083c11441218242488a3e9c2bb0b221f4ab00c35b06dd57fe1088226abfb1c341b755fb8e1a41eaafcc515084557de1618a4cab3f0b0c7065597ab2e2b42772c20521c53836acf8aba9b5b36b477282031db537be7028def040a3832afac4ed09be11eaaf9d3cf1bba401c1009032abdf369c81555e98e4a1c4caf1c0c701b551961af861128c91c462ea94c481bf1c4406f55df8a0a57baa44c7cf134f00dc4d35459a8b24234a448e1ca8b3577c100820720e51726296945885870b0caf195f1041a1724161866505ca5722aebc51f24e2090436645c98b922524aeb45c98cca0854357834905120d8415d85c904764bbaaebc99d2bae1abc1a495e8abe30a04af155ef81ee0642af6c1fb200d57ae11c82b8abd31c7427080290baa199436655e780ba018413855e5888e407a999c1432665578e80c820d15220bec4b0420d841a2a42af0ce2521da07e484b55df9be207ec70155dd874a433c02182469cf7034c73d55db8b6a18820c7c0a1031d1ae628186b8abb30d1c60c55d785e62d52aeac3470fdd563622a86830cba5632ae9d017059240eaae8c60f20d9573e14482dcab970d2408e80af033156fe04087cf00720662ad1c7ed243233aaacecbd91a1a082468e558f80be0532a4ccd0d19d207f45ec53e18a324f82a2bcd4d1b2a08146725405990e32440ff8ca4a7d34fa410181fd1fe14fa66ec81f71bad4f3e9e781ff03fa37929e7d00f041237629a3c2ab06614a7e02e929e9c2743fc7098203210548ce1028ff085870b0c548514f85121a2c16f4cd58b7e2da25d2c34724652c4603093e8938301843b949af8152568a4d3c01501710b0e1618aba920f0d9458842c3ab860b0a40fc46322dd1b6e03a8e3685871b6c4838183041a0b0c3fc870b103e0dc2161c20d0db6241c0c182c3103f252440f871d143a1ac449a42c3841a241c14a82c301161b6c19d83710ec61f348a789c1135e269c35883652b1e17045b4c5d50c651b6e36d86cf0de2515a36dc20d16d2252417d89c10d161b6a5b4c2812031207e17d881e945f1464a4c4a1d8512570438e86b316d1281e1ab82f106d9241e48395c3146e26fe19c9212932303c45d2494985f60bbc4c84907957a26fc3588365120e0a2438e8a2f09d21a2c96f826305bd241e4df820d052a55cc66a876115760b0c4838949143a281c03b808b1bb9241e55d833b243a1c544839404a29f01d46ee490786720a5416195bf120d26fe106946d050240648a7833906de1d8491982fb137d33561b8836f0672281e4a482f1140d2eee17d8ddc976b0cec35e4aff8d261b9a106caff041a484c19c89d6975b14ac8f84ba5813606325b4c2890e3a0d8435a936295f3111c8c14a398cd6046c15f47e18b621a5233fd5b90cfe0afa115c349268e0ae2106c7e12b9e0834a808bb515f20cdc1a686651472027c1158761174a2da414482bd0576572c0e287250e86089c184836e974b19945da8af9147208ac3b08337115d08ae04f8337069a1c5439f8ba52b9608aa106d5cf069a199410681130a3e547c0d082450d9908363f095cf176a19941728bad2b5608345dd8a39014233545b4871d263e301266ac66505ca2eb419c8c190e2a1d844574bb5869a19943748c350d92136428d9505176a30567fd86a8976b19941a686e90d92146c26c9505088e0d9437186890c36187427b84db186a34fc3dc95ab0be65744ace95d3124a24ac48c8181067211340508c1907ea14a460a93ce9623187430d95888fc308343f08289157619941a68cef236a0af40788cd514722c445da833906b21414aba819099ab1ba4345934f0d91) (q (ReplayFast.packedGroup 6 0x38b684f8e2d03ee080c6f74e2da1ea07e4716509fa13e41f40fe8dfa85830d2402180470581438eb5e90db21c6082470156bdad7a38740ff8e14ad7b08040fe9126ad77019403395cead7307dc7f956b389fa13ec554568d89fa13ec5be530b8696060c928930b066159e63868370ac9b019402e817aabfb1924af5c33b2bfa2ed2ad7ca9329de2a2aac5c2ef14a92e9e27e84fb09f22e9aaaac5372645545e70a81691e911bce3798370a8a3005c005812c8cb7196ca2854e39a161c8cabb429b8a2e0a6aa5fcd3f297e533a9a7c58d0bf948d694a817e8cff47c492c93c48b4b1924b3c405380a6083499185a527ea455c029820d264616941a5923509b2044ca73888b2c9a0a0414195eb047254140e1861b0c3a19fa029d64d00a60d94140955495ef16344d7d5170bf1014e2d28af7241a455c02995af15ee16949068a731b4e2a4419a957315761c24ac54053a9c6014c44593232c9a1ac42d2818315ee0d3c928868b269e55541b98105135d538e57b85a500a60d3c991888b2c9a1ac40c1925105020854198828f135f0d3c345934f2d6a26bc0cf405380a61694a708af680a7014cad785a515ee0d3c0c1964d0d620a0410a833129c616949068a9114e60cd41b88761243a562c55d54e39a7e0394b4640538b4a2bdc02994e1a41a5792029c2812c9a4b4c30e861b04c64dcc3458af704a6014a57bc5a52d660d4ca71932314e629340e382830b4a425ca7081d52d162bdab5bc1c716515ace2d296b3050629cc52681c7212d5ad60a181e705c55ace9a6943b03311a862c2858d0d415ac608a81a0ac4b58945414fe78a323f9ab57c519033d555606695551dd507d603581f4ad5b34c40ee859108455a361a7851f2d1a533a781c4471e0559be906966eac4b58944b056ab8a3211eab51c0af022206622d2d6a10b493a7e74f8e1aab93211c0d488f68b4b16948155549801a002c06453cf80760202767d2452a9213d273dc5930ce11696b26828106ca094c10696a32d5a1b8413182690c361874b558053ac9a1b8c26c84e304f2083436782c505be0b8c0e183150522014c2d28c2725065724223823b188302240fb900c80a7014c11c8c41279e162c2b9801303b531067678e7b1bb9014e9f480528b4b017c6ac86a70d464fe42c38c4080a740e48038ecf1fea169402981f903f607946ee90330e6a48fc3d5902f091619eab56d64d041a1a2cb55d5af20755aa62f986610d8d5a8e14196a1205528de51b81a9171d5936b268abcacf714b4063967aac9b5a8cb2694cf0baa52f45485449867e5122b26d6a12c9951262829448ad4f145c23c56a395765934b5196a1241a2a4419d969f154d5a962c68670ad472a441ad82cf14995a2e28e81112d155a8654881a913ad1d9e3b38ceaad3f183c91855eb822657aca73569d8ce618c42df86a6ad3719aca37538da71a1f2ab4cc1452d2f01740be564dac9a2af2abfc34f2afd5936b26965b15215a5610090ec99f714641a780af19f55a4e05080df18315a4698d9608ac7f07ec72b4221867a088414f82972c7d5a3e0e38ff2ad1b09040d042a9866a0aa2b45c0b103355a2619a833715915a1e120827ead0b1d7cb41d2192b3d5a0619d86beaa8349c4aa18cff26525502b3fc68308aa1282b3ec38922d10c46108833d062159ee30c9474acf303c41545677801a00740955675a9f6550c09555bd8bc60d1490e95bd09a61afaadec211068a1aac39f8311052e56f29cdc6910d4533469338cd097574bfc3384af7a7362eac2f28af6a73717849cd4c2786a2309a6cfc2f72ac2367a611c351184559ce1a88330ace34db42759668ac67025cb3447efac661fbab34c515085659a421450258b2217e2811d023204a18a4810566f888e3b42b36c68926cd59ae34586e6acd30e4422456678d264d9aaecc3472bb1599601f8124acc7191422b8292854f0a1c153546b86b651aab30c3df0105199e23d847d0cce0e82b2fc44920bd57362b3856d0c3d49be00e800f017104ee327850301f249ba09bc3392b99001609d8005026d597633182e4ac871fbc83d80f12c85596e19a9212acb30d049e25265ac3e49946c555e986720284af48c18acaf0bdc1b48d9eacab1a44353544f8a2e513ab29c0370171594609980faac9f0a3c170564d841a29ca9f8c51b27e1592e33186a2ac93181413d53f18be219843624aff86c62bfa365c51b0d961b242f585f127e1591e2d68572ac8b198c354429b8cc61b12113c29b044d590e3249222ac6f0d1cb1b564186ba0b3e2f1923881f70d7433a82cf19d503ce07980fb0dfd58fe3a987f90d7558f60f38270ab0b56143fa563b8b16076a228c2910cb6114212dc03b03b5095e12d830904ad58e6348814727764b5425356378e2a48743f782a120f558d6333865b290558ce151907aac5f199c354561f867e141407e8190abef0d5c1b655d9abb249949e255f1a43219cca3155ed8e2a064209ac049026956bead78b1b05ea2d52ad7c2eb05de2ca2ac8c00f002e0202a28c6670ae5252612682490082502a161c3df0945083e00f801101710836161820f1292147c10687d3851219943e94e79abda40ca6edc38506fe11e24f3c34d28a1252616195f1041e1abc1a6820d05120d844a482831cf2279c332851b0fa5252632b80b7030e376a32bc041007e0ae2329c4471cf9) (ReplayFast.packedGroup 6 0xa245ce81e31746570429582fb06b62b94a7b443396660a6cb0d93f116622b0c59785e523e9078e61a82bf051226a45ce8ba301e25704a8f8a390a5627a450f8b9928c614143ff871512b206420dbcb5d186a2c5206dc5890b0a162c2e285750d3216ac34d85bf01b62a2421981b714360bbc58a41b78d361a642e2858b0b0a1624544833b0aea19cc17a81e322de465c8c690a706b60ddc32585e10bae06dca588d970ebe1dac90c87bf0c161b4a0f1c4330d3616ac34c85c50b1616142c48a890aea0bd4897916f232e463485383770c9617842eb81b71b2e1dac3df89a521fe078c4b5848515cd2696ab293bd29e23bcc8bd8263086a464a4b5c1f90b4e38dc91f917a886717143458691151219cc550895929ea2a6a06dc57512d626945a782bf01e21f7414a86ab0ce6286c17989952a3e28e45058b6f0302142c1a391f50bc62b4c1a4824f01360654390872524321c4c3e680db0d12495c5ba40db96e2113429486310f4e10cc4ac80da934b1a441448b712b820aec569975f0bc6475488d848d1bf23fa24b5c2950aea19cc5008a1b05de0bec4c586910d160a244d289ab2b820aec1ad852b12d60d2c36a85e3128a1ffc90e9570943745bc8c690a70bc2178c01a955894030afc07896ef2a3e28e450083571436256419d95ba95c348040d6957494372864177881e9403286c5708ae30bc62d7c4ef8a01172f0a24ae04b5f89fa48040d68b5b8e2a1ed49014ae795ce1a443458b9e95cf2d643448b5e95c713f419d86bf23ea1fdc50c872724012b865ad8b97051247d4ae085e315c5286e3398a1b0d221a249318b5e94372b9c5ac8a1b0d160a242858b9f2b8225641ad972b15c12b9e573868b0a622804372860528fa2564aea547da8fa1c92573c55b0ce61a5414495c112b253d45738b9b0bc647d2a7ac35b0a5653d4b0057698a1e5112bb3c50f2995559e34c858b2dde17142ad85ab0d36143ca6594452ace573c34a481f903e465abb1c3c3079e5d8abb2c5890b1642c4b9783cf247e3802bb1ce372ec30eec8bd575f86260c547978d3505b95d3eba7974caebb389c2318e32aeaf143423c55679bf2559c0be5755878645dc7ac84632ea9444688883c3220d5d460be8f2f1bf25d440fb9756aeb707dc70557599c4e0f0c71457579c120f0c703575585462d0aba9c401044a2b12ba8cdf5078637daba7cf2f02f947b68f68e46ae9b0f3c1e49167040642a2ba5d74b1c0207dc71b574b9c26391c69a83c31ca95d2627584dd08f15d1e297947aae67138c2a051e7a3ce118c8d451f5ae6647d2ba2d45129d55d0eba18dfd1c5e07dc7075743ae86080c0fe907eae8742840fc90f6ae8305c46f3573f8406423a88fc03503ee5cfc88f872f08c649d41c7573f839a07dc14f911eae7b5cbc88881f722f5311e2938c46ae77145423c5739806a118c14f927aa3db42c4101916ea35f02248d791ed2e6e00d4231927ba4f60e3ab9bc08923da0a7c8c1511ba31a43440fb911aae6b1a449de50c588c64312ab3d567270d399600b8e64ae67118c8db57318a1a11e42718544ae5f42f41e190b0ae5b1bbc69f55478a1a488a91ac00d001601fc91a53afaa8e17e435a93aeaca30a1cb28546f851251bab95c33b0bc6528cabb56f38cca5bcab94c60f240618bc3e687b6ae4f0ba41b5572586ca1b82b91c5ad076d5c862f591e88eb71ab4108875b23e15c7e19f8190ad531c2c1b855d786a2575a0c7c509031d543628c950c8c07060c301561b86a25aa2a29c21d28a551761af945c99ef0d2c67b41a7867e069a195c32b0052175418c824c9867586c619475986761d6237ac0550de90f4627e83d0ae3b12b4551499993322dbc25d8994933312fc25c899895fb0d7457e436986720da2a14c6910941048e3358ddb02464f74a14847eae372dcc25f899eae3313f427f884cae2f051c9d557158d2a1a92b89ca7919d62a52b88c4b3097224821b4c36903254ffe08393feadbf1624b6f570f9c2e43740fe9120ae1b149c2918ab8ae17164c1d2570980d64cc2b83c7b50a755c1600a800b016d5c0e2dd8572ae0312b455856ff951e5bf62568a8cadf725cc25f8ae6aaa71084aa956f99bf21282b7bc20703f2444a160c2c1073d5bd627584dd08f95bce1a686cc988f311c29d56f196ea12e45c356ef863a0c4c15d56ed8a4e5bae1ad92f0add3007400780baadb706f4b6d56e78a3e1b32b72c35b25415b8e27e84ff143d28be1a58a2eadc30914a8f5599ab320dcab6fc04307455b7619c8192adb7070412456d989fa13e44935601867658029ffc45727fd5b5e28f9271012233fab6ac5870b160aeab69c58907455b4627e84f917095b3e50b80a116fd5b3651984bb12995b2eb658999096a2e02b65c4bb095a266a5d8c35b2bd526ee4dd89b5096a2ec24ddc4bb095a26ea3cdc79b0d795b2627f84fb09f2288a160c0490581197e1a6865f0d993a7e74f901ead8f02844e253ff85164ffab62c4fd09fe13ec5144e799cf23fd2b61c2bf057a0d240ec421986920862b60c4fd09fe13e451856bf8e2a342aac1c58f0739554e2c79552914f560c45349e986720cdc19d89e89cfb3b4473e80d31bc55af603193d78076021287ac0a3013e274284fc03b2b6538b6358828927ad37be71690f5213e07ec1038deea1eb38b410481ff1bdd427e6f9820120e9))))) (q (q (q (ReplayFast.packedGroup 6 0x1f026cdc0d71949365630f8d989aa336446ab8d9318b6269e31b89a6985b1ad435983812e052e8e358861e973f364c34b8d94973b1acc35885b905b61a525cccbfb0d362ffa5c5c6b50d660e04b234b6d965e2fd25afc62900112d763148b1d1a852d263148d46967710041c54b1d8d6a1abc58e4b338d6a1ac45fc4b2f8d6a1abc3148bf1163b08ecb0b4b09859a31ca577caef17c20f246a84aef87860f3c5f24aeb878e34ca573d5292d412b961e383cd1aa12b8e699805b19d92b2667c805b1acd2b0e35a86b3037a0dfc2cb85729537457421f90ce943f01849eb4a1b8b26551a500c5e107a127a6231857f0ca926a624585a30cf9269e15088ac934b375c10382011fe125ae0d48c1884b30d641b7830104b1241e30892a08fab0d142f183d088671ac448340bf817e10ca3e2c34d0a225302002c48d000907362c1927a806300c42c081cc8a9b4fdc246854d098e19543ea879e8ca3017c01c93b88c17182c3288e54893b1274a2f476f87821cce03d84328da7384c0fe81f71c0119461e791a48c170f0c1e48e468b430fdc214455183ee43b206dc0db0d3616ac6cd91828a9708e409c40db8d36036c897450582c2123426340db8d36036c8c144bd847255b2219c5ab0b8d036e03d85ab0b8e1a6c8b78699232e10cc71b8d7d0ee24aac3b5930501b6207c1ee917b097a072c26390ff02c237e47e344bd9c6e12347e38df921fe07e485382831c6e08e475580d9207510ce34d807b0b5655748c141cb8b4e4c4a0e4c07b0b56557206dc69b22de16ac1e0976280f702fc2c4858b0b8a16ac34d80db00f647b41e783c32e96380434881f71c263954037877280f7036c2c4858b0b561a6c03d90b103ee44f48838edd2746270477d91bd0d2248fc21a91a480f701ec0e485e30bc2036c05f85890b1617142ba86990b561a6c1e191af03961a444e0973d223e420c79780631816474c66985511d263b7c7d1805721aa00bc16382550b420e3c39981e483970f0c2ba923f2eca5ce48ee41c9817e16242c2858b0b561a6c8db911b078601843b991d50d2248fa06dc0bf0b121a6c8b783cf1c6e02fc34d858922de0f0c2e285ab2ec101ee06d80bf0b12162c2e2869b086607240e586d31e5e38dc03d817d133d072e0e4843301b602fc2c4858b0b8a1a6434d8505133e5c6c25e81ca8a0b5d3cba841c981b610cc0e48505017e16242c585c50d321a6c0458281050608543058b8f2e62152c5c28b2b05d62d5c34884af1715182e25c84b3170a2e2c51c869116560bac5ab4505817e16242c2850516fa182c2138037280245a41e191708c1716242e286990d36207c5c297310891141605f85890b8a1a6434d83ff0a0a51a42254505acfa45a45c283c308fe45c401c940083931a6c897843301b602fc2c485850b161a6434d81c915ba30b459582eb16ae1a445c584af0966072e5c29731171d07262c58589017e036c219860b0392141459581c705d6421c5ab83c30d2248fc84441c98b12162c34c8df103960722305c203079e421a282c6990b165bbc3ee82bf0866036c05f85890b0a171401c8505010e28e40ba8b850c1612e45be9567171d182e2f28389226d141602e806300be018413895cf16122d5c0f090df07864372219c69b0d3217142c58589017e036c28284330c16207c2a882f505de07dc3288039270e4442328c0bf2c522c7434884af1691152e2e2808b0b0a162c34c82bf0692547c08b8175049e0214ab389a68867207c2a882030865141634d86990b16162405f85050aea19442a546fd82ba373a36dcff5200e07e46ee46d3ae9a5d62328c69b0d32171405f80db0c1616242c5972f0ca200e49c3973d22220f0c0fb916e8ca3162c2c4972f2c5211fc5a182f52eaa45ba305c5c5217d17a601a81cc8a9747b41e78e011c6e39b401a82f50a964c440e645058b161a6c10f85050bd20a0c0e4c0bf0b1216142c585c50aea1a640e4913722525cfc1e181f71c3e450c8729735247d07260e481c70bca0894369860b22a6194489946d3aa4a080c70b8e210ca30e3c37e854a8c17182c8908e9b03ee00dc9c390dc8c170f0c1c787710fae152c8a38c0b1d4917a614190968aa342c423190d88a0b162434c869b08824594231913c8883087c1414433a3da118c73641cb9c2e118c71041b7a256118c89040db817e16242c2858b0b8a1a6434d94cf186a0a6cb0d93f10d8a144406d81b7039612e422082f50865110659d83890bca0a0c89b41cb83962cdc2f2828322bd072e17a81c7214d06de0db89e315de2b1c0d682f5207506de0db84b915d506de0db82f509722b220dbc389088245a206dc0db15ae12e456d40db81b62c945bb81c70bca434206dc0db0bca2c8c0e394c681b7036c1c484b916f5036e85784b92d6d02fe2c2858b0b8a1a6434d80db036e2dcca678c350536586c36393f114162c845b78ad316da03f40e380a50bca3ccc05f8e90836f1a6c34c85c50b1616142c480db036e0bd4853869b0d3215d42e2858b0b0a162406d81b70a0a0bd40e585890b8a1a6434d919722de43140ac808b0db5141617a8537232e45bc8c690a7103e00d40e3838d0ede1dc43e287d70ca215442f483ff08965cda219c1c703c7428c2319098836f15d4219850505de078c0db4505a32e45bc853881f006a152c37e838c83c730d433986910d16) (ReplayFast.packedGroup 6 0x2fb2128c251163a048c173c3df2d7909460de8251185a16446904251800a33a4100870f07be256464642138d6a1abc21182130096359c7008d7905fa34dc0258d671c0235e410481ff1a322fa49d18cf88097012c211825105ce35e217ec6291b010b9e35a86b11a320bf46bf86291b021c6467c81ff1a6d094602584230b160b9c2c5825100960e9c00286b50d6606f46bf85050ae616ac2d78d871592180460b956d04723462300c57d027a15363b5930526f114160258d7f0a0a3604128858b08461ac42a69065182e1004307891e8a9b012c68c45058d6a16a45d142fd8d6a1abc2c8823b0c0109460258d52842740946bf413d805e2cea025c04b074e001409e83ef0426355c5f6804f04a2507cafa8c5b131a05a4232817b0df634ec6c981fd1bf233f2128c04b0426355c09e8bed000a36442318d7d0ed61dc498292ab05b214146c98c791bf239b2109c213009604f4ace8bdd163a08040918ced0c5222646a342138b3a012c1d3813d07de001427884df041207fcace8be117aa1c3c58e82130b2a507c83295f5178a10ac5df846508022e4a109cbe117ee118c6188bc91bf21a9209ec04b000a00ec09e941f28160a5410982fd04a2315c0ff8c4f18aa2c749d18c5f0c52318a17ec005009600ec09e941f28160a541098d2f165e07fc6788d11274618a46af4251800a012c01d813d283e1654a058295042657d43b484650ed64c1412882fd0d2e353217ec3a70d6a1acc27386b109da12846a5848b26f224845d98ae3261a183c6a34251800a012c01d813d283e1654a058295042616743b4876b260a4ec423281d909e2137c0b58101245e14dc1288d2b163a08e4215844684a307fc61b86971a11084e6ab8c5b1a7611945cf810182d6122c08086fa827b00ec02580050d660c6c26f86b1065213b423c813d1aae36442bf8d3b04a231e42a682bd18b635440ed821302d650bc15085570ee250cc24286950eaa0b1465281b505f9153602f8175279d094669d84630afe0e9c27384ed026212340b184a30a9a0bd45c0413d827a35240ff8d051a522c749d18d9d0c52369209ec13d04a2263c002859d09da0e9c273813109461acc19186b106520b7434a85b1144607fc6a38b5d1a19288e6768cf108c630c24c7c13d09da137c23c803b06360ca44c78c2900be288c6768ce90102321c0ba82bd06e6313c0ea82a1047227d40c58c069447017c01d84f10636137c19481ff1a5e343458e8d43010232440ba82bd18ae0dcc0ea823908563034200818b144530a663681ff18e5263e231898e8003122c00086fa827b04f4128c04b0d4904f62ce80050b7237e409e93b118e24e8c1288c28827b16e44e082c5000a1de43bd928126ba30dc02c8c7d165e4dac001813c965f2cbc6ad4c7d8b3a18a463e84631abe4e8c6884c7da7ee30c40ae8c90986f37e461b8c710c524e8c63f413d891a04f261bcc71163a31f2618c16327ed30862dc8bbd83fa33f25ccd59102552e564ac8c9095d72564656498f99e207fc69748998d6a1ac438cc2632bb51c3e44c8bf08247350c1048bf08197183c498404b8e1e032c02584e7074e13b433984a10b161ad435984df037a170c2b98bbd0042004cb1d81231a22122c490846508c63154a0f8d288097032c387804b0b16001435a86b3037a170c2b980132c76344414a80731a561a6438c8df929311c6638c8d2918e205cc2bf84630a991c666a48c730afe118c0b0854c81971c6458e870f0096162c35a86b309be06f42e18573177a008400981d92c7608e4091898f0c1e2bac43b802101963084606925303fa301a065c40101a6357c0658c3695d71ad43588d94931f1abc358891f127224a42f08d5b08ca118c62f941f1b391c3e025870f00e64274a4c470f8e321112025c04b0e1e226658e8bd88e1f012c3878bf0809700ec1f4808b010a012c0ac8005017e111422487190a6e4ecc695470f97c215f43878b9917ee2f842c583a7000a1ad435984e709be13b40de867308f21284231848b172a24842e185728e1f2f84002941f178a1a645ee8bfb091650ba173c6b50d5e17e2002c2e715d62b0c2d585af026a0f048ae80051132139c191832909da1c3c08d82df094230c44c783c917f5263e1e48bcd17ba2f5424581710592263a618cbe519ea07f46994aeb800a2264577471989e2137c58e84bd0855108e27884df084a0344211470f89be13b466242e785ce001444c8bed079235aa310c7190e1d0b9e44c800507a60f1c5f240058782022c44c800505ce35ac6928d1485cf3a4444c806119ea07fc1734005878e0012173c89915d50016748805d00be018402588991862349467e8c7905ce094c69d85a702b20b1c0f2873526ba0012173cc7919fa0c8c27386b50d620ca42768e930c4216c41738d93095634ec24982c915013a4e61f84351b1d3496748806100ba0f0419683230b164e5c13d828098633a4402e8e931a3a16a46928435186130a663f843518513a4e748801b0d6a1acc0de85730b163472748c3c127ad384e61c915c91330f0470996bd1131152e27884df1796152c2144e1387a638047098d57037a165c6168e6d99fa07f469d4b2f963a344244cce1317c20f045f48ac30b662fd409c85971c022fb4196831b1132033c597824c9c270f3470083cf17da0f04b5e4e01837a162c5c546158c2a)) (q (ReplayFast.packedGroup 6 0x372079c60f23c9037606e809d122903761bf838525262b245de40c587020e14617409d8a16480c5ac8ae3103a0dd41c1837f0f661ed43db87bd0e8e1e3c38a921d163a1c4c3e695d5185641ecab880f1013604f432485d50ed61dd4240842b1012137c27093770bae027429280c50c9618e446380f3018e184c12b80dd040218c2079c8ab068e060435588b703761c743a988ef06ae2352062c57f115a1efc079860d018a0eac21e4b59903a2d643da8715243a30ac200957096b3142c9014b2f87020e144418c2f112d2b8e2858b2f0a7614845714b2f903a0dfc3da8b1d165e2442571c381070a14ec2918527122630bc48f4915804a006c00980212bb2245240ec719068e142c012801b00260dfc010881d15c62cbc3da9203122a0fd460c840581421012571c81d173e1c645ae8924903b2e7c38c88710a160e1440e907b0fee1c9c3ca95d501e258849018924903b1c645cf8649177a249428592030f6a1c54aea837f103a05ac816481d8e322e7c3248bbd124a21c45718b590a16480c3da87152baa03c49bb88ab0312159400d837f103a2e8c463834919e60c9c194942102fe40b480483e903fe41025dec5151bb52e8e14a855d0026076c14a802500260dfc5d18bbf053e332c7958cc917792efe012801306fe3d5c6978d2d177b4e840964ba385420a8c84c4b9f8e32142c9328b3b0a4a14ec3da8b938e2a4874aea846720f52b8e28584d90a422b8c29d87b50e2a4874aea907b08ce0e0c1bf85210a161364571853b0f6a4874ab885d50e2a30ac04d842b165e2d765ae891095c71c641bf8385167649944928ae31bb52db6226887c96bb0d1c2858a01278a178426a949a8e332d6438c837f0a7a14fc64b8c9524892d661bf903e884b10fc2124b4986b60db2212c50f08492cee10688ca965f1c5490e945b2ba92c7638a921d2baa11a483d4aeb86fe0e142868a2315c711ec564c64901e256a2511c37f070a5d5a4c7c6b10a624912212c38306fe54fc21285d501361dc663795708eab118c23295a88e330dfc823416587020dfc1e4919881ff062c0b280fe8e1f155caad46558cde51ba300c3450bc613f435f413d8afa04f22e5c5cb1f0e123c82845cb891a122c7c8454b8a963c642318f1e8a97119c23290428a0b41541e3904882a74534102912482470f9c2c49396819f14c4224404d806a0e32025c049000a3514aa6400580960134002845b219e152c68c4005809a34dc0258ac30b3604d414a800509ce0c8c19484ed019e35e470085ab0b5e359c6c384a105be2b2461886fb020231dc0b98c5902a62fa2067c04d1a6e012c5618005019e507c62c816b024636042d985b50b62359c56486fb1b0d048e0268d19009a012c5e586291afd033e026804b158604d414a80051b0a15dc0678d810c5214146bf40cf8b6616d42d88d6715920bf46c3404d819e012c09a804d082e19ac86740cf8b96048c067804b026a013409c859706fe1ad419686b3063619ac8678419049a08240ff8bd5261a2db22e5c04b026a137c27685ca8247012c09a84df09da048c2e5c3e51c26022a091c04b0246457486783e308322fb460d80d91949048e02581350cd60132067c04b009a507c561800518ae048c5ee80cf02d234ec70085ab0b5e0f8c3008d4b15c609468ae845b0df5048e0258ac30b36012400283e501165af4042915d02b234cc02f845b27ee31ca067c04b026a01340678d3307ae19ac8ae40cf809a507c0258c5717ba05a42cb837f000a1ad4359804f019e352c37d845b219e080420b8ced02464c345a440cf80960944561404d80962b0c026915d07ca0f8c0678d3b17da19545de40cf809601348ae83e307ca2b0c06785cb0e1d19562dc86a48b971a942d88770819f012c561804d22ba0f8c86784170412350c38c86a4809b012c5618135052a001422d804d07ca0f8c1eb80cf17ba34ec6a48d330aee013c17e8d4b04a316e41008cec819f012c02683e307ca2b0c06785b904a208240ff8bd484a3012c56185b9177a2fb2067c04b009a0f8c128404d809604d418d8329057a046c561804d0116172c32a87552592022c104804b158616c409c804d065a0c6c2cb80cf16da09323b8c62917e91d5618d8329057a046c04586551a864b2438cc5b11691172e025813506360ca415e811b009a022c22d8ac30b36001470085a90b5616bc38c8bdd1a66350c6a38d4b19da0de42e582d903721de46a4857b0c6e1f0238cc329064616ac2d782df0e32139c27684a117aa2fec5f282c909162d6238cc5af0b5618040fe804f1a0e05cc37d46559a762fb461092c88a0b2f2c68c442387b64d9217ec63726f24c7432a4251a59204d2109c6291ae5012e025821304a2141421182fd1ad5108e2c58e0117ca0fa49cb84231ae51416128804b0a0a35ac0258d330b16012c0fe8d1519ea3b748328c3b01a6304a300cd330b5e07f467a450584a238042828d3b03fa33f470092d504c2366c61f45059c023474128c25104261414300804b1ae634cc0ff87188c0318045998bf48c0300141ef90c315d51416128804b0a0a18046b947199a2a226467a46018096345444c820119e914161288b330412351a128c2130c520942211c03b0c0a00141968323143e56cc67a8c3b04f6095452c4251809609446b78b1d1a29094670082511b1a2c7468e42fd85ce) (q (ReplayFast.packedGroup 6 0x543425688d4885f10bc1c09717018a120c240889689070cec04e80cb06fe0e14424950d2b2a2494afb8761243a362c59d448185de149c27e833b2bee1d943ca853a88bb1bc4351442f87025c5c43344258a6e0e0447e8375124e12ec2568821125a0314b8b88dd05de10944268113085e1bc47b3442f870212ec41084ad125a5c5c46e82ef06fe11948164425895a24b4062893906b6149c356838109762084b8b88dd05de13e41bf8181067257dc3af876124321c5436b920108ba11943d3842f22cd0dd61c0837f070a19ac9ee8ccd08fe136442680f1023648044108721096a486449680c5094224e433983198a4e518a079c4e90a89032e212883f103a0fa406586af084a207421f83750ad6159418c8d4f0c3e21c4079431981961abc212881d087e0dd418c84810ad61594367861f00360084064860f1bd23a040698ed489031abc1ba8013004202ecaf780b88633032c41f851109020c8427483190d924c6444b44818a22263c44b43758036004c1ba931f09011096a7e80cb81964b3c0659767019610942b5855d0bf2004c01080b9107e11141f488ab09061e2c306862a8fa3387c06c8ea28f17035406b8daa8c5736d406c8e708907006c0108e7f1bce034c0648ed2890349cc5f38483178110960c18513131d03ce41f8537027a0e041bf91bd23b239a40b7802b009e43149d991f90d3247ea065c56b0aca187c41f85bf027a03cc24080cb121224e448d83e90a5a183c3c587d10c56109448a47d197e62fd41ba478ba0da39a4315c0d70c6251d43c587d08197225c010813d107e15ac2b2861f01e612042ae85f9019621dc00d895901920fa430788b30a7a22ac31583cb248922ce73480d71e1121de00980210a2614fc43b860f23e6178448283e91cd202e406c8eba90ef144c2df891f11662142315c0050b7e04f42b2855d07020dfc3078d731abe366466f85e11b2e55743b5926317ea4c1416c448181e604f421f891281e722442b585650c3e157407984810bf221c446391e4890315ac2ae8481241a17ea079c83f0b7e03cc24085d5105655c43fa87cd0c5621c6307889681e715ac2b2861f0aba17e443b85e110e203cc428487190e2150c297883f0a8e21dc28385e10a421aac0c095710fda1a744418a2307ea2db43d34871907e143c2df887111d220ec459c347243d21c606581a912562142420c52f094120fe09e88710ad615741c0801306fe00841f5843f123217e442088e911fa17841e588b30d62263c1ba8513017220fc41d48b3879615ac2b2861f1206183c8f98d9906e9210621f856b0aba17e445b88b312562104a5e492b8676183c9188876916724e448f833b0196141c2f083f5278a1d740d487f5116621443c494f3211522de21f88910d62032c624898f06ea144c45b49199a9e225c307856b06fe0e041f585651a9e187c28886af07060e1448a8c4909ea0dd4290886d06b6346c36b94cf1006175492d4915a0da32ac1ba49139212256406549118bc252f2486c6710d5122de00d80210192224400980210172032c45b88c78bc221da45bceb901aa3c1a420c841123522ae43b88418bc2224241fc0a11d71207609e8870901314bc251413d8026006c1e0808502791efe2898544827b0f042b2855d07020dfc09e85c70ea90eae012801306fe0e141d5812a8eab0f241e983cf23351d1e29984f48c730f0c1e38e3c8c17198c3a943ab88f2146409241cd806a073209ec13d0e8e0dfc1c083c3079a182c725413d8e8e04f42b5855d07020eac24283c3096618e45de8753123217e449985e11c991d4e1bf83852d4d0eae3a3813d0ad615741c0837f070a0f0c3a98639177a11e428b85f9075639323a9c3810e8e0f0c1e68e4b1ca20dfc1c2875308f213643b784a08ea71d1c231887c8e8f0dfc1c083c10aca157471c83c70b8e38f231cd711125612bc492460b8d3a182a1d5c9130bc224b2062c533018904f61bf838115de04f431c83c307922f7c1d54719879a392a31cc13d06fe0e04577863917c60eaa31cc13d06fe0e045778d27079e0dd48d245058836090405d43ab86ea182a12bc381070a50a20ddc37f207e415c82d85e12a9d032e04e86b70ad615741d580cb0a1e144c2fc88410bc2415a065c3ab0d6e02742a381bb04ae14144c7856b0aca0e041bf90490a860fac30f852f20b21a6c82e848b0195183600d95568a0b06ec43844818a1e54fa1d5c3ab03761adc04e8257107e144c4c7890d0ad6159424083750c3e5742240c3ab03761adc04e8257107e144c4c7890d084b15ac2b2848087571adc04e81bb04ae15ac2b2843f07562104289898f084a247c240c61f0c1e32b21d5c6b7013a06ec12b843f0ad615742fc85e1075510962b58565131e187c1c0801b00420dd4829906d086a032476c43aba0ce32a41ba42578ad61574009837f0042060c64a883f183a10fc05c88410bf2301420083ca83770e041bf871903762f3c12b41bb870232741e281bb1949095e12b8375070206ec282437587060e1429e853f09e9095e38c83810786414a04ec09d07020dfc0dd8257207a0f1c8204257813a0f0c04e838103760f3482541bb878215942ae85c682cb1eac4d4413d827a0e041bf8e3b0786392209ec3cf02c903763d08902813b207404e80dd027a1d54492413d903a1d54438842501ba576448840dd95d6) (ReplayFast.packedGroup 6 0xc8c1708d0d18e215ac695460b8d3a15be0028d0d19860a7c694456b8596123c58c455d800a15746638ce1054231322aecc65053e0a8c62b44818b0a17ea217c5af13810e060028cd71a760e041018bec8703022c6bc800506360ca42178b3300c6363c24083810572045c042448180c6001466b8d3b053a53ac62d4381994a0c6c26f86b109da12040ba8c5b06e60e046ab847b08ca14d63078b44890334ec191832918f205e401c938705ba33f41638a66885f35ac652800519ae34ec18d84df065213b421781750572316c1b9829d0702355c23d83c308ca2cc21c0cc5b000a335c196831b007a55441c08d8d0832306c127818b044a2772217cd6b194a001466b8d3b0636139c191832909da31e4251817912b2123401c83c3270e355c16e8cfd270a0b1c15d8d91053e2c62216c04f07924eca212c1e90c3d0eae9b48d14870b00141008207197d0e0626f84ed271d0dfe31b858113d21f6c38085e30bd10cae0028ce51a9a0cac1018bfe865736246a6800519ca0cb4278831b09be0ca4195945703ee319c15c8d09053a2b440309569184a07b46d1824f08565d4c6b2432b800a33946a6820303ee2ffc68480dd80724e1a065c01306c20854144871d2b5a061c1958657004e5aecb1e409d864a0c5c15c402580f6171a00dd6cb00350086007935e80372e0c5c484b11339004e065888b00260084065888b1106009406e87b3003613fc29d401b802603743af80cb11160e041d584f90036228cb6c856b084a5c5c29a401b804a004c00d837f070a543404e4425804a21b463088d4875703743d980cb1116220c012853a86eb1994a8f40dd90da5a0c44b40c5866a52c204ec60b10990096065860d1115004e216809d085e004c40584bb1086031424088512e32213419d80dc802710bc0128013108a0eaca7d84252db203141ba835b0a4e2044978442586760cd44674025802621140628375085e0d2c012851f0d9a1754a5e42578b7e1a9206ec52710225bac2174025885e03141ba835b0a4e204421296d906764bc2009c0130c9210bc40886650cd61094b6c8bb50fee1e5490140138c92157401280130ade037409594fb0ce103762178811018a182c06e8825104213f45d840dd91220314217881109fa2ed43fb87f90f2a1c2c06e86db0a42149c465825711c11b6e408853a885f204404e8819107612d425d80c511ea23bc48181210c16211429388c111fa19242174481804a004c36d87530cde049204ec09d0902206425d88ee8903027406281ab0672484c1bac825097624a204ec0c50356027427f818912260ce4305883509020d6cb2b8375119d244e0d5809d0c1623f2484c33505ee0db2483c5310dbd241619c8b48832b0d1c0ca48f98a4e47c2474c35f120d238e293853a91bb03c40c848d98a4a1f5246bc3432bbd231e92e88c703ee3b923adc18106860d7c3ad48cb8a4e148c49846198a4e1f522e4c35f0c32031c2e448c9800a332c2318ce0916f0cb445b48c7a1b607ec89348c586ba4a8245dc35906dd22de002824891670bfc9e248ab81ee063a240c4811271220e293889690fb41242468f88908b14646ed48359042027440540c580420314441481183622042010c0210c1b06d44364021906a182c43e8021106a182c45188ab018a12b442288f511661c543da860d0a7522ce1bf961f2402232423384650cca46fa455c6e9106b006c4484021803600843748890804320d400d80c5004224b42568926804320d428f802110f9228e27f84f91085226e3748c269107204425a888290ef1e243db4871ad7e1ed23fec4ff03561ff2433d4cf06a6552a42fc66b278520d608a88349093071c842482b851220aa41fc1a51b3d20d61bf83852d5520ce1a981a0880f4f142f087f50f12101a415c665069a0af240fc28906c631a2391c33b294d1c261a087091b151b6e1bf83850a2e11ea2b5c6af0306147c92241bb8e46064206ec33b140d008606e837f0376006c1bf8113004234fc46782f5103d008622d856f022615743388021299e0d4caa595ef19fd037600d855d002623f469f866503b6230480181c72bde228a00dc01b019623e427e80dd06fe0e1404e883b2a1a23bc6c587f70f2a480c47c4481813a2142217c4fd068204f694686bc81bb04f400d80dd11c506ee82384651e4503762408525013a0374415837f07020fac35b856b0aba0e14a86842f20be17e434e81ba81bb027406580dd088d10be9fa920d0faa226a1c1d3e90db5037642f93f51055006e00d833b01960e0c1bf80dd119613f404e842f10662324291853b0f6a487435f85d51402178c462889b0a3a02d4215481da43a362a06ec0dd0acb0bd41b8442d8196222a06ec01b01960dfc1c28761243a037421688cb2a1a362c492442d81ba1d943ca8761243a006c217838509fa2ed432493550a76148c4908d8b119103763b28795085e02740658849108a13f4291853a803710bc04e80cb06fe006c424884509fa03743b0921d176a192425693c31085037619d80dc803710bc012801b022615942168649236a0a245e3460d8a42149c2918b2e8acb0a54240c0cb167510b619d84fd176a1fe438580dd915e1204b00809d10560a242b2855d0036004c0c1834b0226586415c8005085a1c7424180dd1175120e1b1914e890310bc04e80cb06fe0e1446c883511ae)))) (q (q (ReplayFast.packedGroup 6 0x1e42e08e5e91872ef446188cd126e2efe19a8bbe9187230c449833b177f0d6cb4294b0977b22fc47d88ff11ca183c5d1c34124612e762b3855f037e004400c81bd010a171c4d24b5990f222342a386ed16b22e743f6921910d22cbca438892973b2e745cfc8bf2cb223925cec33b172b4f144394b598a8e1bb45a48869104e224c90694cd10a52d265ac86ed112621e45ac86ed169226fc5ae4b6d8a1e51ca4d2c9a51bae403c0fc8ffc96bb159c2af81bf002200640de88fb11fe576447295cd0c1e41648088fff087e07e404285c71bad2d662a38b43169306a44344b438ace157c0df81bd2006405c0fd81f920c655746f64b41aaba1aa259ec48b20a51fbe38a921d2c6e1fbc7fa4b3b8352209a425c6ed29d91e2e42585e3105918ae3c5862a91a33d142318f3c9187234448888c2966f1434a654b2f86b6224a592c3650c452c766c5870d121121e63778511037e006400f887906a6533c2ea94cb0a8a151c0cf85210836032467f95cd1b4e09d44498857188621a2584c43f0a81083e008801f016e309c10749b39f423e6a43cc6ef10b62c742a3801110f20a6c331964513665cc243cc8270022008c43c812d16112c7642d82f510d10bae17582f511a52c6e0a393ba96331bbca3b4b178cc6488a58ac5332cd92c2607e8f6695df004401181c3037a0aec15c866b024d2bae21f854695cb060c357835324a12b8e563901895a3034c6f64acb82c6372a563c1bf037a5ae4802457b8af60bf2562c6391c7102e600a800b0171288e08d9546943b14a41d4843c940f0874b9049f581c60dca4eec61d2e49263e376891e927314bc377854492670ceca51836e92630ce40dd8904925b1c5490e9642925703c438a95d4925311f468f847890ef14ec43b8402924f147ca678d3f11fa4d3a492c715243a575492186bc924314c428886e3025e1b9248fc5132985246e298862492330b2c16390ea922b3ed41648fa4807f01fc03e80268027024401f80129227158414485630aae20d2481d5612a5923f61a88c232c364a0c2f68572825f16c494185cd025d23d63458ce6809b160c232804c91df01a41dc48e18b9a16cc2b948d5a5fe11cc33848cf884e34c404440998a5e0262159d25f288d090e020824305665452465c0432aa60e942c986cc8027004c91248c9802648d2460c0132b31086600982188cbf004c32f48a38026520244cc0132615196e009865a8d97004c365489780265852448c0132905222e00996348f5f004c3d74433802610ca441c0132b1121b600993e490a3004c9c1484d80262872422c0131865190600986409087004c629483b802632f241ac01326c5209600993029043004c94a481980264a5a408c0132919202e0099316825f004c0974573802615ca013c013004d1f6e952856107f91d4e29986890dbd1c0601e839e8db700146998205199d18360028c8284270014242848b091a338c5ce8c6a8247084c091860d040a2e52306c00512b2320a109c60d02461b6c091860d07a60f1c9b48be51ace55446b782131132345236dd36915c9183619581228c17105ca1f456f8a4e4a32195c0050ade0cac663456f800a08140ff8cbe87574b9c045438185d257da1bfd44309450cae10281fb19d9048e19584e709da0e041d5837f0d3a1a6c30586db0aba1944252923f0e021d4c3ed8959078615bc091860c8fb7324414f8cae8ea735d414f8d328e0300146418ccf12b20f0c0448ccb0247554409146db87020eac195837f0d3a1a6c305800506520c6c15d84df09da1b6c2c4803d181e0e8c23e86510ea6048c3808088824700f40918005065a0c6c19194152b66093cabd470189ce0c8c27684a106520b7c26f85430e011d4e273832309be1a742768589007a0e8c23e86510d36303c25083290c160b7c002831b057626cc2a180890e031c0458d8b1509662c62380c70119da2c246a5470183ee341c1658c6c8db70ca41c0832b06fe1a6c191869d0c160b7c002831b0576139c26f86b109da11e43a98b45162e1b6c5f784a116822c9433a82ef1a951b6e27684df08f20014194831b057613c435787010db51d4e464875308c635240fb8d048ea734bc0fb8cf08e032d0c2f085e3166e2b1c215808b2af202d4ba2805f02f11b6e0028d4319b607dc680460b800a0ca418d82bb065a13c4273832309be1abc27685af15a22704ab485c7049e0b842c4865108f210ac2ae92a70ad6356c60f860b08c63672305cac713ea029459b456b8ad6178c2f08ac48ad72cf42f28aca86ff0e0419580050636137c357832909da15ac5ee8bd10e661a745fd82bb17ee0a7c30585af2ad2171c5f8858908f22f84231837f1685182e0028bd117ba07dc5ea456b870200142b58c8312b20f3c1e48ccb181e333a2b5c56b0b12171c2d7820303f233b22b5c2030c162e521d5c381075615aa306cd37053e36122b7cd2f053e35822b5c32b0ad61a7426f84ed0c1a162423c8d290ade2f646888463079e2cc2306c60d0ace171a306c0130d661ad42b985af2931182e69783cf17b915ae002831b065215aa1d5c3810656001418d8329075615ae34e82ba87570cac1c0856b00be1a7426f84ed0756162401e83a3277211f21d5c6af0d3a1ac43788537000a34346618d29191a34440b88035218a07dc1e183ab19d115ae195860b0d3613b427384a50652) (q (ReplayFast.packedGroup 6 0x58ec12f82ab242d037606e83e920b90b9e1738be520c10b9e6108deb05ce0f9482e4bfb83fa4052173d03905ce011c104820503fe37ac800901517f6165c8ae811b03b50b9e1738deb18432f9460ed061041240e2173c2e720022f94830902903f640549d1906b0c524174aa880088deb00f41ed963085cf2f9483086f5078e4144173905c8deb1bd482882e707b6307237ac6f520b930768148ca7007a165c0ed906522ba1c7c28a84290cd65bd237acbe520c216742cb902920ca3a0c01e8f2107ca56cc50f80851dae405402f81b90dea3e4260dc5970092457496481da97cb2f9476b858920ba0f8c9cb8c0f20d610d48284c139dae12f40698e8297cb2f9402e80671bd6307480a4be59962304c8008be5202a306c6f58c1d83fa40e260dc04907ce56ca609cc13202a3b748144c139826305e02e93f8982707e46f54b5f981a40549d1906b207208148008ca716bd30360ff90389323139427192f913225882603c07b2c5d30160c18533089e107c7f3476f8d461dbc3544bff887e57e25fec3532dcd2fee01d940e97ef0d14b3c86be82a7054c0444bf58a661a2437483650dc52fa62998be88c730f2431c4bf385da59425f4c1472ccd2f9e0028bfc97cb0014a094be3800a50625e8c0051ef52c962868b24962f145c58b4bb18a1a515232ac34d0ca917a62c185e892d70ce44b54031854600c2428c31f10a12e5600293fc91eb1bb447a425b8b16096a45bc31b116d2d260df8c2c968317bca3c4ae587be430a561c00517a124860028cd691bf00146614221844a088241ac3611069225e1b088968583560c16048c18696230246dcac3284521461968850917349c433192ef084211e2449c2910c8d21ce33195b490af0d4c17285f7016a55fca0f93148f2f1ba4a27477d822a55fa3a6c66306a60454977937d08fe1df4419443b86b21334268843b0e9a1e5c180944c90a728e409c885e908f1bac490482d905a22c241ec6af2ce51dc604d80b50ee220da1b3c3650661094e129856d0ace188c309906c81b720f44238367037e405c0de900306ca214c83881fb03ee036c8314853837e19cc46d8361107a183c46f483d90a606f47ff81bf107a4042429c8530dba5732429d02b0ada159c1338622908f0d9442b43678c1e22e2107c86910fe22c410742a985d20a1c154420f908e49c404d8ae510e60cdc4238ae506a621fc1078853241a0d9caf2487386aa0dbc3af876324321c4caf188572b3e0d944494847908e209a431c66505c9211e434884710fe2cec27f833910c62d6c0c94863838206f404d80a1013e21cc429835110c524d627f88f786725bb2423c87f1676014c42388f7137e1ba449a4b3bab9206d4a93420fa4e215b42af820f2bde552c2fe4b2f8a4e4ab2570c33915c1083ea67820e8ffb031c3fe4aef89fe54d249bc33709f25bb245ec33f18310bae17588bf05de22f2498c1bf037a3a1c74a81f71d31221e29886e490ff1f142fd48638bee093a1b3c36706c20a021b3c8b106aa0c4c443886306ce1ba443481c1037a215c446833b0f4213f43b08933243a17545ca824f241a026c43f882690c722c41b288691126218c495d68518c122c6434889d836a221a43fc33906de1d8438a819309fe221a416c02310d1203670481fb1c950ad60df81bd070509e60e181bd06920ae20d2c7ef0ec1008e15a8023104e17ec5778313101a0694416833904f21bb443f427984f221fa416c827101a06942fd82b515de0d241898023037a20b413c889d11620bec498489d904e20340d29376905b17ec3768b2f1059203640682b5837e008c58d8b3b104e17ec29782b516920ce4416887fa42624da416c1bd1256227215ac6ed0d1220b2093c6ed04f103ce1a48be48047209c43f86ed0a62537444680f32ade2d2428585fb0022008c0de9447024e57f415f40f390fe1bb42988827111a2ec4011801929ba055c35880f30bf6159c2af854702fa05e415a8b4081e7494427080f2976317ec18981a917c924ae2858bb12c0219243b0892b057d21fe43f8892913b142cb958be317c921fe413888d03520d6c2fd81bf038606f45f2831306922f9c32482bf01e25754390872924321fe4ab88be905be2274675887e97d319cc36a852b10fd2f9e2858bb097cb070c0de82bb15920ae25f1c34911612d6607895ec92630d6c19c850b16b251c44984be1881a0dc25eac1fb17a92f7e27e920291b7574c838489d91b622725e7d3450a1a512a58ec4fd08190c1e40681b3110d04ee58e830702752f26143813a977b13f45da4b59abf60db212ac25521212d261ab8862964b14bc2a0418d813e0632419c51f106524661a28a00922b2c9448c89151f5d2466166891921b52c9689689191f6915460df81bd212e154489748db8bc6236a48fc69b05bd23368428e1503f2436a461c2e9050e03ea43cc16702de05c46df484f82ce05bc0ae8db6907b07dc81a47438fea1fe43a1870b2b020c241b5481b91ca06bc40d4831819239f2416c56d0ace1b8c59286de8f172cec43445fb969221e40df8011003206f441e884f0bf6247c461828315d60214af045fb8ada157c2fd81bd10621e2c41681c721a1213e41e8b4910f2209c906891f118520f63768b59169221e42b3855f037e004400c81bd118610fc04285c7107a48341419458907b5734427883d0c1e) (ReplayFast.packedGroup 6 0x18ce16585c30b5616a44ac82810c1e20dc55085c30b5616bc31987c305c6120c328838310770114b1d483781ba2dd431a848b16e120d61a7819e8597170c2d785ad0596256480542cb859616b40fe902f0b862562165c5ad0596170c4ac8de0904b085413d4821863a4952165c5c30b5616bc2d682cb10420b8c3e18959205e0b1c7c348218d3a170c328805f10420afca1681cf0109208602f85c30ca21a742d585ad04b64fe441081f7217642e479689a7215120868bb91791eb2426c36f9166859716b42d785ab0d3a170c878910d221e0b2c328805f1e7e269c9fc9100859716b42d585af221e43c47d482e305961f0a40cc48b209d20563b287950a4e13f429d48118dda241a319c5c30b7e1a7440886ef0dd224ac5d08c610ec61d943e687950c66480c2ea84ff17fa2882408ca9f06ae0cec1b787650f2a20443768bdf1539204619d87fba4262a823e1c5c314f51ebe5b48bfc8f17122c863937881fb1feca4340f99f76122c7e240f781ee03e44a280fd134503e607a80f9143103de4f8897f01ee2cc236fc2a32b35173e2c685cf003d004600886de8ee300445ca40138022004a01fc011007d1b2e00888e0825f0044097465f802223f232dc011124d190600888468bf7004448940cb8022032a2b9c011119115b60088b8a8abf004446045518022197a2a6c0111d9d1206008865a860f004436542eb8022225a129c0111121083e008888a838700443d741c1802221320dfc0110c8106f60088834834b004441240f38022208206dc011103102de0088810804f004441d402380221f0a00fc0110ae5006601380118046007c0df81c300320b7c0d280108033036c0df81bd118e154434e801f2dde17ec0088307158d004606d81bf037a231c2a8869d0046007c008801917f6421486d912d010e0f9c1f081b70782448442d8c0100b61532011c0db037e06f4463869b0aa1007e06d8ae3003e008c44e401f81b606fc0de88c70aa2070c00f80b706260d3c1a5889f117e071c842891f05d502de06d81bf037a231c10788fb016e227c2b6848101b606fc0de88c70aa2070c34e85e3057644a4847915b053e22fa05bc01f041e036c0de856d0abe070412996db048e02dc2fc401f803e083c41b88fb0ee21e2c079477181b617ec59d8ae2816f23ec2ea87710bf622c200fc0db0022007c44f80b7106e027c49841a5834a2054469455181b6154242dc0db037e06f484490df03ee448a40ac2f3102920b619a96ec860f0c1c43448278a264d5a40dd51b103644540fc8e5c9037081c0fd8e0e8e6f178c39b481386a61e5a39bc4fd2611008e43f85fb2a06008a369c6632c2515c605295a71a15159e36990ff214e07e471b42b5868a1eec2f3946084f3178c9844253822609e20d2c2ef05f6204a06dc0db041e223206dc20f01b6094c15a81a50de2008c5ae8836834b0ad412982830d620a041b281a5106e57645ce88e5106e083c2b3855f0ae2070c41692510466086411f885b24ca23ac28a8391085652849498ac92e910696140836505061ac415a8253041e06944169250834b209c19d81bd0692216c17a81a506e10ad61408283069e060c12980db041e0ad437886b106ca494215ac011003217eca8180810569094e12981a9104e22c499b95030bf5094e06d8283041e15b42af8253116a1e2c90685f911ca30342f085070136519447f86ed1161094e3c58283041e15b42af8183241a17e4606809b11ca141c2f094c504a61e143e5862e84a7239428385e103865314307878911fe1fd435883650e6e2e7a06dc0db0f162d0c82f40db841e0a0c2b6855f03060d3c90685f91036014c44c81b504a6036cad0489991ca1784609481b8abe15b42fc80110382006400f85fb2a0630742f0881b04a6226260ed33720cd226606d8cbb1131221e1b28886982722c4833482d837e06f40c1882d190232140fb8c8e981b07040de834f049d2fee0df81bd11991b7e32d86de95a33b645688e8497cb04e4022847e972b208494e4b5f975e306451d46df8a3220649114569a77a5be2234c51b0d990b9ea4894f10dbd0b5e37793d085a30b5c16883308557407c9df8de3055640340fe9030855712f476e8e7c81bb0aac6f580dd20c22d7c81441cd839a37ac155c0dd1839073606e9061039a40041029038839b073450f9014839b0374606906082bf15a42fe40dd81ba40540af900103ee40e20afc15f1bd64efc0e68f2105560efc25341cd9842057c6f593bf20a20734173904508ca037480a85a728063e4481c805f01e250b412d834920de0af42bf828b05124b64a1742aba072037480a815f1bd64efc82885a7039a0b9c822941f20de118c6188d591f2107360af8deb05ce41141e083c3217e41420afd03917f6037606e8deb039a057c80041cda05203746f58edd1825037606e8f210b5e32c45ca900105563a0c82e82e7208a0fa49a080090802089417390452aba161c81c906f053a11a40e642ab80c241741f4957881bb037482e415f840640e206ec0dd0b5e057c6f58be507ba0aaa5f2c15f1bd603742428d350b5e0aae2e58be503e1057e06e848507d248fc32885ca81bb03746f5903902be414415592d498431a74838415f81ba37ac81c85af074e30840f88f9102be05f4253895e984303746f58be5a0720aae6588cb3040640048148045276e))) (q (ReplayFast.packedGroup 6 0x23fe40784bb10f623fc1ad886a91ff149c27e88ff0eca1e5443581b30a7523fe6aa885d10d606cc48448fd836621aa47dc85b11e523b6023938529522ff2475d55317f92396302843a91c31ecc3c7837906f6149421b48d38f2a2f7a42ac40511a6248c280891688170ddc1bd8855081621d2469c4f909f6243a468c6e900a5205e3d9878f102d232e06d928891931bc402948c186a6147c4658833008e300c1d2858f17f922fe2028888916b0fdc00f4405880a21aa079c0f300320e6c23d48b18cde0b92456c12309e9212e3778c26880b1014425885b1129227e1db83b90aae002c1d0489d87422ec244cc06d2549225e385890491230d94320488b8676222a446c60f28d5222e309923090ff144c1a7908b00260dca202c87f087e21ac43a8405111e213619d850710991016435885b112a1014414837706f20dec3758353299e19042ea836510b2031c30984390f221e142018501289e21ea43fd2cf112a21a6435885b86b6521c3c98816909b0ddc1bd85e1293920e614491ee88171eec2f387f50f12102a40bc52d06f20dec30784368a130d4c320440586ee0dec4b5850908091fae40b88ed299220e23e1c5070f831784499477f8a1e2c2239dc50f25351bee30286348cf71784ab8443b818e0d640da852508764bc4901830129ae1eca319c23501751856207933b258d172647484d10b91181e0e58581a4fa22f22bdc70b23f912a61bd837d0df10bf61a383d085970d4c28f954084a30cec39d8bb4846f016c1e1937926e23002118c4172b0507ce19b836a839b149c55941cb89f6238a0b2c3532dad04062f29728819f0cdcb7640879c4a07f4876404d891e122c7dd40018c66059416583790d3a170c2d585af0b52155c2cd8001019e040487d9195231e016c24593790ef21dec94087ab0396428c026858122da00f41d1845b2806021a0e5c05b109a38cc0b486fb08b611948ae916c82030004165869d0b8616ac2d785a9020244748fb81f703fa435c735803b2b6610d478541018d3a05943198001019e0b2c2e185af0b52166c080895920250406245816b00b607dc16481cb0df612a43bd877f08b61eac0f9867b03ca1844869915d2371033e2d585af1ec63d147c081f703fa0b2479a8dc70f86096ca168237295d000631981650596170c2d585af0b52166c06780010202073479d8f651b7e016c0fc8f29026a2f2c8ae82951ebe116c2bd41cd839a3d1c0fe8dc8839b07346dd804f040605cc1288f248203305c08082311e8610d475e4231839a3dfc21a8ec4839b016c2458637059221a2080cf61086a3b02000c0cf0c66059416583790d3a16ac2d785a90b3611fc08080010372016c0e68f651ec23d5c245863726f215fc30341cd8b5607dc0e684631e563dbc12d942d059208dca5787c2839b07dc02d85c30b560734598825b05f21bec79b40019e7623447a38f3d0afe00040b88f128203040479d88d11e8e3cf46dd857f02e60002080c05b0462118c08082fd1eca36fc9bc93711af90bf602d81fd05f21bec6e442319b8207f47ab410180b608c40fe8dc902023702118cf651eae04062bf82fc819f0b2c08080ce839b0afc2e185af0b5250b401d8231046e56cca5782bd0f860c740f0827b1615033e16581cd00b6166c233940302ca1a742e185ab0b52033c04386150df605a40b38ddc8f170b9437846158b5216ac2e182cb0c66166ca0180870c2a38d425e8ea901b20372043c05b182e00f404386fb0f811b7e10d92b0810f05640b3808700be3e12067c05b08ce11fc06793790df61de40b392811aba40b2067d1910c26183c5858b9b2302033c96f41cd88ce0b2c2e185ab0b5e073487e86370f1643bc2bf88ad0dbe000414a907502d2096c702478b8b5e16ac87e848b0b36119ca018fa70f161dec9559395098e38140ac805f0fd51e2e2d485af21f2166c66084351c0a305c77041cd8596040608085c30b560732319c16505961a742d585af0c6643ac87490db02023ce2319c1650d3a170c2d585af0b5218cc89681f703fa4254711825b285a0d2415e94af063a1f0c93581e105de2c02319c2cb02ca1a742e185ab0b5e16a42cd878b0c65213684f84351ddd18ce02d8f492256119c9bc86330df61de448a81592a2e4a0402f8d5d010e00f4890478b85961a742d4859b059218ce02d848b26f21dec3bf87ab03e626a433d81e50c6e18448b0410188ce0a84080416585961a742e185ab0b5e166c0b2863300b6216c42681fd05921f0c17186510f163882434d38926f1213642d82cb0c66016c0b2869d0b86213470a912b03f20b648428779250235f4890915d08b61bec0b79018909b216c31981650596170c2d585af0b5216b432882e30f860784426485b8c6605942d5912d0b8616ac2d781fd10b6388a319c1650b5616bc875816505961a742e185ab0b5e155c86d863310b7194417189150f852136245884c8c67380c027863321d205cc37d845b08c64574b87484d8ca200e425395b304ea2c32319c1730c65185671a81f9214916060dc81f91c6238cc31b85810c2a19da3e0d191086a3bc2303c7790ef61f043d586068c67013c10186fb2102116c2319077008e0e8a0e6c95903990596165869d0b8616ac2d785a90c66256406e901120d240d402d93790c6e0b240b2877a908f0064092812b01525aba41bd20d0895) (q (ReplayFast.packedGroup 6 0x2e241068b4705ee0dc43b1871324e2026ca9e463ba4262ee22bdc7f30dfe215c489857a8bbb2a9427d92f1066a29c22d1c6652bae57922bdc9170b4615ec4d689bd0bb313ec1d9457b8a3e060c2bd85d924061ef4385837105ee21a22ecc4fb1752596c59c457b83825bcc44785d50af613ec6818ba88af7480c432857b0f79168e48b8b79171a54ec27d853b0f661e3c90c86ad11e25364a4383f524ae5ca42d1830b0f4e17742ec863b0cf9244e3f98857122e1ba46d395e4921f17cc2f6801e8dff1bfc48b94e08dff245c3f9890f241a575c3328ab51226297cb868915066a1bfa48bc917137206bc5c44917836a06c44cd491596962ce427d88e892272c142e48b8c921f1fcc991890b8dd2309ca5b49058a4a031c3099474920354e4525489797be1ed43de9637112d23fe19f819291fb49f44b547f38fe62ada47dcb5b12d523b6287853d087e22b2473c05f02ad1dbe01e817e817f1a8c3b780bf0d5102e605c931a909b1754a5047f38fe62134547833b11ce06a443d48e793aa239c9068ab9299a292a473c33b15725a7c5524877868e142c2f095852789213647a898f151e21344ea9767035221da40bc1a913a91fce55a87f3151e06d447387f3151e06d427e88ed109a275490187b50f7a1c5490e870b2baa2ef41b880f10c920a845388349295d1fce54781b50fe6483440b47f3836a0cec3f98aa491e70d3cb5148ed86762c741b748eba4b2362a473ca4b26ee2752470c09b01e21924b3848bf826a10aa459c0c714bd225644a80a30142279244acae9013e28923e0c50706b21f02440d5770ebe4864440488f86b60d5c5b348898d664b32440d59f15711eae1ad8ab88cfb19f42aac7ab0aa921de19d887706dd21ee9098ab88dff203c55c4197832e1bfa2aac1970aa921de3b0921d278a2a92180c6110bc248c4317830105fe489a43ac50f087e522a438c1611f251e0e2f08507298a1e0c3c492190fea22cca43470387d616dc86046178c26031c381454f836213f417d854e8b47185c36885a3086d10ee309843a90df1ed43de96372d5121ae93e8bde90d30ecc5a5486587662d9a3c9d67b0f26517242ec7b517bd01d603a8e248e6f0d1439b485b813659a242cc341140121563de870b26e9205e2928816909b0d5c5404829851233ca411c6052611205e3ea8a4a902b53ec00992708c830d4432041e183c20bbc86d40a5a9c617940528d0b06125694ac0480f86b648448f847eb86b65caa3dbcc270eda0b92254c35925e111ae1a396ec8767183cb72437d87660fba0eac1d51b422f921bdc10d2c410de640a960086ef21c468b419790d2065c45f84ff03020df41bd889506f2220429183770ebe1e9c35587eb111d0dde0cb886b06721edc1bb88af10c90dde45f8379110212cc4378869112a1a2c1bb84a886f321a444a85330d1221a444a87b7032e22fc27f846b0c0a184c96f885886ef21a444a837706f21aac44786e91aee358c1ec86a689531edc0cb88bf09fe060429284a88fe7149450047eb8f6e1ba465c47e38cd6584a3dbc197035622fa148c2911821154e3468683003d10162f986cc832f10140cb88888a73050c058441d891e468a0f9d68503e5102e331829b19aa1a7a201c66b2af9065e414840b0aa6102c3f981970816223c201853910aa10741bb837929f649c408280b1076240f420c9048883b0ddc1bc87b729f649c4a80903d020a02c420e840506ee018c2248e3b207e035c77b441daa8649c4a7d80910026006403487e3083a129a201c7eb0806149c40b853a883b49c41bb83790d2e2ff4aa9841d2342459c854829f10b912a625497068fd722540cb840b111e1fac3f9865b8dd21d4ca6785b306a61ba43a983070b9a196a3f5c6e90fc7533c1bb837924e2554c8d247b786a623b466e88eb10651e8e03e84c7a4e202c605580b10031102e0cb840b111e0d4c3cb866325de24042ea94c9104612fc25a81b3121624bcb09891d0a4a131a205c45b032e223c205885b0fd5131e1bb837b09f621da205c8fd096a12fc331851911f6113c23c840b072221ba205c85b11ce183c27d846a832f065c20584c70aa7154c407467785d21c222a9c4bb10f5131e26388fd101d153e2f18bf6898f22542a784c7097e203a2a7c80f096a2202263cd5508b613f435585530a9e121434480dd0cee1f8c3d184c70a4a2174435920306fa0dec3d987bd0f4e1c2c185890884af1ed43db921d0f9a2ed4318864904ad11ae47092028817100c205886a8087010c993440b832e2134205887b097213f429286ab06ee0df41bc837b10ea21bc9fa885d1b161fb43d38c9919260f6c23548a1807e542c00c440ba5320674a88831b0816240447388a1180a23cc3ccc5230fa9102e29284fd0d560674199837d06f64bc429d830b27d9065e205879910ea13f429381968f33220420184b306ee1fcc437839119261e62201c1b510d5065e2f0837706fa0dec20187890fea065c35f47f3910212b443d47998a4e13f4355837d06f61e9c3d98bde881723fc27e840b033a56d419986490d7a1fdc3ca879910d5102e47f840b10f51e660da8bde84a30ba4128440b89721e649ff886f29ce026c9fa811309fa102c054803f02fd1e6629384fd0d560df41bd885d1b161fb490c87a70616521a235c37706fa21746c5864f0fe61e6423580f102fd) (ReplayFast.packedGroup 6 0xd3c32d8537241a010c221815f055606641b98f1b015e482c26d903f0942263403680831bc50aae90685330ca242cc81f82ab00da334c57f929c8557378c06e821f0942412426d892b05b220d414a87790e56407c2f48a2c82bf1a2406e920d0a66277425284a71f1220d422b892b26d2482c182881f201a40fc03182cd1bc605841e7898a808748342d186890a661ac41a781830cb6057c55a82af03320dcc05784db094201b418280e90556010caa992d70d3e407c11986dd20ae4154314905885570524344853309421a4c1558569188240c2349d59107e50abe299868902be483407182af258e011c34983a5253a17141d8805f07e10abe299868902be038c358834f03062b1c036814d060a0d8c34982af02560f840068830958f0efc1f64ab5a41a4afa0afc4a502be24aa157c3f30072202c0958331055e1a92512c14502822892516c23901111a4e1b18693069e060cae58e2d1e0a085c0a58149003128961829270934f147c34689a70cbd2866b8b93691635057e25389dd0762057c41a49e5860a20d24eac9d51fcd277626d940693ab524cada45ef8bea17bc00f495f92be006245fd485117d24261ad890893730fe406d49ad8d2e0af24c9c005268d0d7e1af8afc92ff25fc4c982e9130d26a62e185c5003d269e34186971289268e7e381611c6d266e22a84a492ff0bc417b8b1e92bf202c9ad41df83be5922323cbfd0be617b42a98647003d25164878bfc8c8f11543234933828e50221c0c335070123c60a288f0860b02a41824931828a128c497c06302ed20f6147883c92570d3c26d8457106a0dcc057812a9203018cb30471196fa2ddc6c58b228b472404906865b0e22168c4b28aab09f612ec5598d5514ee249e17b8be08b471c44480920d0cb6168c6aa9213066a248e2ec8a6c8b47196c1bc8527241a14dc48b96ed0a760cd43de870b06e20bec2d148e389762ac22d1d20d12c6168c4a94711a41a0d3c32d952b152a2a2c27d88e30f6a1e1449185191aaa20d4534809b10b22a4c38892ee9247240448fc957122712ec546490191e6483432d8537112a244c54a8aab14ee0cd449194fb24e2240408280a9123d248e54a8abf0de21f0c90f83570b7e59545434913a41a0d3c0ce89170cb60ecc489491fa03e2284225491789f213ec5514913912a23cc1a7819d0cb62a345348917122524763278aa2922f13f4546856f1b15196e29b865b15cd245622785151871196eaaa81b5069e067454688f30cb6244e54994fb24e2041405488a1121712e4544490191e649c405494fb020a00640a28da72bae1a5c0be8063094d196e0da889514d24834545865b0682240454a86350c0a48c2480c34f033a06d4546889514d20d049068a8b0bc213e491048f182820062459c141020a05e244ad5cb1129196eaaa88f30cb6225608993ff29ce02a400c814502f1196e0da9555112a2a5447988b3152653ec9388105015200640a286890cb6129a459c1b514d255549068a8b069e06745468a571b161fb43c78904912b48340da8a8b0f26295a440c0a92562137441a42ed85da2f220afc0a90abd0396072942717fa156c0af487b802e002c095481780722e62329c51f0ca51ebe4de84bb17651a1e30789bc8bbb17743438817151d0df62e1837c8f571c54a2447a78536592c2f581a48e7f53e42a346ff887e0e441f645dd8fe6030454786870dfe1f142ee887a8dff03046a787f28d0f2a3c3f980c10dde0d4c3438891299e1754a5e8ab88d0f1fcc06086ef116603341408eea8cfb0d44a27457bac3606fa188c1bf2e4903060608ab4844f1cfc19a83590422089c1884305815e0062060c0c1036a2a3a060c3050af61fcc060867d1101177619c833513ed0306182857b0fe62844a9d84ff15de14ec56c87b506a21c540608b790bee0b9497786651702587c59340c18af6284406087f28af71fcc2bd83050bba2a3c343874d1572292c49b8aac8d0f17745478a4b045a2a922eec7f310ae0c142bd8a8f0f565c343f9845f0bb918ee2df869d0f5d117e28f81130cca5bccb708832860b18ec37f890113a9030627f92030f661ed438a87850a4a13fc0c080a1183222f40c7866d01820fd41828b270baa1e9c5b2845f1701194e44786868c771fcc31d86530d0f0d941a981830d5e581c37486871a7e533c32c86610e1e094c43692d301ca0a4cb7488328d0f0d4c3748d3f27e20c1c32c86868ca7194c547463b8fe618ec28f888f8dd2586c32f8c230d0f094c34397248ca710ec52f463b8fe61ba461388b3019a3c0a2bdc653171215ec48b820d168e2bcc19e863b0ca6014c37487f29103220419b92132a7228d2440c9e5126a2bd2329c9170af62a3c32988698f5622045254865a5de0a0ca904653951e1fcc43286530a3637644af89d509fe20fc538465390ca194a340c68104a5194e2bd8917017a225432948658af6245c3f994fb24e2550c43287f306a61ba4a7c8307203e1a1c4ee827e90cb1fccb7483532c0e1e5c095437b88a60dea116c33709f6028c2f288651a2e1354204878d0e161d141164865866e1ed43de873f0e1608b611683092aed08b605185e50459190e32180eb08b115ee55a857b122e1fcc54786ff0cfb219427f84f90cfa597451648658f565c34978833913a91bfe48587f28cfb13fc27d8a248af7245c3f9857b1372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf6ac686350d12336412940b98582027410a82d101ee0d24021865b0a6e1bc44318665057a111c2d182d92b56416c47b8015151a118c81f90cf074a163cb77855724ce093c3b980b904f50b6602196c905a2196ca95853b0f6a1c5416c45a385a2020a160c09d01ee563431a868904a6336407b809d0c6a5634129866903a208541a4865b0a6e112404482c10bea0924131900d03ee40c2160c689052a087c16080dd20b640fc31b85e90e5a1f5c4f4435f96a62d441c48b4e85b32a344e6895711562a2a04ec53701ee0d7c366810f125e0b649ff8103019a0272225c0c714ad0d7e07b958d05a2010c32d853712161bc417286652d9224ccb1c95ab089623dc10b8a952a560d7c950853b0c0a1ecc90c86d50ce61a942d189a909ba1b0c2e9444b8a6e112c160905b207e5bc4231881e926714dc07b890b05ca24be168891e922b0fac01e83f092170b44021865b0dd223ee4e68a932bb22a2a47bd3ff1141211e48796f2857b0a24348836112663c1415e8e0d25f520e626d941c906f14dcb2f409d8692110c0e780b3022e027414082468f830cec50042e585ca1bc23dcc537296d1ec636685530cd201ec354478b8b6e16ac1f842c1873a164c16045f7889e1284036936685a314dc021883901ee196c08782e50bee5b1411986f1196e0704168833912be26d409b42d1ad8a211a119c53701ee043c172958d0cd6113c32d8533162a1a2431a84a1088e094c0368233193e07441cb81c114724a7423f410f81ee19ac22783490a6e2454b09936d10c61ec441b8123021e1b343788533162a1284036880b00324a740c382d1090517de41c80f70086196c3e082e50f165b1447b85f685cb56343dc8b6505ca145c48785a30d1a4b222fbc66b0a6e1bc49cd85f68f8314dc021883901ee0d2432d87970f8203342238ed1018e298c43b8a5a8f83271c4ec87c113a120de07b866b0cb614dcb09965e8bef5b142fb85272dda14ec19d88368bef28ac2fb8a3a907320e429b865b121613fc19c80f7125e263447d895f10c61bc465b81c113cb0dbc4dac35b06ae2a1a47dc4ff11f52636ac682150cb613fc1a4863504a607444c685f5049e026c4cccb5b2db9263627f83390a6e111c64f81c10a4a480c3da871512d629f41ab92f092bf5bb455548398cb6242c19c80f712be22ec1b78a5d06b60d5c5328a551072262e25d895092bf242c32d892f89fe1032485c0f70086196c485892f2b1a218cb6092030f7a276438583b30676276c1b7863506ae094c5cb89ca925f10ec4e3490b80865b2407b88478cb6274429b8447193e417c1d9843b13b6271c37481c10bee276241bc7b3243228ec47c89ec8aa3146c2a845f786761f0c918835706b21814504863513d503de07b80430cb617dc41b8847139a13fc90187b50e2a22f4b8f80f12c462a2a423c5f70086196c4e684ff24061ed438a8410906f17dc534469389f6280a2fbc0f70086196c34985f709fe480c3da87bd0e2a1c2c4b592012c3e069c1c080f1106e588c4ad88a914f920de4ae88a914fd20c6b098ac92c4517de4188351106e13ec27c89d325de17dc4e848378a4a14ec3de870b0702272c41b83b313b520de29986e929b920c63b884fd13b11dc6292872b8a761ef4373c70b0ac91a4e07b80430cb6272427f92030f6a1c5490e896b240229b43498a75184e1ba41d98a768d2713fc078962314de119c5da4411951a29a4b0f89cc81ef03dc20882e5889e145c1a88663162e4bbc1729440882303dc29b865b04650c7e27e84ff142908ce22781230892417c64f86f10a661a2458a84a1249601b482a8cd3254a18d457f90590dce155c2b080cd063e18a482b901f0bf2090428a935b08221dc49d340f781ee010c32d85370892417c37482332a561a4c27f84f9141d1a4e29d8a8d0f6a12e438a8830846708cc1d9845589fe13e44e94233956612e455040f781ee14dc021865b0892417c37886890a6608cc16c92df0c3a095c39584db09d6115422b81450bde10a498d80b308850b6632d8692846714dc224812905b23c6a07bc5370086196c224905f0de21a2429981230d260d9496f860501ee095c22a825304661cae2538cd328a224ba119c575090a051c0a284992cc6412411980b926e6032474f800d2b6508ce80f8c9f046639f40ba80851e361cac818903f078650ba12bc4a50942051466940f78a6e1124b60812913323c6c07b9203097e12e412b89b48d2714dc2248692906b51440bd483196de282cb0f8b20903f23a4581478b93b62aacaf48a648ef300f497b472ba41600f473e46dd830a5812366c6890d2e1e2a202c3510cc21012349c281203d168e1a885c30d3a243c366444392be02b400c42d985b203da1b3c9a907d50b6625c84bf12b90b36358821506cd0abe33886a485571784b40419987da0fc42e283a48087168c1a780430a3233ec58a8199022a23c405481a083332c543448533089e12840368519024233ec1a7815f021a211a0afc34f06e5020e4858a8c8087168c344834f0a6e010c041814502bd020e2d186890086129c041806303324da44ee865b0a6e20dc41a901f047240346f181f9011106662d18689069e14dc081808302bf0504182819902820c14299811102ea23c4405920d1102033496f844704d23a7a041c6890a662774252845713c9010e2d186890a66) (ReplayFast.packedGroup 6 0xc4c97185eb037e007c37085a90d3d1e9e9f887a68be3584c12b430786ca1ba49f88311060e0c542f88253140e007a2f8c6e90cb24b8a188c5610c3a0c422a8c5f10aa128a61088ab51ad2565a492c337124901061a9851f29aa01023b3c35b0ecd250630891628d431ba4350488f85ea1c223fac2ef15051b8e1b1966a8af70d94374857a8d8b041c08b80188af7223c26c95050dc6186c2bd46a1a9ba1a2c96984e309b2187430d8291003e198435086c48f13031c4a841cf839e00622f3c5e70f7650e43fa449392c2124c4a08788942b14a4a87494192ae256c990908b01360d3c28994cb12ca0d6c3c1923912c61754a7f4925942a53423c4c94112b61e244b486b7163d1e2635b850705561fd43c48925129d25064ad89611282255ca84894e942b35a450a494192ca353c4b143018a0e178418080d528c92496a3f8962915f143423e480b868e2492343c31704365092249c961115e1a1c37784931a9e202a249c9570926256a2fec2e91281124e24985cd814a253a249c93b0dde5cb4a6786610e1e17f42e6972d0cc2196442883531122548c37787c50a221abca7d9543288a59d4996887b0c7a4a3c1b0869501ba41b47c9849320a51a1e45786ef1451124e249868695a3469c1e78e56945322bcaf78a28907b08541b0883c945328a440588af06a2513c3e281290a22308c94185ed0d92163410a94690a8e26a45b4824102522d9c1f283a52a922b425b4d5dd16cf3c8c823922f20c5202e312880b20d92b163aa8ac49453353c457c96312c2256c51488f512ae0cec9e287f90e1622bc4aa42cd83060d3c1664b638dda544a5aec68910212d1e182908a945325944b189571222256a1b4c2ef06d1278651485e313c12d0e20695f6967704cc53e4b3989fa5a02593d6e91916053a590c13314f12c2e22386e920bd2b3e0228a8e89a3086c584436d83961ecc3da92190f1e0db2266c63d0255124625a8ae8886f12d40d9436d89f6047a0d9c0450bb9052625a8a8e823f1ab41fa860f24ae521c21b849106161be207bd543265a53ea022cb0b008a256a065c1c1065e032a022cb0b008a2c840d98043029214cc5fa86350d1203dc302811f099a0bc41ab95f70eca1e5490184d1174e0db422794b2899b2b3c2a78b6286db03dc1b6875f0eca1e3c3ca9203099a10da08fc04502922c845938b0b023d05260218b21161606cc59c8aaa823f2fd40d98149023e2aa4551813b14d9047e34486350a66113c28c820f08fa128423c811f25ae1a9259cd2c5148d074e1ad8aaa82931a441b08183069617ec144958d2812052c9bf801f02920bacb0181d300320aec10d82b096630d5c53e4b279616274458580432a72291a590cb0b15152c7e3ae899e959b53645664b0b9616255c0219555045a253a586c1c7211d2c2eaaa8b0b0086011429b8bf5088e17fc4c99056961706c40218b0b14a208b454a4b0b808613ec293853b0f6a1e1458585270a761ef4385937514852c2e05194d296130d849874b058bc22762581c33b0672276239bc6130e6d1dd636e8018832f065c3ba4b01a4fa235a57fc75d14a12bf605196c695eb2afc3dd8a5095e7254425f8a5895db259425f8aa0932717842f28a4e8b23164425f84bb161525ee25d8ab29017183c309897a8c0f183c53240f7866e0cec57640b981ee02e20fac80b03e904de0d48136835706ac303413b85ee04ea0aac87902a926361a7898c85630ac44c9457b8dd215ea577c39117fd24260d9890895d3010c2ee42918d0a0a42571c05d0f9d17ee1b085fa8fdf0d1c3f748d58b262352496c3471259088635582208e870cdc3a142b38a1a0aca481c1a912052b660d4920681970d240654ac986b20d6c5324a2d85e228b2022c04300892b1e3748752956b0d64abb4a2d867257da50ac337260d1d1eb62853a83bb5634334801e808b555429b844704fe407a020c1dd008a010441942c185821d1a462c60f1189021e043912e940700f41d24567ac76159a3a3c6b10e8d27b626c936e93d7136c26c84a293d307fc870498da64a0c124bac2172561257e01e803908f524ce02f806328f524be2e48abe92574da4a2182e2923f031c532490d82fe300c1f7490b8112242c71581f921e5242e101975a83c7078c485890d03ee381c2318e10921b37fc2318df49217080c0fe908108c641da0f1c1e3121607e4bae490ba1f6118c87740258d1a009247bce79115722ac0ff923291573ff40fb900e906f022441b8205110307dc8894837a2fa07ec879481fa49612820aac1551b7205ac6ee47e589b2139421547d78aae4f7a3d8c4ef05811cc6352872d8ab6158c2e346d5a836129a366d4a109411b0e8188de30406022232dd03102e6378a31ec1850e61168e31e890c8b2325dc25c8974872f0e5c1f742e58976297216cc4db13ba519c2504247849a164412342d1889e24aa0a5c1e702964eea160c4ed2cc60cc20fac019060a4ac2087c217110103de96a85af03e24eaa05cc7e50d3616bc0fa84a6813b0f4c1e68e3a8087010c08780b88087010c04e80b9184e5b04160951301ee0b4432d85372a56480c3d99219123e40ec41b8a9505b2040c35385c320be32ec65b871d07d21dcc6f681fd202d0b6633987b10da218145a042c18cb60b4404e80cd0467112c76c40b98cb61ee404ec0b9013a03dc29b823305c9)) (q (ReplayFast.packedGroup 6 0x20e15e837701065bfa1bbc2bd0fc654ac1bb8a8a81071544041482b869a1abc2b8882a8aa35634332834d0aa211a42f585530eaf26a43524491ab1a19941a687570aa211a42f5801f0aa612423f5c2bd0fc70d9437486651bb20c1c60084d9182a1b9230ed58d0d1218d430e861b04a60774b1486a48fa71f5451842bd857a1f4a30cc8c514810af6a9c89d9057a18645f242bd93a612b425c87f3057a273a3e9ca49138a2d0c52184ad0fe60af452887af8a4e1e5e1ad8b948e4f149c1ad92f28d8f0aec00285708d2b2bf487a8a468bf74ef43b985af07e115c6144933309a21b12277c0652c3913460c384d089d31dcc13a4483850658221d2c6a50d2a0e92148cb7f19d62d420a4c149052a15c429b86c70382032c2fd84ef09c213a465b84830de20a4442344838906098c37142ab92b60aac4b146c78cde052457486c70a46255c4aa8b97127519be25a8ae9029118064db87ae88d7276ca968a50836710dc4b14149829211ac0d98523086e256c4b18919129d17361fb89a888d7052438c846b1aaa173446c8af48b9b11ac0a48d5511c511ae0a4871908d6149433781490b9911ae3e9846b0fc61e5c46c8af288d71f4c0a48ae108d627343f589c488d71f4c0a48ae10e4e1fdc300846b14851c9e39387952baa279c46b47d382922b844ec8a4f0fa61f8c3cb8b008fa705245498ae1076519be3ea84b51495173625a8ab6829305242e69607086e256c4ab894f12ca13ec06745cd829210dc4ad89570b9a24ea0a4d32f0292106e4ab894f258a25920a4d32f02923554489841b14a225e4524441ba58a25ea0a4d32f0836052425a88688837149428d87d3265e106c46b866f0a7612fc27f89ce91af1154901441b8f7a1c2c20d8a41148628b44e2441b8f7a1c2c3da8715158a273446b84ff08352b164da95768eab4ef44e085b9094d15462ab85590aa1187e8ff861e8e332f244a74639958a1d5431c871898031ba461a4bff874a0fb25fec4db293d2fee9bf82ea97ef086c9ad41b1824215c40d886c725d51a562ad85570d292c7e3008a488e1b180452045718242180c2b884b512ae1b1c291893b15c20ce425445718c0604842b886c712ae2e8449d46c79aaa1b1a2b8c57110c610da2b8c1210c0615c425a8957129e1c344b145718242180c2b88bf70a4612d449d8965163e255a5fbc1211aaa12d4363c4ad12b915c61a686032c0e4cbc33286e9086e1b1c2ea895b12ae253c2b8893a91af2a3446b89cc8e6f1cdc5284be593b64ddc5284bb99772293a4f3c0f113cd1f8e022896515da12ec3f18ab297c323a455f4bc991b2258a580c8d924062c045584bb9aa7227625a1ca490972291257ac94f15e712ec5244ae189fa13fc4ec41218bba180c21d812095b32bd45554977938a18044ec48e789fa13e455848dd956612ec4b241218242180a3fed6d50d491e5e29986890fc6113c2fb84a1256a4b22090c04314860484aaa95292a024fd4ad7412182421ff44e6412182422a3427c88e9152a581c32bc8d9152518ce4e98ab3039a2c7a301ca5305cb0a2c0da8a5685170b94145860314ae0cec1a484fd0c662974335946f14aa562c5a14633808612b452f460397c20a2a248c0010d490a2e17284910692010c301811b0cd65a6ca57828b02f2239c916460389220d9c574449185ca214c24845918cd64cac146812119ee0d2c51c885f00921e5c5b2874d0e1e4edcb8a449194ae298c51e8a5d09f212444e38ad914ca4cbc1168a5a8923581c0678a648127195c049863285cb0b94529441b868623744f34367895a2972172c95106ce0b942488bb885cb10dc332932f086e295c4e382e515922b84078937d15e50d9e21b8bc90a3a0d2c29b9555241a3554301819f04fe157c81586f12de617ac20d84210b2225dcac683b106cd2f8646c8a3c979310dc997920d1773295c531854f147919163228292976b231c9ce90e2961f0d4c977484d985655c404d884c8f171e2c34a49b7896a12b44db497989f20eca4bbc977096a12ec587497792ee12b44bc4bb389fe2d6a5d4c3372bfd2e8619c81ad1741085e10b935a974313fc5ce4b9f89fa13fc4fd4b9d8a4a12a25cdcbdf14752e6633a8c4695b313fc1ad8ad88e1b18043868ab4972f0d5c5cac4ff06724bca228c68508a1203e19b880e93cf19acb0548cf89f2480a3abc51b13cd17c67a8829d0542423ca8a915a802314cc31a86890c3a17dc008433d8a6618d4344820f0be1088e143833d0ec2088c3a782a681e7145407942238d561d7c3b08757243a088a39ec08929be233a14bc3630d1608a609f964e844308442f186ab04520a5c110911885331754ad842298d561cf414c933f045122d621392cb073222d25c5cb8b1bfe432c1009080971b003c005815697172e2c0fd82071c212e2e88b81f91cc12e065c08b8b040a07dc88a4b8ba19207fc83f4b81a30a42840fd90f696ef2ddc5c081ff0412383a5c0d11503fa3972568cad11702080c1028e5c970338bc103918495a3428486482091bf9027604e8ad096f3379c0b48f1c96ef4614717820121ed2dc678681611b712dbe72b83c71c912da602383a0829f01b40a74b679d1a18b43384b1f8672203a147c06b02f903be147810901dd19be3379612843b087493641f385d207ca503c17d25c21a92370c6e927e21e5c331829b062a) (q (ReplayFast.packedGroup 6 0x394a7d42a98056245c0e381ad010606d419b830f14e20aa455b82290dce1fe2187c30f0a462464b804337ae3a2a92154caa50a3e0d4ca7d86e924e21b2407894cf013619241fa85d508121e1c3c687510e8a0aa4a8e8a810d42297a18cc3572e4d0c3e01581ad29f649c404d86e9299e175428f83530d9219240788083297e4b4c2568a6f14fe0ba418741c7835a00ac0e381b50a6e0cdc1ad95770ebe1d8c3b292190f9a1e5418c81cb0ce60cf4b598aa92bfa117219ec3530cc6513c31d86a4866f06d41168aaa84531eec5de891d14d9071e01581c71546542455941c7895a2a94a848ab88057071c0158a428297155433c402b838e00ac32b814b038e0c1c374827f019a112c775414b838e290c0e3802b035a54ac3ea8a93152a1d3454684f90a7623a43d98a5724320cdc2ee948706aa0d7453c8691029608a426343378e9a5bf20e3c337067a1b840e3802b149e2f7c0e38337067a1b8452781ad022a1ed490e8bbd0c9256d49be8a4b0966291219ec1ad038e0cdc3a6808326a22944527852706b613f49794337838e00ac0d68337067a1ef438587b5243a020c51f8a49066a362c45d8a4f0ca628f219ec8cf14910cde0e38083147e292452882a7866a13e439341c7835a00ac19b838b0ed6071c46c8ab12426113c21d8abf067a298a0e3c1ad00560e2c29285dd0faa020c19b876b0bbe2ac4909811508762afc53183370aca071c17a87610e9e12cc54f937d2c42192410784e3054e1b8c542476b8e9a484c21d8ab3060e29721c5c08300560e2c2ef84f90ee1177e46c8a74871700ac04184f90ee220ac21d8832805700ac0da8a428517106423d402b836a00ac54984fd04f218140d686170c1e295c145836511ae21a4546402b835a06d4041804114d214dc93894fb020a02c41a983ff0506071c04484492a6210641e087a308d2423c8438df10bbe035c0158edb0716205403480670ed64224a2c9073260a1a642d389b31981235e0ce9511062e0a0c5e14869895a18d42ee48478506212239bca77111e2aca309c8eb2b3d181e309860688d71cdc5324377970a236456b41ad835a238c1bb440d860e2c2a1bbc9cd035b0ddc434846b019a211c1bb81ad09fe10340d6893514a2020c51f84ff06e20c1c5dc85252c6e5c1a423d53906ed03be09f80ee8c3329dc47c860286ef0ddca94884686ef0ddc46b446baa5211ac4898525139a13fc29d87b50e2a54b430c88bd15a9244e2359529108e21a6a9484ff0d2a266230cc0830c3111ae23588e3139a11ae235952906ee13fc0419539147e480c5d087b5147a1c54b0f96dd1492026c4344377aa522714292843b06ee0c1c4e3446b88d62734471d539148511aea9488d7067213fc292853b0f6a1c54b76846a90d32fdc43448d7aa52276c96289c48ecf061c3b348538d161faa423c8c50106211c429486990d2480a462c4ff09f62742434c7bd0e161ed40418a3f138a0e041d98a4114a2487438a85150dc21a2c52787eb10160e6c426484985ea2122429ca3f14da02944e44847938a480c96289db138a1ed43de921d0e1625dc1c08ab513961a844e34833860e180a39ec1c70e7920ae51f92c514ed203e096818526751faeb5a8361045200623f1d4a125251d9e28a84f507f203ca2c0c5810a751d6e7d9848d227d1c367ef848d23911b9608c839b08fd124619a84908ccb0d5c9794633aa722bc230cd539158115be50b8ceb13fd1546675920f070112461748766856b122c92b408381060ad4aaa4375959a2b7a15ac083052a0ad4a808d5527ea11541ba832505ca12440904325a7ea539c64596e902260c9430e8bc6892312b452494ef156111560da8a8a86eb0ad404193f52a0214dc37885ff088e47ac0da8a930bc6290a15ad5290105045e08b807f02fd0a2e0da8a94850b12b45594279868a09e20e2d53713b5020e0a4828509ee020c6ec82b481070a1427c84ff052a020c0908523051605240e282b5ad664fd457041c5856a0d34089883306ea164404d81c508aa2a321a6c9cd101e276a15ac9c50b222922142c295010604841458491050a12b41a682950106048425982850516124410885230292046c3358a39038a0ad41ac833725e10ad65498a89056a4df4545434d95622a341ac972a850b0d3414a808302420a142a88148850b0a540418121095a0524a8084910a460a2c2b78a3916ca33bc0e285d5050a28a454a875b139915be3198a8c8aa3214c2568ab3156215bc58f4491852a020c090814910a612b4524434d8cca0d34374932f1bb2300435484d91ff61b9418e96ef1c1a4eda22acab51ad22ea2041c14910a6020a1bbc7d513b10af61ab8a8481070ddc0a480832a02239c192811308aa0af42ee85230a761ed43de921d0e1655dc1ab870d15090af60a4808302260c94a80837708aa239c30e82bd158a1d843b2921d0f2a14ec2938ad888ab293c520835706f24bd4528861d14950dde0a480832a02195c521432582260d2c0c1828906c22feca5742bda7fe044c1a5952f0a3a58640d08283063a0c9405580b111e2579c0bd41cdaa020522041c083039a1fac52841cd8106115415e814910561862041c455057a020c4e683370fc65bb44ed408388aa0af40a483430fc620ac04189b5039a0ddcb868149105626d41a192f086ef124405292c51555073625c81cd25e1) (ReplayFast.packedGroup 6 0x3c4a2995b9037e220c06e859b0c6e052a0d0c1b301da04840a481b10d62020c1b295ad039e2ba429182150692060c90681132abe56e412982330a7613dc5d381a1147208e45e142338f6a1ef490e870b18c229f4a4a8a8483630484041814915d2148c29b81b103660c7c47d92030f6a1c5490e89cd15260bf461595d520f6175404d80f10c9212b4b388a8c839f0d24268857105124fac99981ce83630484041814915d2148c1a4920d03660c7c29d87b30f6a1e1454986ab1516178450083f50cda0c0c50a809b0cc22a32090c0db0362048415e80db036208cc5748523059a272453a82fd0baa048406d81b1173e148c29d87b5243a29d45de86490e2a272490080f11856026c29b84ad2ce229ba166cae90a46036c0d881c7024108ce0d8812101b608cc15e40118c6a186c0c186b1188a0fe400842bd8dc628fc2a78a74846706c409080db15d2148c90681c794da1f0453a41b181da0c1c09080ed01b615ec187802b12ce071c4c0412181b629a2076c0db01da10ec30140ed81b603b41888a6881db036c090852304661b8c0d88a9314d214ec3da82bd01da2e944e642bd8242148c11980db0dc606c429d87b30f1e180c4828a8a836313f418f899e8243036c0908ae9005625f2076c0db0e9a06c206dc0ed02b2036c29b92e901da0af45d981a6857b0af416684fd01da215490142cd81da0c3c166830701b62762166c2bd01b60b344ec84fd08a90b36076830f0dd21c9a15ec0db13990aae291837681db036c29b8ae7057a1adc0768ae90d4103b615e80ed01b6148c1e8852309fa0cd406d82cd0a761ed43de921d0e161af435f83810c9217541bb802b095a148c06d853713a6272c42c89d10dca0aac42942cd8a4613f419a853b10de0b321e8c93b06ef13f4437853a861b19944e542cd86ee271a15ec0db01da06cc4b1802b057a148c57442bd95c21caa0d9c6e90f72226c18394e482032e544ec40ed81da2ba4015895681db03b4256834109fa148c06d8537020227345468bdf0a2a06ca155c217012258ca0d9c3d10f6a175438a880b11fe13ac42d41018a461c62076c0ed152614dc20640ed95261ba4a72867d2df9036e080881301b603b4015955503661a8417b8b1d06e106ce06d8101102603b40d9802b03061ac44b184b5097e177454f85330d123114b1185f7137106ce0159555061e06cc37087f112b503b6080881301b60cd414a8043069e483467d85dd061e148c18582bd09fa14ec3da87bd243a1c2c35e8649055622ec330859101524d54166885301d90af6080834f0616010c2ee8523241a0c3c67d881301b60cd4b59896309524bcc3308a63057a02a4429430b833a5552080c101008600acaaa86e701b615543a241018bba0404185874d2aa90c2e2ee810101b6155418684ad06161a842a78a48861b1774080855506191d1635088e7124d155637486530e4d0dde1ac92f2861b0c3401589ba861b1774185d20d0203036c0da852301b60cd4080830b095a1552185c523174e14ec3d9833515522ac497983f506160c32080c5371615036e06d8101008600acaaa41018bba036caaa802b25325bf206dc1830d620ddc08085330d121b9c2278c450bee0fe406d88cb083e4a4a080c10106ee204c3a28751241a1d4e54987d514851d160808377102600ac3be87448ea30c3c4cb8859133d1d16549871990b22a2a1bbc7190e8a010cb68837724061ed490e8d8b15251d1638c87450bba483425683768e9b48340154745852a5b4437381010a761ed490e871110b22a4a393c89b29c91c663298233819a1ba4119430d861a2852373c045008600aa18fd68d2da21df418f46e38056020c4a946e18056253a364c02b2a7225c2350c02b0e3119e62918527137919beb0688348cc31464b584657818e2972322c6a70d5216540df463ba69a50ec0cd4615827e4eb20d8c1b112a5174e2e981be8bbf298ca4a8a5a8b23280452d455594022a8a263c68904ae1d4a25cc33524751176478817c88ab0cd45ce89c6886f178417494a4882b1ac4299844f162a05040a280f38ece03ca204c6e52c750f8622f85908717213c5b84319866a0c6219ec1af26e90cde0c2883c8623056433741b1852a06c2090c295024103b60768644842f02b410b42e5852a0b92187c159086d0b6620a8614854b136416c40fd8c1e03f2128c53b0f6a1c5490e884d101508b6a9b89c6845300fc9148018819f033c53541ad8a4e54da072c29310d9019e03385fa819f273c54f8a9912b24992015c0cf1486033c072802b0eba2a4a080c523151d00ae06781ad005608b411480e509f6040454a422d8a6e194c374827f22ad08a611481ad2992020c02080e5019e29a454684b912b249c404d94fb01e2179411682a514f108b69c8971707c2302c1418152845317740d680cf29925bf2072c0cf00562a2a067c525019e00ac52381b5010628fc19a84fb035a14ec3de870b117628f44168a5101ca280452740cf819e071e0da822c819f0c3c01581ad0106071cb598a6d1552115411495b5019e19245f4825114f908a611488d30fed0c3e0d681c70056115418780cf10e6245a187cbf5158e239452d40cf819e2aaa154c35914c5071e2ee81b5045a0c3c0d681c70552204c015879915510c3e015845481cb147c37483530d92198432c86b103061a841b2831110da)))) (q (q (ReplayFast.packedGroup 6 0xa9cb2e86930241011600081c70a4e011427f81a5050a198c0928ae90bba2b3cb09822d097e54dc5694125896a04944c441a5838e000402284ff00560d340d2965d000d06961a684ad16a604961ae8b98808b06cc0228943096a0692022c1b301b600ac1a684ad0ade283c402965d0f2a072c5064001838e01143d78001008a06841b081c70a4e06cc14285170cc60c2c1b385dd159e1a442278125162d0d9e25a822c8617071c293804500020a145748303096a06ac4cb42858a6e006c021822d097654dc56b422daa6e25a2000c045038e24d4015834d09660d4400081bfadfa0d320d2c22d142101160d08361036606941a685dd008a146c34881bf089e2c5c3318125ac265cec4948047275604949b493ca837f06cc0df81b3127508b60228943097612fc1858a0e834b071c0d984b5034a596c4a141a5896612b40e381b30056596c11640018a2e19f433192ef080a17b40d293e70d4a0004487422d86a2283c21d8a0a838f0a1411684ff038e069e5ad81a6838f0a1411684ff01b6071c1a68ae9134225fc1c041c7850a08b427f80db038e26844db897f06ce0e064818972838f12b42918285038e08b60d980db1412285c143833507020d5c17487610e9e08b4b66894d061e12d425f8a3507662882116c1b301b600ac1a68523095a28ccb2e822d02410a1606d828502b20c3c25a84bb0bba2bb43698ab2850b036c142834d12c90a1622480db090a148c25684550c020d9c14244558892071e27f802b0366036c559965d0a7649f40e344498366036c22496cd129a0c3c25a84bf146a1b4c51044498366036c015834d06a212b42598a33144210ee33192ef0be617b40d293e70ead0f860d989d886cf06cc57484b5060608ca188c7d313c50af617b85fc854f15440d982a7140907360d980db13b5071e15e8aaa8367071c188836703661034293830f0faa483451f41b383660d9c0e3831114ea07341f085dc8367071c18883670365103606d8a7686cf0d9c0e3843b0892010c0e38367081a036c528854f157d103620680db038e0c3c22481590a6e219c576876d2c2511260e685dc881b071c206836708775a14484440d838e036c4bd43b3ac461694b09436787660d9c0e386b70a4e12d4574875287c30d4c22781c7061e147445c43b39526071c187920d06220104141968f14850db606d8abe86cf036c54a41cd896a071e0e386a1241a0eca0e3c1c706da0eca0e3c1c706ce0ecc42b81cd02920f844b3893713050f860e383670766215c0e6882d09f24b144b643b3838e0d9c0e68149076613ecb2d898086db215c1a9886486cf071c4ab41cd86ce071e0e6874d06da0d341f081c72d660d6c2918c470a7619d43da8a85292e29f20e3c43b06da0d340d0802b07c2148c10a834f038e060c20643e1889210ec1b6835b08aa13ec48b83e114d91156015834d188e19d422f8a66889310ec357836d034200ac0c1871d124510eeb2d836c881b044c9f580051611001e06d8a8b2e26001c0e5436d8e9a0db2201c34d0a46036c29d87b324325c4a1b6c34d0a460db454541cd8056036c0e6920d155507361a6852301b613ec29d87b5243a2a540e69495157d073606d834d09f6148c29d8a950f7a1c2c0e6837107a30bd453b436781b625921a6cae900550c9e9be8448863f149c1ad812086171b4c505430381b614dc3db42fd90d6069a172c0db0c6628ca166cae92a722bea142d53912e508ce11680db0dce25344d886790b0108b606d84ff09f628aa0e2c0db142e5b3c27f953311fd06fe25d89d2836712ec53741b19732272a0d0c1a115d206cc29381b1037e28f43ea8a62837f036c47484fd125d06c60d9852703422ba40d881bf045a28f20dfc52701b623a427f834d138906ce0d08ae901b629440d981b108d62afa0d9c0db0a4a07120d8c1a115d208cc0d981be83430a140d085c9096a25420d0c2850a4608cc0df8537034206c457088e90a76180c53189c70f6a0bf438a921d0baa5c7c47f88e120f50a162918233037e036c1428a770106052445893e1157e2b844ed853b0f6a487483d86492afa12cc550428581b60a1425a8964850b036c2918233037e14dc0d089db09fe14ec3da8715243a5c7c47f80f101360a1455f907b2ae219242ea9670850b06fc0d8823384662ba401582850b92262c52e428584662ba401580db11b908ce11985c906cd08ce06d8284837f06fc06d86e72e1a0c3c1198aab14ca259416684fb1a2e1ef438582e517c21e8454a42e581b619545438c61152908ce11988e905ca5aca119c60314b613ec1198a5685cb23a459788c50baa2c3a166c0db14ee2aac27d823315290af645e89da837f036c373970d122e14ec3d987bd24321e3c38581bf05ca23a44828aaa837f036c30c8917046606fc8f88a568467036c5648120837f036c5328a95066a22ea0d9c35301b614dc13f88672a421db423441b1acba00aa0d0c77d0055048619a92f281db0d3c182924e81b703b406d81b50a6e2b9c04180430bba0d2418596fc81b7036c0da8a6881db06cc090808302922ba429181a101da1d1c259853b2dc6100cb6040ed834206cc0768121029206c4358808306ca56b40e78ae90a461ed411981bf06ae4bd408041bfa43a1c540a486b101060d94ad681cf06921b3c542886113962ce45de8cf3240217542ed85d7064e) (ReplayFast.packedGroup 6 0x6ac00d809300020404ab981b11506293417483190bc61c240d38763155e19243e6811526fa589c54e41b1a41a040600083412ae62a0c0808aa683570004003801b01261adc0d588c9241a0a5c34596b501624ea4a1d81a483570004003801b01261adc46482970d165ad422381ab035b0004526875d154d06ae00083610d6e060c1a78215060a22243308aa7155e141c2f0852907ea11343ac8d7b2d4a193c6c141a786820dac39184d30445069600088471499024e0498bbf00350526403870b0189024e0008abb0002001c3298abc800f001c049950314a605240499503000e0694906879314d906960a480932a06001c3a58a3e83431bbc32f41498126263ca81800714ed024e000809314c104f60008abc824b568c35e40938002001c04981210696044c1b984f727ea049400d8359154e000419d85e10fea5292049c001000e048404993f5154e1e4c55e40938696044c14493eb030638b4a7393f5012504960009501157504860008a72823f0c4cab141018a0e10da015caa3095e2a5a003c02b000e1adc14a8101022a04844c792bb25322b2404d827f023e299451e84910bc62954021817f0bbe17fc01b85f10e85047e08a92bb0136263c94c8125131e4a641a0813d09222eb43ff88070e164c1cade811f0086290209ec61714a1049635587a119123c543af87612432089c5d68a508243000408a834128da298494c9511149a09fc04d82110bc61f9c49282a118a20882080c02b000e03bc4c7810114ca184c52e41018056001c077898f020212e208fc11f175a0c043ff95bd148d047e52894ef155504063af8761243248746c58bad156503be000946d111e2aba021c11500864aea022c7091565010e077853902f100ae52b801b000e0d044c78a950a5600ac33f8a8a800f010c531800700860aa4080852b0c22011436b41018086036c4c78abe81b7000455d404386a6010c0419437131e1bbc3df94cf12365a1c30391628107000453040438086036c1a98083286d036e0218353286e1bbca67898f2d0e1efc48d80cd123e181c77440838dde533cb4387bf12362502021c007008614ac8f88045900e1c2c25c40438002234455e402ba41a09fc36780cd0c4a183c0154007800e006c54992710dde533cb438a570c221efc48d80cd0057112c77440078002001c00d8d4f1529006e0008a90800f2e3c4c78b90800300040da80010a6e2b9c000955500564a6402196fe8003011404187af0002052400d800709fa100a041c001029206cc00d800709fa0d3429189cd06760c32003c11f008a0004041814903660d34291801b000e218c5428a9306ba0402003c0010292006c022834d0a461e5c02280010292001c1a6401b83420004041821502920d2406d853700361bc465b8cbb1611047e022800102920d3404181a1036627644e6801b10c60d6c46281b0808b073402286b70002020c0a481a10a6e0d3429180db0de232dc65d871d152a26d45ca40458002020c022886306d901160e684ff000205241a6852301b62aac54a88fd0a75006e3578337039d0006022801b00021ebc534401b803600040d9837913dd0116000840c8037011400d8001023e048409e81ad034a2ba418184b51309048606d8b4d130e0c3c25f84b5166a1b4c5a5411f808a00040908125069a148c27f801b0a761ecc08f87b482430d34291802b008a13fc00d80012a6604820d2c7af158104f618787af12f904963d78b2a823f1e3c90c834d0a4600ac27f800106061ebc08f8b228243036c5a68b2d12d60c0c59f4045800206cc4fd80010366006c022893f061e12fc25a866313e2584c4fb4045836600044f780db13fa006c01583030bb227ca00dc01b0a4e00040228a6f000212ec256834d15d254dc4b34045800206cc4e4401b81b600045a2801b0976261a00dc00101b62d14256834c800300040908045024a04f40d2801b0fe6069c28a892d10b9069e00d8ae924ca0bf4a9c896c803712cc25a85270036069c3d78994834f145427f81c48037121429b87af0035069627f81a515d2069c36441a5896a1ebc4cf413d824a0114293812100020f841a081a515d21fcc0d981ab097606fc09e84bf0faa277a09ec4fd2c26192409e41bf83660c420d5c1b30faa24f20d2c4b509fa06cc18f8942824b01140908001024a149c3d78750824b0c3c29381b3129621644a34045824200040d980db008a04940d2926503562ba43f982e5106254e4b7d41ab89fe036c29184b5096626dc4d585150389069606d89c3096a0b32092c0450366036cb66894d147612d425f84fd06821fcc51096130c921e6c5cd41218002048409281a50356225c1a684b3037e072c54441ab8f5e2a4a0d2c001024204940d280db0a6e1bc427f834d0a4614dc29d87b52c6e2be20d2c1ab155104960d2812502420d34259852301b6071c0e5837716e9072e28a84ff069a148c0e241c7834a04841a684ad0a46036c1bb8b86838b0e4412841a580020db2092c121067e13fc1a68523000206cc09281c505560d32092c1b301b654cc5af4121800204841f080db0a6e1bc41a084fd069a148c29d87b30f6a486490e86bd0c92571c92b412181b606cc50b8a3b09fa0d34291872a808b06cc18782328003071c02287af008a071c0008121066a149c0d982bd11190486015834d126a15441ad85270366)) (q (ReplayFast.packedGroup 6 0x4a8c4a280e504ce2522009c6590d8250c400f40078002024c00995030056001c19288c8812700040158013000e540c08981832b72539c91b95cb09b2137426f88c9042a0d9421995ad108a4b7c12085d280575404009c013012600ac9068043131e29a453a8a77299a28fa021c6ef0e7d00ae00980430056024c845809b131e004c5368a770f0629d2021c0930dde010c0d9812480871bbca64802728d201f407d402b94ea28fc3ae8a6c8027024c4c7801300561efc2a384e300864834a7c80a3036a072c0d840a38a26045414595108087024c2898013000e047c34381650126004c015811f024a010c4c780a30361047e021802b012651a4009898f004e422c94c807d013603ec08f81488087024c2898013000e010c343813102cb0674a88831319160a0cb4841318126004c0158043024a263c0d54125800e49c4a6794bf02ca322c387828309d1010e015809328d2004c4c7802721164a6403e809b01f6010c54a40fb8a260684460837c8057004c049898f0a261bbc015920d037e0454a8881cd0c9205e409881a701f6071c46181c481f7024c4c780130dde00ac90681bf033a0ccca888513022a0734324817902fe017c05884530636060c23d841f0a42069c121841901120dec098869d0d2e2a4c53c82870cea33ac09280fb01ba2004267829d12b21c1424a83c71ef1069e54a8abf150e0ba40d341cda6da11fc27184190a8506fe049802b241a1bbc009898f036206fc0e5c1c709220716a668a40837f024c4c780130dde00ac90681b583622a4c53c8ceb06ba1ffc90e8d8b059e2b5a0d8ca95029326d455f8045950e0ba4022411f8086028e4da860f0361010e54981c50fda48643c182908057024c3778013131e1214021811f036a06fc0a48335038e12440e58959148200ac0518a7e838f12445424149829207143f6921919d62d3c2578b52836b0454a888c8b036906fe0498043037d06d695d81792dd2055a051c3890146101a08fc0930a26001c02186870dde004c4c781cd03560a0c0da835b038e01f40d8860503aa09d408f827283ab1dcc21785630aae16e415741c7800e05fc0be810506b612140d881570c0a13ba0dac093131e004c3778043000e144c34381cd035604042ff8b6b15f62ebc5db82e90146179422685010a520fd46a08d3d282106ae0d581b5038e49640e241cd833a54442b9831319164ca424141c786ea1d7414841b596ae0844b1641ab83562e42021c0930dde004c4c792990086071c4da81b509222a1417a870914fd072e4da833513ca1f0c3b0881d16c1071e049908b01364a643778013131e2a545498341038a1fb490c8ceb05220d7c20341c5acb21c420dac9b5038906c6295822682932dcc2578b848087024c4799299004e004c4c7848500fa05f40368149036217145ff84850126263c009929911e6009c03e817d00da05240d885bf000e1bbc1a7806b00ca144c8458017042a060c29e804306aa06d407e81c58e6e2afa0dac0fd152906c61d283ee82931a74486404384f64f4c9348eb724ce0a4c5d5937f0ead004e049851302921efc2a384e30026045402192992a2211ec0bf8c8b03d9004e04981490f7e13942a38513000e06c4906968b29f22bac14181cb2b6605fc0be8013017e4e14a8c842a8363024c0a487bf0a42263c2899469038a06cc31d81b1036a0d6c14280c50b7e1d7caf886a68367001c1b094bf05060b2a0a4c00701261bbc0d9852b029254440ce83330086144c94c868706c207541418bc30c0a06c41ad86d7100e1c2ca5841b1850606c20a4c0930dde144c003848503060524906968b038e0a0c0e586f72b6605fc0be814300264aa4a5581230445072e4c781cb045a073418b9436838f024c0a4920d03661bbc00381c7043602ac9ad80c3177e2a4c99c8a428293024c377898f0a26001c0a4844503ce1a1c141822d2a924ca4ad98e9e845b0d840e5827104ee49a493392e50ce21a9416d817902fa044404241e7836614ac04986ef000e0d8410a802703ce050cb5a817d0ce6017413d86050da21ffc403921d0e1608b419a835b296108b63888ba3152505260d9852b01261bbc0038361131e144c2428183038a1a1c11692bb286e04440828315063608a4999863b050608cc95482a71d3e05d4170867303620d6c0a49462836306c42ff8add04222c32153c6ef0a7a13d43a084590c7e1a942df8221050b0d6c07e42518d0a224a119c361256209c413b85d1084908b60498513000e071434386ef036614ac1b0828317861814110835b044f052436b422183622a4a108cadd0bca2df20e2c027211623cc0548017045106ce04986ef131e06cc0219299036906ce049898f0a26001c24281830366084495d94370222041418a831706364ccc00c81c507f24d6c11082832b6605f474f82238a7a23b491e87410e621162110c43f2d5a0a0c110884914a1088639e8ade8423024c0d98007038a02ac0e38283039a050cb4b81ca839b5a2c0588085020a05fa0e5c36103ce4e7c99941c7ad161cec11484e3020a18520e2c093036606fe377898f036b040455f41b38dde001c4c780272116483447980a9002e079c0a19333045205f4ad988210c0a2afc1a092310055069e4da8a87034e29420d8ca430eba2a2a0d5cadf0eba2dfa080caff1555024e000809314e5014e00080528127) (q (ReplayFast.packedGroup 6 0x296067802706ca256428489cf014a0c1c54b40cf948a0cfc06789cf131e009a067c33f004e0d943208a9f12b2576454b80cf0692142c08781f303a217d41ab931501360da2067c189004e14c418680ce867f2a8418ac33f139e0d8c18a433f92b226fa18ac02706b6256419f831486c74834522895925890d063748052867f1bbca3442f989b65cca179c2f31625071e17d82f9038d0c5654f87c3152d0acebb3831484231bbc331829b05665cc4305854683e729ec19d88f50ff507be1d08a1b073d07561b294ba837f0204045806307d5008e3138593004611cc1fb83a0834f06fc0e38339034d06fe19a833f037d07160e281a91389031e0638082836b072c0d481b4839b448c2468fae81db13640f781f30a32147407681d506ee072c07281cd038e08441a0836307110dde991820c81db03940f781f30a3a136426d804306f64ffc0898931060a187407641f395ce08341bb41ef83de07cc0e3820d07161474573438b83de07cc0e3820d0716001c991438b8396073443b81be83e7073414a81f300862b9c1bbc1bf039a57641bb8515039507ce0ea84b103e6146428a81bf25d257640e54389839a039434494e924610e0628693db288d09c62f289e0843b09c410e827486fb047c436437ba9ce010a1bcc89d1762011caa342ed8fd21512108c1c7039a07cc1768210852711941494377838e06fc0f99265039906ee19c81a9037622ea1bace9d03163d2a1b6cfbd02c238aa1b5c36b221207e485a436b840e080483c43678ba210a21afc0892dee58fc705435996de0f4c1e491c086a7021c9cb423f847e0cc21a1c3430c0e40d40b98de8869b0d0c30383459f1e058c81a43438c0e0cde0b8815d1f810cce26d92c0809b01348bc4325864a473c2478fd0864b122c2468fe2863f43ec0fd81b086330c4c737431796762a920adc84f071605a40ad8dca862b2a7c4458a96862313749d2430f93ba4d5a095c44f08ae04aa186c6ed288d0c2e3e2952302550a2614486c7295d0a3e4e0828f0ee50c2699c860f0a5a178c1a280d50f9218bc184938c86071a6c62e4301815223c40bc42fd95de13949a940d38c56379c73f80d31da50b962ab960e85b74a8c30f42cf9326291c2f18aa885730ca400282b8859b0b340b78171091638a2166c17102de38d2165c18915ce0834932812085832d643b042bd81b602ac33d81a0855f0ceca5242ab87d21112154c3e7007a0e8a153c16b048d00c623380312572089a149c3cd24f21da2148c48d20950006000946c851700042494287800210b2139c0012c490836000820c84af0004ab94247800248ba121c0010fbd08ce0008960845b0004261422780021312111c0010991088600084c084370004265421180022d520fac001155d07ce0008b8283df00045c441e7800222120eac001133907360008b8e839700045bd41c780022ca20e2c00115b506fe0008a12836b000451341a7800227e20c6c343031906960d281a703f63efc2469172836708140ff90808363445c86581f7230d06b6109848d040a31ca0d5cc79091a35aa0d3d0f1091a3e9a0d2d3ef2135017602e956a83430004553419d93b606a454a416590e237b20a4c513246e010a098c52f0e7504964288276823f1acc35a801e810f23d42e185c5021e07bc3768281259e0fa4043410f8dda043c088c365282d043e3409506820b018c1de4103800228da080c513257903ee0008a4c815700044eb409384b61a92034d39107be5c5a021c0070bba004c02080450086024c034852f131e1cec50c8a6901562b5c56e88eb06e902ae02280070bba024c034852f0e7628644c7804100862a4c051ca792c822a52049c1152c46024c05540698002004c020804500862e3c5c1850315b6001c2ee8001171e0d1446485e30c2e4c2437d8b06808700040218a90808b004c02280410441011602080070bba147c49c801a8083004c00385dd008214bc28985450dde4d5c4c780690e7628644da80a3008a293c5248a3f0cee2902022c0fb299a26d40228a7681f726d455f8a7503e62a12077d59f1565028e22780a280d3004c00385dd008214bc28985450dde263c0348a4f148e2444528406980d2533408040699552542455f40418082004c00385dd020603ec20a8001000e17740098069157629345398aaf01de178c28188230c69040e0728041802601040d2812081575a2c0bb93a9015623c207dc001035a2aea076c00115b62e3c5bd94ef160d024e28c8115089e54444af89d5116605e40a280b080d30004b44402780022a72009c0070bba48344798027002500ae80c900503fe4082009c001000e17740098689134e2322009c001000e17740158093119203b451294fb24e2129c1178105060a01a40094093800e177401580ed042a23cc1a786530a660d9431a87b104ae129408188f10126043a076c8f3069e1a440a387eb13ba02a40cf402b800e177401589a70d1223cc90680e5004f144c9ab8027002a005c450844481cb0004464402b819a001c2ee88f3069e043c47884a7045e27741b9802b00c623cc00385dd021e1172049c215069e001c2ee818306ca18d437b931b2552186c9b9826d01da091c58d85f90a3a0b02034c14500d2129a015c111020a07d2009c51f080a005c1da806f0cbe00ac41080130c8d00ae28f8215080a1abc1a7818324d2) (ReplayFast.packedGroup 6 0x10b6158812c878b1bb4088436987f2011c3b7421f85963912105ce1b06a644fa0f2c6d917f1013e0f28df1210a013c104908c82c31e94111404f83ca37c40278f9702c2082c84a828721122f4c0f28df1009e3e5c0b0820b212a0a1c84483b5181e421a105c69b212d013e0f28df1078a07946f883692112013c1059087076a0fb4219908d050e0a2c84a843f043d0da60f28df10416421c1da843317a64232105c433211a07946f8820b06a6492c844420b83ca37c41b48433211a0f6484481e51be210b46fc820a886707946f88209210910b621d908483cb07940444255ab224cf20f2c1e507d20f7c1f2908d2112421c84282a71e4e095424683bf1f2d09560f283e9211a42141f2908707be42242ce81ff20e60a9c793803927820efc0ac8f970446016421641e5a10a10cc844831d211a0b2c8438589212e1a6c84a8089007a490483985a700b60b2421e81e52b664e5c12a8eda887b10cc844831d211a0b2c84390970d364254245827f08b61cd49558227087705c47f944378a5e3112219c3bb01122b9484885ad211a0ea484395510c52423a1e2c16f1fe5013e1a983c5009e12347cb8df906d341cc0fe9084809f0f141b49087009e01cc0ac843707c610ca21bd097074e1a6c14c4433a11a1674111842da7aa0eb21e2c15904150da60ac820b074e01cc1c383ef02b21a6484982e788c635f493b821a843f1a6c029420b850e42520fac00b074503e60d781a9051605244e2404d81f2123402641e19bba05847c241df878a0da20dfc1bf013903be09c93c701a24a1205bc513000e51142ee407580ea2a340fa80ef02922574216833c80eb01d452480ef069e07d4546853103be02dc375889114fe0b9c52e828103c1077e0fa8a8d01de05244ae8ab106760cf43b0921d278a2a8c0fa801110ea0e9455640ef951a274c1e3833901de5a4c5518075149210cc559843706e21d8c39c87cd0de6030c32b821506ca087c1d9863103be082a10fc87503e903be54689d308662acc0fa83c700f203bc55895d9087503be6a781f480eb087c546828300ea25740fa814913a610cc559843703ea05244e983c7203101d6546833d0ebe48640fa80750dda03ba03aca8d035e056410f828303ea01d419e808b0ebe1d8c90c871301de4acc21dc875154510e61d980fc886f07d417788f514fd10ce19c83c7242510b63af921901dd033e1b080ce884b470c16591a8883f129c1ef830e882b27340508a8a830b27345458877152500fe0c38185007d10361a4931487f30fe482582cb2081101e1d4903e880b411c1d49062880700f40f743f9863a0ea481e43f58a5e151c2a283df2b890fce29781ed07b60ccc25143f183522a2a1f0cf6d03163aba1eac48f1ce90f3e01e83cf073d0f4e8e382cb23550f3e2868666879b42d416590ac849b0d24126437f8a5e0ccc1bf830e879339cc2468e9c878f06a454643c5891a122c7f543c3a26a0b2c8a043c1863a44c21dec3b306490a461488f8a845b0f0411642238782088a1c6c3c1071908861e0822084370f0410d43ad87820eb2013c3d5004d0ed61e780268767170401343a9879a009a03cc079004d0e9625b802686db12bc01343538792009a18ec3c7004d0c4e1e2802685970f0c01342bd87a6009a159c5ad05650ae624d864285530c6c15c427f8b120aa210cc7c501c9083e285880a838f047c10c4127823e1532063c513257600e490440c1a6ca5c8c04e40418b122da2008c01116c62d7437680c10d12536ca2292cf038a277403692b70d3e2c645b34011818214cc34483410036049c9b3844f00824c8c0e38515002224a432480c7024e113c0e3851501821a24299936700820044494820f0c69031e00083128023071c0209323024e14cc00880c6838f010499180c1088e071c81840418036049c1a080c1008210545f481a715ce095c1b78761243a0af209dc43d09aa10e2093c01b0682030409393230242036c119813b03e9071e0e3828a818f03340638ecd2cde09fa093c01b06820304020811381b602ac16581f481db483414540c1824e039408981d1041a4af428e80ed035e0304145431381b602ac28595ea8227049c0e8811306ed0c3633487fc85f30c341b642a5a6ce113c40f41278a661a2437688f5024e1a9c04383130a820be426382a486271a2437686a7010e5da42224127824e0c4c18e8b5d0dda1a24b0183530d4d03ce22785f726ce0504079438b83522c144e843898d06266a1bdc48d09163ed21b4d1db1faa129c24785dc86c73ec42479148829b038c0a6869126610bb61f78299087e300a0e2c52f05d901de03b8026836b28740134103818208340e280e5041a040c3ae81b486b315249ab43578b7601bc297928e867f0ee4a1a817d1cc90c560bf815505150c360b9830c813b02741f98026861b058c6e84307800a1c7c8ae840f188905ae0b581731e4635646f643018752009a159c3dd25b50a661f88359004d07ce31c802681cb0ddc106950115cd03060f993f529ce044c00380c12a02036c0d0809b0036179c041861d01c907ce07d81d10226001c060837b015e0c020e8cae70419062628a850b068e1c5490e880b032655c42758298819f56b40e740a5a4de5992013ca89062a2a8406780a50566009a067cd4f004d029652c83151542033c0138959014a2a7c9bb898f139d))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc035812b1011005e0008b4700ba005c22b80e302c61dcc34880010a5e12920b1c0010a5e16e42dd84aa829b069c14540eda51601c2057c9a302e6058c6ea405d858603b40a681a700020d3c289819f015e083400982d10a5e15140a680ed10f2017494e932d0bee1a5c34d8479026a37ba161c00101da0834297814d00ba004c1a78513033e0dcc2a280af02964a7499685f70d3657ca0a5c04302950836906800100ba004c0a8814d051608340008013051601740a885dd029a04cc5908a67035e0bdc0f0420d808609cc6e741f3835e2c82076c001002603b20a6c00100ba004c1a7814d03e656fc031820c84e70bcc99a420d8002004c02e85dd241a0a2c10682f3046606bc53c8a9517e629a2119cf85091a40ba106c98f000107ce000805d029a004c289852f039600e409584a312024d5a0e5c001069e523a0a6c00100260d3c28989f52b1d04361d285dc80bb00041a7851300ba0dca038c3ef03e50176000823300020d84009834f03060834000908b000201740a682c3021a116c0098513016a511ca6d85470516138c2ee941508f21a6417183bf029e072c59e80dc80bb00040a682c3030608541b0834f1112004c35386a90d1e301c23b837d037e0b5416280b5131a0a2ca34805d1202069a02ec05d04e601c2161c83b283e1aa20a6c00100260b0c99683bf029a58ec34d82dd08de303c22e85dd241a0a2c16680dd09163fe480581f91bc10b76000869b0d3a0efc22d80e300262ec40a7920d05160e0c0e5c16f02e2072a0a6c001077e0d84009834f042a144c0c1814d05be1a94194847708e206fc29e920d033e21fc27a8eb704f505361b0888905aa05349bf8331037a01b41cb812285870004009920d05160b0c0d3c043034e05c40a542c5a1160002161c00105c61a6c47a83610026085413987c707fa076a139c00127761774009834f2b7e018c13982571f323e7c0ff8f9484e7058c0d24257834a08140fb8fac848705bc7c9423795862f545f64233815e422a106c4a9265a0ca416e41e78dfe00020e5cdf31c0a38a471a82371c4d069e0f080430df906861809140824304841e1913083133ef40b88f888207013c08188cc827b5c3c090c3c3076a3862081c1f70406380a072c13510760272029c00d001600dc465401b857a4502000c01b00a60624072810302420cd400092130279062600086f08297372c0b181e081f72f340b88bdc81b705d416140ab82e63242021c16f00e605cc0f040018206014c02180ab000206240e58257026e0682021c103041a010c11980110682006c0f380db02420cec17b83710ec24874b2c81a1241a03ec2f186bb0c9619340a5815104e60a0c7c1414b86e21d8c3e686cf058a1a2c06e862f0b3e18240a54189820608340d3800101560d0400d825706de1d8438a921d0242587c03a80db2baa41ec0788649064e06220e5c1cb2bb2090a048c09701224a1a175c58f14050a261a480cf05121ad417541b382920f1a0d8c31f036606c2274c2bd1c350fc61f889d089ab45cc13f916686f7168c5c08ad10aae27021bbcfd7091e477a081cae70206010c9914013aa06004a1a2d5c1038d0c7e18f90a2866f0cdc1a2430b82060404085811d2a060a2c0d7837706162a4a1bbc1032a060a2c0d78a8b069650dc04d851329961e0c54a410386f60ddc219889502050dee10693f526450d8e701804f03ee385217dc37b06c50bce17d82f289a7103c02384752da513462878776822316a42e392e525da01ec08844cfa09a05747e943bba6ca0eec2ab8358899b44f4165914a887b10f41da8353207900d601a838e8997132c1a983b52349132e72a82cb1c8d13262648e4305963942264c353076a4682263d31b255210aa262c4c51c760d4c8cc44c5876a0b2c7244497892e517a261c53f1159130616591d68223241c088862c852f2da423a8557052e005495244bf8e660a9225dc06d2662055214dc6ef053512e68cf83531c8112d625a831d057a393225bc52f277a15a440444b59cba0d4c8e544b3896638fc1d48e5c89670ed415e91b08897112c72682cb1c7d112e1da83532339101e95b84058d3612821fed26704f50bd68f0831d23850a5e2ac839907f909c613889c48453059c6f241d1863a37820ddc44b1bc9044e202853f080e4152049c14701071a444ee400180360d0406d81d102261a2c25980ab0a1606a419c8001010604841b795eb03761d8432480f102fe024c3f7411389661a2cb5a8341052e02ac0e88ae701b64ddcaec8121022603ec0d0851505ea25bc1b8857304521d842218097012222fc3f744b380360d0411981d10156036c285883f024105ae0b5903a895f178c4a7418d81e20632256c301238912a610a83610e3a1332241c48312ca14b41458c2708d625944ab89630c1e25941ad86d7100e1c2cb004495881e11d2249c9650907120c119449186da01d2241d767051511ee180905288d70a2c906932087870d4c1658e1687830f0c1d483c085af17ac16b44699f6e12348a5445f89164072017c579005e0e3222ec52f28511166386848f09163f3a22ac455091e122c76344559e02123476542f3a66a4d2c179444b8752377a224c4491dea0ea477e444985960c7477c44478602177221ecde10596377a21dc43b1d620b2c757443b863a0ea47564433800e17721e3c3c713a5) (ReplayFast.packedGroup 6 0x1a7417984fd09020bcc19984b703c70e0c0f183c682270aa415f869d02260ccc45481c7896e20da089c2bf0b1a044c0bf832d03aa07ac27085d50902329c15683c32b1a17fc3eb81c706aa407c91c819c857f044c0bf8179065a075417982eb05aa0ccc49882a9057e0f4c01d86a5093e35b21e9c2d507a5044e0bf82d505520ccc08983d38d364efc250411385e60cb40f581d515ee05fc0bc82eb090213fc08983c70d4a3cbc1e9846708c63daa27fc17f02f20cb40ea82f305d607ac1f5849f0d4a561c4d744fd808e1f6227dd169059645c2048c3a922cd01ee2c3807b0d4500060488000836706cc00044d189a20002088c11100010eee1dd800089f34e4c00040138026000225bc4b70001044e089800085370a6c00043f587ea0002201c40300010fce1f98000816f02dc00044f1ae8e000220fc41f000103be077800081f303e400044ef9012000216bc2d700010f3e1e7800089db4f240004437886e00021e2c3c500010d5e1ab800085db0bb4000413182620002063c0c700010dfe1bf800089874a1400044aba78e0002254c8af000112963bf8000838b071400041ef83de0002240c82700010de61bc800084230844000438187020002187c30f000111c659b800088df212c00042fd85fa00021acc35900010cce199800086230c440004087810e000222ecb19000104060808000821f043c00041498292000222bd507000110fe476800087fb21d400043ef902200021e1d2cf00010efe39d8000872f221c000437d96da00021b9cbcf00010dc6511800086cf23d40004099813200021a7c91b00010d16575800086832ec4000433195360002197d50300010cb69ab80008657548c0004329a86e0002193d44500010c8ea238000863f51a4000430d9a9e0002182d2bb00010bde976800085e74d6400042e18a92000216fd34300010b769a2800085b74a1c00042d58a5e0002169c50d00010b462988000859b10fc00042c38dde000215dc6ed00010aa62a38000854b151400042738a860002138c5410001093e29f8000849314f400042138a2600020f5c51100010756287800083634124165903e835b0c7482a41ab857a0ea470b41a383aa00020cfc0010b6a143c4218367003d05ce000852f164a1a6c15241698c1e124a096c0010a1e16a49c091ff0c4504ae000850f0b520b6a084c841000103d65289377157d02aea6580008153059c5bc405d800202a402e84e7065e13c427684df0a8a130c07a801306e623b400286b5065a1acc3578281135202ac124959d275e205a054c00101ea0174273832f09e213b426f8545098623b435a86b3002e02ac4d480a881eb000426f805d033e139c19784f109da151426188ed0d6a0cb435983230d620ca4ab18c8b01ea0a0cb04827724ce06f207ac6b50d6609f44d48d0d11be081468e40ab80021abc27384df0a8a0cbc27884ed00ba067c47680050d6a0ca4a8182bb0cd20c2c14585f9015622dc78b40a989be067c359832f06460ca414182810152005c2af830b068a07aca0240ed9a66122c6a5405d80020174273832f09e213b426f8545098623b435a86b301da26a408483df07ca57d423c81750d2e128c2ee81ab01ea0132084c0010d661ad44d484e709be1514191832902fa05fc084812d0d2e2434240812b00da05a2096c17d0d661ad44d480050d4a37e46f7412b921a16ec24040ed80020174273832f09e213b426f8545098623b400286b50d660c8c19489a901da05f40bf80e3025601b497086a5025a0c3408f8b4902d30ebc16f8156825b1acc35a89a9000a1abc3388557251e4e449de8dee825705fc0be80e300e2243402382bb025903b600084e7065e13c427684df0a8a130c35986b51352017400283df07ca03b4352812b0bba5c5c25b832b036223dc6ab814d88c60f1a095c12b0db60cac6fc81ac8257248469d81ab1bf207dc67e40ed8002139c26f854509da1a5c25085dd01da03ee6b5848b1b2503b627384ed094217740ac800501da0efc07a8c57048e34ba07ac6db0656081410940ed809a029610289b280bb0004273832f09e213b426f854509860014194805d014a0f7c15482bb007203d497d84a30bba1a5c07640f5800a0ca433582ba814b0004278832f09da139c26f854511da0a2c07d800109e20cbc27684e709be1514476828b02de02aa02ec00109e20cbc27684e709be1514476828b000a0cb435780f5029a04ac0528129275e093c02e80ab81562f3202ec1a302de01720a6c16702d22f3207ac00109e20cbc27684e709be1514476828b09861acc35786b107ca0534afa80f502e63344b5282710c1a312c657854b195a0a8c29a4271835e068c2ae89ee82e70004273832f09e213b426f854511da00141969489049d03d635785ff02e615ac13881a301ea312a0b9cca902ce317a0a6c4e709be0014196832f0d5e13b40528129275e093c34a82cf183d04ae625816f178903b699085ca80bb1abc13885ff17e1005e0008513069e0dcc0008017002601bc998834f2b7e017410a812b04e60d840f481730652047c170807b024603b40008013072605320b9c63d02c70c14162412b8002005c009806f26620d3c2ee805d042a060c945804d0b721dcc1698d33091a31ca037d20d0002004c145805d00c201ac0d3401780020d3c28983730002017400980170016)) (q (ReplayFast.packedGroup 6 0x7b4a0a8283058a4c820fdc215282a16bc2d482312da64574006800b0632409a0f6c141088a16ac0b081fb0116020c21985a903da0fbc06e821f8c1e06720fdc21f1ca507b626091ba83bb34e40e3c041062905862d785ab06a6443c0fe9178828316ac8e483530596396c8d6827f27f202642ee805f08b102c64ec8a9315520ce40d496928107000c1d382d503aa0efc015844f12be13c404c8123012100ae0a4802a805f071c165916a805700ac00183a7005e020c253869b07f20044339819d063a498a015c45d005e020c00183a7016205840a0802b062210942558056828302c40178161078e020c01780b105aa11140ee8011033a017c50c81ed0baa5284203814083db52f4b168a78828300bc16a844503ba093c0a0805f00060e9cb3f845d0782005490d8019089200ec21a828303da1a3434b85ef0b3210ac1fb855283db004416a86cd0d4a1754324862f0f96487435c8a93297a2afa0eec1752969071e1d3831307a502c60a0805f02ea120418280b1088900be01782a882c3000c1d3808307f205d434e854b00e9020e38081d505aa0cb420781230dba00f431383a304fe020c0488179002a0064b4c80610022499c0b0945100260a0c5da4161a2ba5bbc3ee827b0502231a048c2d511e2126c0db4083807a09fc31386a480d302448b9402f864e00960ea8444800707b40128003005e01a41d482d504e607ac188802b0956120424281590106036c0ba805705263dda06dc2d504e60aa40f58311005612ac24080db083e1a5c049c05723ce0f1a041d0310b7e0fac1d782d504e612140ac82931e3605d40ff900d01062702034c025000607b481f82d504e607ac188802b095612048d4805787160612017c025000607b401791a7277e0b54012800305520ccc202402f85aa009400181ed05520ccc017830300ae0fac1d7807f05aa09cc0f584e109be0c4401580db00d205e4478849f01261a942ca940b245650ac90b81dd2862099c8a6409386220334049915107861892049c27d047225d2034c057283e120406d9055029a478a02bc2d504e6024c19981c6805f0094001831103da00ac25583330902056450c8015010a53ac25b9653007600bc9df8089110245f2017c2a906660b5424284a109f61a6c02b83f8804b07b406d82d500be018c03e8061094e13bc26d82a5004a0c3c8cd807508c61a5c8e6402581220ea40ff9100800707b406d848502b2000c03f8037007600e450c802502c201a40178293213105867ac8f57277e0ea47ae402f890a01a42df802f277a0a4c0fd90ee80d301a48b393bf22d501a61828069277e0afc8174069860a0afc8194025800600e40bc8037060a01fc50c803b03da036c2428159004a4ef424f93bf00d20584113829303ee0afc8074227840a0c1482091b307c2440c16489ca82c308140fb8f4080d30c1411380691e560ea4798406982c201a40c58ff705263ff2113ce8f07523a220b0d077048e41f2034c06903fe42b2034c3a908ca43341648a04804b00e401b830500fe286401d81ed01b601a42178161044e3fe47968e8b20f211940c58a050592009485d422780fe00e450c8069085e089c0fb8f3e844f07b406d807f00762864034842f02c2119403a4161a15207dc8804069807200dc03f803b03da12140ac836900ae0ea410290a880af466c1e68f711d620a7423280ff0e2e1e7c113400383da12140ac808507be0fa40018175005e015c8cd904b1ee21194019822d0f3e4a0438b838d0b0605842be90b52816472c14a80d101fe3ac202bc159090a07b40ba802f11e2051c16a8057040a42a40ff9101226215a44e092c304c213ac2ab90650dbd015e0ac848503da05d40178147052607fc79f938b1eea18a41028f731e9620bc796402fa2ce45cc1498f58800707b404283e907be12140ac817906b2507c0b0806900ae459c8b98fbb22ee118c113879f0f3a4a0438d838d005e000c753936126363bb2034c069010905860b0919b0afe47320b0c5790aee468202bc48500ae44248868fa92202118c111879f0f3a4a0438d838d005e000c74b936126363b8a02bc1ff23363f448e68057058e118c11181610f3e000c940838c86b302141ef83e906b2128c8b981f700d24422251c3df00d20814268435987be0fa485a909b03fe41e4034c0690ea9036e16a82d305e6113c499895f09da036c04241ed85aa0d64179893303d90d6601e84a30b2e0cc41ac44a384fe1bd401e84a3216a426c26a808500c207fc83c44d589460f9404444a38dea128c26a83e522e113561c386f509aa00f4042806109a307ec87844a384fe1bd401e820509a2021403084a289a3081413f82d50dea01f41f283f30666051c2b484a383ee4422117c139219e02b4268407b804a01ec36a41e585aa13ac26e822f0ba2128c0f28270861f1a6c25342eb85d60c3c8d34015801a005404244fd89fa0b2c1d48f7089fb3db418e8f6887a70c748b3430f85964702175c31d0752466215fc465078d09168918e1903fa437a0dbc1d5030e4932089c44f09d900ae19682f3022613f41998245013a05d404181c7065a044c17984fd048a02740ba808303d6075415487d71382329c1878697090200ac1e381b7055b27a48a64245865a07ac0ea82a90bfe044c34d830f02ea0ab411d82451d3d0ab6154869b061e051c0898175065a) (q (ReplayFast.packedGroup 6 0xa440de840f09ea12540734027870e111404184330bba01cc0ce830124ae20043c083b3004d02f633982bb08660fe40ce83b324c502de0128159016e1a6c08a82ea816f0dfc22c85dc804b0a5c05b802500e60aa40e482cd07be0fa41a080bd05a20e5c18683230c0a03e454980b707e217841cb861b0d52043c1b38645297219a41bd40f987e22c0c91880b0817b02dc0e4829705520b341ef834107e2067405e9509297a175402b81eb25060d4407c40bd8552072414b82cd07be0d0405b821f07e2177405b8185082a07ac09780bd06a24a0c1208468825f07ac05b829305a63aec1a8812e85a70a0c16943418bba0c9e829848d1f25072619382a903920a5c9b285dd06020ecc8e84327852e4d942ee830106ed009614b8341055205e414085dd004a0f7c19383e90d522c44a0f88c6868302ac140829702b20a941a7834102d2458a1a0c60720d90c9e14082fa85a72bf41e4429780060c9c1d389ea846718943038efe844311241fc80d50875078648686a881e70b54089839b0121030678a9021054e406a02cc05905a630f442f922d07ca09ca053d01d063a4082048c09101e501be0608de506a6412a02cc85f023608c2016c02d031603fc31080a68087010c0f0831302b201bc9a48039052e016424282331202059a02ccf8520620fa41ef9033205e01642ce8220852f01bc9a4804303c20c4c0ac903100720fa41f2902d08c640dc9e0941f11ed01be14b806f058f12c42ee406f80de01d214bc15d0086078403783131f7a0f7c1fa84a707ca3ee403a84630d2e0b1a110c3ad0ef64aac11041679f0a08cc24793bf08460d02037c04303c20d640ae81671e1e00e40ae8159052e35547d78281050601bc040435980860784189903107be08cc27885dc86831c0c06e431b896201d2189c1590086022c0f0c6fd03c1017618d805c86074c8407242f58ac622641c442b383622fbc090407b85ea01ec18181e382220d0400882f5050648340f1843d043e05820f1d3690566078a181c2f505e701ec179807105064834503932080f701ec038936901ca0a0c6f7941f02aa05fc235407b8d3a01ec92584ca85eb020c04542f387f203941d3800301150b2618884aa858f05747e14297a6423e12149c29309160f52149ce77091a3aca13fc59305c2502c5e5906508524f8a13dcdaf059636c20f6c36b03d909a67e883a91f9108c60bf803d2b6d08764f6827283f3027417583a7000506b62408432822b00f4049811503aa0cb42ee83bb209206b424584f901b90456049803d0e020e842ab82f3020a04542ee41efa38212347ec411586660f3c328887c812700f41548333058607bc1458701079e1de49da81150126015c17a41ef85520ccc01e81d5065a0eec2ee81ef09f209fc34e84a90ca211620f7c1d5065a177401e83bb06020ecc8e04169843e10cc0b441ed901a37da05dc15f01760c120eecdc5063a370a0e3c2d5097d065e22782d305aa257c499808481c30b54138405185062094140404180a203840cb838e8013071c1a980090082470a0e3ce59008301e47179741038e124c020860f1cc5071e004844b096a071c2078bf11c9a0f2c1138173886e111a020c009096a112ca0a8de7038e0754055862501a609a43e8400d89a60102004c00d00120e1c259400d801200341da8e58801b4da4159974280134da45bb8173001a00240f683cb2e464ad400596d3086e103c1794173801246c42d6817326d244142e3858b03f242ba006c00903da0f2c00684452351003644f82d503ba07bc006800b254a1f6c2ab839d08e60de20f6cd8d1ab616242b64173801238fc72e85890b5a05cc5ed83a082e716245f883cb2e464ad400583a3086e103c0b94009857a38fc72c8bf1079607b4004849d03ea16dca2f81dd254a002c0f741f583aa103c24b41ed9cb216fc1e5936903da0b54183881a83db1774a1a848f1ba5077614b90b283a30ee41db855703e907161b0821c803707141a9801a838b386418e8e1c837b0c7464d416da31205b4731416182c20b2c25c41bba9f6057c2ff406980424c02017c02f00d106c60d59135076a38720a0c141091612347e54141883a3f22072c1bb057a0ed482040c1857a074205fd0ab073a1c041cf855717b60a62049c2f3113e030200ac5af0b5216ac2b085570ac60fbc14082830026024c0e285dd01ca172c00a80bf0879005600a921b03ba20840de40e5843e0c048ec40938506004c14085a90b560fbc04984450d3a03942ee8099010607ec264843d043e0f1c23184b881cb1a742d58093088a16bc18080e50b96402c81781f703fa3fe46f0805f27ad03961418013050216a42d583ef028216bc2df821f033a442c8ba8d710cea0a141b681f714f20f1c85b81c10811024e0f685a90b560aa41f7869d0b560ccc08485dd086616a404980e5043e12b2072c3330b9606c4113847d023605d407286c2844f5b4c13f804702fd024e2ab82d303aa0e743eb8093036107b60f682c3055107b6222846f0505077602f8b8d0109058625c83b51c9d050611385ab01ba07b42d483ef02c20a0c009814103ba08c205fc0bf270a05fa0eec03d2b6e4e1405f4141844e0a0c0098281042a07b42d485ab07de05840a085af0492048c0ee840f052600f413f8c172b6e09ec190847485270374118c21f1ccd089e2d580dd0282) (ReplayFast.packedGroup 6 0xe9c025806307b600ec9e78003251e155c0ec805b0179012e00582cd013a012c1c9839521c64194417837c80b708ec11c82de8057007c5a081d8801700ac046805b26d25af4871809d050608e403d83b928be0edca1a800b0d4a155c0ed941f02fa5034181402b811a4da401593651bdd00ae046805b00560bcc015808d00b606c2015c08b032e00aa046c05b26d25c8c9df85ad0b8e162c04681030b0e078a046c05b17de0b2202dcc0f011a02542d9805b0142029c05b81d50852334c03681e524fd02de37a812325fa4da4651927f05aa075419984f4814f165c8ae90651169028693f82d50dea4da40508c7b060d0286599840f19a6002c93f86f526d2328c21b83a30022499a04ac09526d21bd46f74095812a103c04680050662165c024813503b22d0400f85b701420b5421b85f727310286a1a88ef083228bc37a9369050201440d1832106aa0284124805909064c840b240a1881e11d40bb815b0872259204ac08d012a02842cb80a5a0ca0df2050c6f526d20d7a04bc1d50659025637a936917960d7a046c6f526d2438a02dc58f0d9501161f684c4805b16fc011802d00b6011404e808d28b204d402481390b2e433c9f1834905c2046c1b88c3908a652bc050817a811b008c2df8045013a0254016804b040e013a022c045004600b404b969501290116011802d012e025402d82c3008a16cc3eb80a70c5208048734045805a0114947806d004d0116011802d011a025c04a805b0762017412482bb0586093c01185bf02fa281c24c80a5114e029c02290232a8a2fe2053c20121c902962ea943d0b9e00a427a4095805a008c04a8097a77a4e44945409580460564016808d012a385c1238dbd0b7e5164a0f8a06812b0f5c70d408d80b6008c22284e880b7008c02d808d09d210646048023011a016c274802d26d216fc04a8bd903ea306c0119458812b0af4046c1310b7e008c016928b21c5016e2df81ab00ab0b3404e402d805a008c2df801b0532015412782c30532017416a82cd00e20c540be890d008e1a94478849b030e13d404a809707f6154c2cb858f04960b3c0694055804616fc00d8299059a0782016c0230b7e0a64038802d026a0164198402d8bba16fc011804f28b2081c70c848d091637346fc8e22804702c401680e7011a03040128023016e0f7c03f807d02b203ac05285dd1152015489a8f4f08ca08b4053879e80ab177416a81590b3a088c3ce8011260a0eb402d805501e60a9c86e8ee70ad2462c98d84db01de44e2079c2d51e723afc2b4918b2636136c7a980ef8336087a075d1411e960a9c89840a5816200b4073808d0182008c03f8159014a44d47a78465014e1e7c10d40a780664a0438b838d0aea160c2be908d22b2076c068829501fe3a82052c48b005a023401280a5227637e40ff90dc814b023424580b1004a0a9c7aa8df903fe3ce2046c0e7016200b40ac80a4805b008c1f283db227e44940738025011a00b42ee408d8666449407380b1115212dc156402d891645546fc82ac8047039c07780830bba03cc9b281a101ce020c9b283c1081e1064aa8803d086617740ea80b106da0c7468a91231e96344c8a18e9d004a017c05383752296092421f80eb00320234011802d08da48f2016c0e70d49008e15c839900b2008c2d891448047344c68a81d507fe008c8a382a1024e00b416b85e313f503ce07380b102b2045405b40ef81ce02c40778445229a02dc18e803d074244fc2ab810481df039c058800308060e9c1e040e78162039c2ee80831a72044c15581ad22663d3415f901e81cf02c4073823101ce121491f80ef2262122c89d869b099903be073836d090a48fc00380b1059640741e383810d3a11fa073c485247e0fa489f848b05521a6c8aa40df88be037206dc3e7022902f604e80b1016f44cc8a69125054e3d32058c175004902968909127048e3d22050c06d02ad0246079811905aa0242039c36d0bb9009e0be8025804e01fc012807307d20f9ca00869d0d3606b41b9841f0bba172c0a0814d03bd01ce01282bb004e05e403f803f00fa056405286730d2e01cc04183bf059a177421984e30a424a443819611014205a40ce83c70d5a1b443ff88030e0e13940f780b1016e20dc0778135020e110c061848d027502de58885b911b602240a9820504c645fa058c44d0a423ef47e78fdd18ea3f6c23081ff0df20d3c3ad8fab08623b22050c02700fa0294039808325221774166887c80e7029405b8073042610cc19780130d2218ec1418755118d01ce01282bb058605e40788073014227344e880bd13b6580405840bd8ec24874a4a80b08143028455495d5068e1c543b08a8b03a60dba050c0a101be063a05bc0a5004a0aec1618073016e16e41478691017902de01282bb058601cc05b80db017b10cc0ac81690179036e01282bb0586009c03e807307e6036c12780e7065e004c31d40e7843e02f607c8184816f009415d82c3118e0a0c0098057833a015ca5e8184814b009c20f81790d4a507c2ee80a507be4a2c41b40a5809a02941924027804e0e9c0019364808b015c1978044804f02dc22280830866177401282bb004e16fc34e869b03be172c026819d050a02f402c836d078d02f612d8a69053e26ca013c0b7088a020c2ee83bd02f2009415d80b7088a020c2ee824f0492048c33980bd004e)))) (q (q (ReplayFast.packedGroup 6 0xc011801a8057001400180230062006a011c01f000a000400181d50e66008c0e385dd006200ac2d782fb024205440108419081e33dc45f810280630a0414193e1002d008e011920d0505008e002801f0006008c015c5c70b120482011c5af027a16bc1988102803f001400180450532008cb6980472afe0a0c00f4023800a000c14c80450b12171c2d781c7003e0a0414193e10419007e00280030415005604c81092dbe2ff2009c2cd000a000c13181e91682007c1c98044800b000400a80050006004cac8929f011600ac1f5839103aa09cc1a78023241a031c13e803e8047177418d878905024c8476640138002004c015804d000a0004009802b025a005400181d515c609cc15482d10d3656442ee933d08aa0d343c4401585aa00040114005800200ac0ea832d00020014045802b0062004c02a8427002a0a0a02ac1d526f60872018c003000a0004ac8933d0056022c1f5891527820e4c2ee8031194e029201fc42122a10016002803d00060004015808b278202043e3839304ea017c12980970bba0bec0e287e0800b000c000800500560fac01f404996422a3a01fc001011500160158013000900ae166808a80270f9c0454005802600140158275085e16bc1b0812480572b8c26184e500470efc045401383aa16144f6842715c61f3c03082750b8a0bdc138400584a604aa000c0030002001c166800507d6016c4d44005800e0b3400080030b2e012409a81390692004c10b802b011a015414c80b100fa00fc45196c300ce00145f385b1135a09d413f84e50949001609c81350692019c00292170046099c95785bc80cf0a0401140558002165c09c800700560b342e1808c8057001c1fe8055000e0b3400180010b2e41940118299009218940154055800204e411a859720ca004c09a81d5000e0b340028003019e0154b0495e72c1a09dc14c825300a10156000859720ca001c166800300aa008c14c405586ca0c840008005026a04e40678013042e01240ea8007059a056400183e700a22f8c47882750bba4f4c1228025050e44b40fe90ea80a301442ee878b05f5014618780e08027001c1c88001027204d40248597059a001400186f7019a073c10a80130532019c028822f0192491c02a84bd00fe09bc015c5c3005501fe0d6817b085a075c5eb4055842a0754214824d09e60994158964c80a3001c16680010272004c0018299002b170c2f7401383aa001c166800100fa4fcc95484291796008a003c0010006001c84f801300e2162c84e85c7027a005403840078002001c009c13500b24572003c0010006001c028801300e2162c84e85c7002a09d2028c003000204440388013807602c4adb40078502008c09040018026001c04180b10bba014403085af27f200049c39341006e1f8c2484001800e004c028842f00c24fe42d780b1059a01fc0008055050617bc22188390c290156011800680a3001c02880228003000490d4051800e004c0018055059a014400a934080a30b3492482cd02220a0c0588051296a0c6202ac15901b60a0c1648241009b0c44261404b809e07341018e19091a3732012ce190916388a003c0070552004c0018007008a162434d8025072a079c0d683fd0b8626a4025804d0112214402a92dd033e09b413580a12e0a4b44b8b8094814306b490a80ad0fd619bc2fd40958bba001c00980251352012c02680030b861a6c044805504da36b406f80d71c35022605c81f105f6177202ac04d000601142c4885123d2108474f404d85020a0c1318b408097001c48540258026000c00380450b12171c2d7890a800f004c00182cd004a012c00385dd1432051496882cd00f604f2003c013059a1ccc0018025000e04440b083ef043e10f2025c2cd022200940b0873307de056425381690879009616685890b8e16bc00a81028027000c0098025053210640384025802600dc058802500be52d4166803f077e139c9f9802305020a0c11e844301d24abc41b4031834a01540254013802600c40264055840a07fc9ec9078809b0b3441b404b8096095c0fb848d2211012e85a848d1f3d00c6001800b0046004c00182cd07d60e4c005803f00fa245404185dd05020a0c12e825f04c2110c04680890b72012c102804d01da00c2025c0830bba0c9407d803181d208fc1be40138006002c058823124920882005c299059a006c005828104c20ecc03c8da91b6603546f2400b85320b340388417001207b41a9831d1bf636a4112801b05064c541a4835106020a6416681ed06a60c746fd801b0506004c0538ca300e2103c0ac81d50fe60b5421b88d5171600c40ee8047101d000e00580950dea000c02a804b059a028204ac00b00060b3418882da80ab0f642e682da8007002c16680950096015400180a181420d7a001c283059a0e9c1ed8037037e000c94588c6812b002c02a804b05060254050c357077d02569df810280ab002c05080550b5a17bc04a40558142012c00582cd074e015403187cf00064a2c463824113da0efa02ac0a100aa002a053c237070a39b2050c6f500160f640ea82cd016602b41c984130142029a05bd3211349029e025928b1bdd028616a962b0762047c3ba408d83aa007c2f785a08097002c046804a812b0b34164405b83aa016a046c2cd03aa16b41ec858b003e016e1fb91ff01a2130a025c00b059a) (q (ReplayFast.packedGroup 6 0xa0c8b1402185860354010841480470b0c168801d152a183c011401f803a0b0c1688a950c1e007c011c7210e4a48643e6969d24ad007e10c82c3003a0b54002843309b2138c208867d0cc6290c0c6847c803b06a419c9213003a06a400282d109ce007c53b8219157e03d41a480cf1052181c532891f0e921d8412c401f8352007c3b08564803f007419c81a905a2136427187151832587c5558075041e2afc16187a6803b0ce40d482d50bba0b4426c84e3136a279409b875f0ec21d8c90c87150f9a567c5438aab004629dcb0f82e900ea083c00e8abf003e0c04161840b25c245ea011c2d1067206a44f2875f2432567c3b08005187a086403a8b93157d008610c8a69068a11bc0da821114861e4403a809f0f55007e0138004803b0b344c8401b868a0db2002c01f003a006c16a84d909c600149b2842307be257c0df4005803e007400d800505aa12ec01086a904920be2010c15b08ee027412480ae803f006c00282d50b5a4efc947806d034d007600d800505aa00740159321003e008c01080392691007e00e801f0056006c00282d502aa0cfc732928f25220092015c01b000a0b54080811d0216053c0d3802380c6020200fc01d0432006c1ab800505aa177416880230202042c0a781a726ca4efc21183df00c61c0c0e182e3031207cc00f4023803a006c00282d50bba4c84011802125f609540aa402382960d5c16a9365277e0f7c9a48167056e22aa00ec00500464c8409493490046007400d835705aa00840369435251e158c2ab85c30ce20b0c15483df281602da011c0050046055400d8063001e0202011c01d00360d5c00282d505a221ecb3b9331251e4f341dc80c90ac6155c33882c3299e550c93882a90a0a0f7c13a8342803b006c16a801d004621ec9479291077200962e186a48047006c00282d509b2057c0cd802302b64d949df842307be1c0c352402385aa138c0a8803104a2000200ec01b06ae001416a932102524d24010806d286a4a3c12a85570b86076c4d2401b803a006c16a85dd10fa007400d82d50bba0924193401d8036007412480250009007600e801b000a0aa4015869d00460a62015c2d509c612a46ac865a803b007416a802125f600140aa802385aa095200ec2d504aa006c00e802f05aa0084015802303320a6416a815109c60aa427c869d11260002011c249059a008cb8586a88057006c00e802f000a00ac1f6403185aa2c9a017c2d5004201a421e96d300dd007616a801d021a001200ec2d509c600bc6ac9621003900be00d80050cb600ae124802585aa05aa00dc00505aa4c84012802b04920b34017801b004200c40199709006a35542b382ed0d5100d600d82d5000a4c840158249004a0b34017803100660084185932c806713640af81bb059e02a47be403184320cac07b401b804a00ac1668249003500be990802b04920094166801d003700140ae801a803b0b5426c80211ab24cf400e80ba805700140b882d502de010c7ad8d591c55009600282d50219001616a82d1051625940128345055200ac00289570b7e0a12015c2d5093a5c8c353402580560092001c2990126000a015c9570586258c168896508d653344a7402585860b444b289572b86258a011c3e32155007e3f98049062e04cc4da87c31509006e7e3801b051605c47c9401b9fc2009400f8dd507ca3f340118fe502b202c400d401f8046007c7f24025888a3f82011cfe105563f842228dd504863f841ee8fd700463fb434c8fef094e122c2ee40239fc20f8c1738fcc803f08247e3401b848e3c42007c00f006e031a00ac4af12c5004e0c1841906520c141a5849505b1002e2228003083200141988013007a002a009c0030c4e1aa2002c00509221772002c5dd00060c7c20b8419074a120c002932108f500162ee80031aaa34c418091d5217a3ad4112894e800701c401780030162022a001c2eb0782000c27e85dd06da0c048cd8005079a160c009872f24ea4fec01a4013853a11042f44005a33600cc0388a1f194e00ec88491cb0506427c04281b90afa08e4224805f0876023c13484010081000e03883a9063a0814854803b075500060028003002a0b3414c80450b1200040ea85c30026006c046801f068a1a6c990832d070603742ee84bd08bd006e02282830272040a009c015002604c42ee40138006005400282cd053201144d48395003637e403588a517a2004c1418025009e080c8924013802a0b34002806b0bf6000c14c85c303e200040228589003e004c990901e8037000c00a8005059a0a6402289a9003607540118b410c4a098c14c804500960144065813480470a0c09c804a803f02d4046401b87fa005600d8111000a1ccc000800300f200ac2498031003e0054001800500361ccc000811100f200ac249802300631774180860f1c9d00ae0868079000a006c3998003003e0054001800500361ccc011c0990046162419885c70b5e0d8c14081fb0505008e002800300f6048200fc00503aa0cb420b807b0565005600a804480370ecc03c80030002001400f829900e2105c20c801b0046103c5f68beb02e6392a00dc2830035008e038829906624c541a48351025201e40ee83b3004639ec730402380e20a641988dfb0546119c1148982803f0014001801f004601c420b841900560cc401882810506103400b4031800a) (ReplayFast.packedGroup 5 0x19cc53c864914321a942ee943525ca2062005c0010046009c005802b01560f0c15d801106ce075427b8445197217740439063005a0a041e2839725c24dcc8298ed90912121c0c2801d0862060437c84d70ec21ca41b7896b166100ae001800b0002008c54a8abf005e007428583bf0056051c04189e5058205fa015ca950bba50d4180902f06da01d402c83d08017276c000802301560f0c15d801103aa13dc2228cb5197217740439063005a14a414083c5072e4b84302937320a63b6421884870f52274400589d88003008c0008493005600bc2388011058e01d2017cabf13b621dc555402b8006000424981d5077e02ac54a807701162eea000c023005200040c24029803a484a000c003077e255c03b808b076600043968de4804b01dc6ee86510625008e00181eb05860a9200bc71d002d007619c801c801f014c00740218a16065200fc05d1941006e30785e124720bfc918400b8bc2496a002c5e10a0e0ffc19d94952462487c3fc86050e1600a419e828b005a0a04141845713b60d6c15780c505de27240e089ca80070b54002843305a2002c4e689db06b6567c403870b000603144e4400385a20b5400284330016276c4e6959f06b6007490980270ffe4874a5e85d501fa16fc307815909ca136461e821900ea27641c585030d7a09e400d8649138a092435295ab08524b840568003053201f4ac980b111465b0a00ec335160608644e4400b85aa001421985dd05a2139c00e8a950c1e007c5498185240a290c00580230ffe5c4c5d68a57019e29a4932802100e9008e005801d000a0b4454a860f003e2a4c9028a430a160d1c16a8433030a13642718715243a083c0c981912ae2104404d80f10baa52b43f2822b059a4572005c01d003e2a4c285800505aa10cc0c282d1152a183c2ee84d909c6002c0d9802500461ffc401921d0e0e55c483d85d50c920bf423e81b501e203540ca4023800a002c0d9801d05a2007c16a8433030a008c2ee4025800a002c0d982d50866007400f818505a21774390921900475c4c010c4510001002e00e801f15260b4454a82d5000a1774273800b0e421ca490c87f92e262eb43d68d8b14ae290c0678a688017007400282d50866007c0c2845b1526142c1a382d1152a183c2ee802114d2002c0ca80f10046045c000855b051a1974b61402385aa01ca00dc2d500361772005c00505aa139426c809b2612175421487e504920b3411381d1001500863078d8b28921fb406a92190f1e0ad409d401f85a2007454a860f05aa001421985dd043229a400f8021004a01d40119448804b0b0c15482d1152a183c26c84e30cfa198c14d84791a1e))) (q (ReplayFast.packedGroup 4 0x84c05580168013000c00781af02b20024036802326422a4c10980ab002e2a5490683bf0c1e290c952801119a6178c172816c801f0024970802300160524007801300ae0aec04386a68027000c0368445286a4ad416e80bf03f1003e001806d25c2008c1df8123286a4ad4952809101060bd424c86a50aae05fc33881b70d89002e011849308d6003a004c0272642000c0138023042602ac152800b241a0efc0048493001f0054a5e895680134da40d78a93152a290c30780a30bc60cdc49582e31a460022005c28b035e005a000c0010026003c0a4800b0516084c0558023002e006c178804280372a1c53e801b1509005e5498a9500362a2a009c003001e0524005828b042609cc22280ab003e004c00b86250699004e00983df0039004e01185ff2756177416784cf091a3e32007c1490026003c7ce40138292002c1458013003b0a0c93040178306005a009c14900160b140e580e302c601ac145926104720e0a005c003042609cc0558149003e48341df80130836002c00880e5249610f2008c149001e4c02005c07702924d24012808b15950006005800100522732000c0030002002c3678023004e183c0148a93030a0efc00895d501e205fc04193650bba0c048279269000d00460118a930d9e183c390872924321fe492b94d920f6) (q (ReplayFast.packedGroup 3 0x6dc006808502fd00360019385001a125415c86a48023000c1df812303aa09cc008817f1b6209ec5e0800d063a36ca008c083016217741808ec2800f052430780272672290c4e686cf0022536453c8a190bba0c040da87910e2a4874010907b000e033411940079432177418081430512001c534931b05423a9a008c7ff10061c543838021036a03c42ee808302fd003e00180231526002c0a486cf00ae0efc013860f0012030c06a89cd240a290c0038a7906ba10e2003c2170286286409f80190bba02cc180800707661cb4758400b8046002c990800f035e084c9068a930156290c1848a94801f008c1459321035e) (ReplayFast.packedGroup 2 0x230002002c0a48003033a02ac0ea81850002002c0a48003033a02ac0ea83f1004606a400289d88007000c005814900461b3c02b83bf000e0ecc14240078006002c01181490d9e015c1df802702460754139860f00122a4c00789cd0a160d1c00380d903164c242ea80112a92491c03284c7030e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35216 : (runProg 6 (evenMask 217) (s35216,get4 s35216 0) p35216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h44 h56 h64 h72 h79 h80 h84 h92 h96 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u20 (R u8 Z1220 8) 20) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R Z7409 u80 80),(R u1 Z3 1)⟩,⟨(R u20 Z999 20),Z5128,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨Z2785,(R Z6805 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4231 u15 15) u79 79),Z7498,(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R Z5252 u15 15) u79 79),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2187,(R Z6294 u80 80),Z2187,Z2187⟩,⟨(R u124 Z3026 124),(R Z6942 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z483,(R Z4551 u96 96),Z7588,Z483⟩,⟨(R u29 Z1470 29),(R Z5532 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6432,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z7143,Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4982,(R (R Z7710 u40 40) u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5732 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6616 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3654,Z7290,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R (R Z7428 u24 24) u80 80),(R u65 Z30 65)⟩,⟨Z1101,Z5156,Z1101,Z1101⟩,⟨Z1969,Z6088,Z1969,Z1969⟩,⟨(R Z2835 u120 120),(R Z6826 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4327 u96 96),(R Z7517 u92 92),(R u8 Z262 8)⟩,⟨Z1323,(R (R Z5276 u15 15) u79 79),Z1323,Z1323⟩,⟨(R Z2236 u108 108),(R (R Z6320 u40 40) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6976 u24 24),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z504,Z4652,(R (R Z7633 u24 24) u92 92),Z504⟩,⟨(R u93 Z1491 93),(R Z5598 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z6476 u24 24),Z2382,Z2382⟩,⟨Z3451,(R Z7200 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z722,(R Z5011 u96 96),Z7738,Z722⟩,⟨Z1761,Z5782,Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z6684,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3729,Z7318,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R Z7447 u80 80),(R u65 Z67 65)⟩,⟨Z1137,(R (R Z5210 u15 15) u79 79),Z1137,Z1137⟩,⟨(R (R Z2077 u103 103) u120 120),Z6150,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6844,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4428 u96 96),(R Z7542 u40 40),(R Z299 u72 72)⟩,⟨Z1358,(R Z5432 u96 96),Z1358,Z1358⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6354 u24 24),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3195,(R Z7042 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z542,Z4909,(R Z7654 u24 24),Z542⟩,⟨(R u29 Z1507 29),Z5632,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u108 108),(R Z6515 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3530,Z7221,Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5050,(R Z7770 u40 40),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6754,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,⟨Z3767,(R Z7349 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4205 u15 15) u79 79),(R Z7477 u80 80),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z5230 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u44 Z2148 44),Z6218,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z2983 124),Z6871,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4512,(R (R Z7570 u24 24) u40 40),(R u1 Z408 1)⟩,⟨(R Z1409 u92 92),Z5467,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),Z6392,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,(R Z7096 u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4932 u15 15) u79 79),(R Z7682 u24 24),(R u44 Z574 44)⟩,⟨(R u93 Z1590 93),Z5673,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R Z7244 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z941 20),Z5093,(R Z7803 u40 40),(R u20 Z941 20)⟩,⟨Z1854,Z5992,Z1854,Z1854⟩,⟨(R u56 Z2748 56),(R Z6784 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3855,(R (R Z7376 u40 40) u64 64),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3946,(R Z7413 u80 80),(R u1 Z18 1)⟩,⟨(R u20 Z1009 20),Z5137,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1948 u40 40),(R Z6054 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6809,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4235 u15 15) u79 79),(R Z7503 u24 24),(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1281 93),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2194 44),(R (R Z6301 u24 24) u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3031 124),Z6949,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z489,Z4584,Z7599,Z489⟩,⟨(R u29 Z1474 29),(R Z5540 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z6448 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z7169 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z671,(R Z4991 u96 96),(R Z7723 u92 92),Z671⟩,⟨Z1723,(R Z5738 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R (R Z6628 u40 40) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R (R Z7299 u40 40) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4123 u15 15) u79 79),(R (R Z7432 u24 24) u80 80),Z35⟩,⟨(R Z1117 u24 24),Z5163,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1974,Z6108,Z1974,Z1974⟩,⟨(R u56 Z2841 56),(R Z6830 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z281,Z4336,Z7522,Z281⟩,⟨Z1330,(R (R Z5283 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R Z6332 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6990 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z508,Z4672,(R (R Z7638 u24 24) u92 92),Z508⟩,⟨(R u93 Z1495 93),(R Z5603 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6484 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3458,(R Z7204 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u8 Z791 8),Z5019,(R Z7743 u40 40),(R u8 Z791 8)⟩,⟨(R u39 Z1770 39),Z5806,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),Z6725,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3735,Z7323,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4172,(R (R Z7453 u40 40) u80 80),(R u65 Z71 65)⟩,⟨Z1143,(R (R Z5215 u15 15) u79 79),Z1143,Z1143⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6174 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2946,(R Z6848 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4448,Z7552,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨(R (R u44 Z2267 44) u60 60),Z6362,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3207,Z7064,Z3207,Z3207⟩⟩,⟨⟨Z554,Z4916,(R Z7658 u24 24),Z554⟩,⟨(R u93 Z1531 93),Z5641,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6524 u92 92),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3538,(R (R Z7227 u24 24) u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z5060 u15 15) u79 79),(R Z7774 u40 40),(R u20 Z895 20)⟩,⟨(R u44 Z1827 44),Z5968,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6762,Z2681,Z2681⟩,⟨Z3826,Z7353,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4210 u15 15) u79 79) u96 96),(R Z7483 u80 80),(R u65 Z127 65)⟩,⟨Z1184,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1184,Z1184⟩,⟨Z2156,(R Z6234 u80 80),Z2156,Z2156⟩,⟨(R u124 Z2987 124),(R Z6880 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4520 u96 96),(R Z7575 u24 24),(R u65 Z446 65)⟩,⟨Z1414,Z5475,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z6404 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3291 124),(R Z7114 u24 24),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4955 u96 96),(R (R Z7689 u40 40) u92 92),(R u44 Z580 44)⟩,⟨(R Z1627 u24 24),Z5701,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2515 113),Z6578,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,Z7248,Z3620,Z3620⟩⟩,⟨⟨Z980,Z5100,(R Z7810 u40 40),Z980⟩,⟨Z1863,(R Z6000 u40 40),Z1863,Z1863⟩,⟨Z2759,(R Z6789 u80 80),Z2759,Z2759⟩,⟨Z3866,(R Z7391 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4056 u15 15) u79 79),(R Z7419 u80 80),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z5142 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z6066,Z1956,Z1956⟩,⟨(R u56 Z2796 56),Z6815,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4248 u15 15) u79 79),(R Z7508 u24 24),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5263 u15 15) u79 79) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,(R (R Z6308 u80 80) u92 92),Z2203,Z2203⟩,⟨(R u124 Z3035 124),Z6954,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z496,Z4596,(R Z7604 u64 64),Z496⟩,⟨(R u29 Z1483 29),Z5580,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z6456 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3393,(R Z7187 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z694,Z4997,(R Z7728 u92 92),Z694⟩,⟨Z1749,(R Z5752 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3682,(R Z7305 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4138,(R (R (R Z7436 u40 40) u80 80) u92 92),(R u1 Z43 1)⟩,⟨Z1122,Z5176,Z1122,Z1122⟩,⟨(R u39 Z1990 39),(R Z6124 u24 24),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z6835 u92 92),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z291,Z4366,(R Z7530 u64 64),Z291⟩,⟨Z1350,(R (R Z5296 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u44 Z2246 44),(R Z6342 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7003,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z4692,(R Z7643 u24 24),Z512⟩,⟨(R u93 Z1499 93),Z5610,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R Z6498 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3496,Z7209,Z3496,Z3496⟩⟩,⟨⟨(R u8 Z795 8),Z5028,Z7754,(R u8 Z795 8)⟩,⟨Z1800,Z5841,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6739,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3756,(R Z7334 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4188,(R Z7459 u80 80),(R u1 Z99 1)⟩,⟨Z1147,(R (R Z5221 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u109 Z2115 109),(R Z6185 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2967 u60 60),Z6853,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4466,(R Z7560 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1400,Z5449,Z1400,Z1400⟩,⟨(R u45 Z2299 45),(R Z6370 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R (R Z7074 u40 40) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4923 u15 15) u79 79),(R (R Z7663 u24 24) u40 40),(R Z561 u79 79)⟩,⟨(R u93 Z1535 93),(R Z5654 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2499 49),Z6536,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3566,(R Z7233 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z927,(R (R Z5064 u15 15) u79 79),(R Z7786 u64 64),Z927⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z6771 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3831,Z7364,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4216 u15 15) u79 79),(R (R Z7488 u64 64) u80 80),Z139⟩,⟨Z1195,(R (R Z5241 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2172,(R Z6248 u24 24),Z2172,Z2172⟩,⟨Z2997,Z6896,Z2997,Z2997⟩⟩,⟨⟨Z459,(R Z4529 u96 96),(R Z7579 u92 92),Z459⟩,⟨Z1419,Z5493,Z1419,Z1419⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7126 u92 92),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u44 Z584 44),Z4964,(R (R Z7697 u40 40) u92 92),(R u44 Z584 44)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5711 u96 96),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6586,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,Z7259,Z3637,Z3637⟩⟩,⟨⟨(R Z985 u84 84),Z5117,Z7844,(R Z985 u84 84)⟩,⟨(R Z1869 u108 108),Z6012,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2777,(R Z6794 u24 24),Z2777,Z2777⟩,⟨Z3875,(R Z7398 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4080 u96 96),(R (R (R Z7423 u24 24) u80 80) u92 92),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z5150,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R u39 Z2807 39),(R Z6820 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z244,Z4314,(R Z7512 u92 92),Z244⟩,⟨Z1311,(R (R Z5270 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2230,(R Z6313 u80 80),Z2230,Z2230⟩,⟨(R u124 Z3080 124),(R (R Z6971 u24 24) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z500,Z4604,Z7625,Z500⟩,⟨(R u93 Z1487 93),Z5592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R (R Z6464 u24 24) u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3417,(R Z7192 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z718 u80 80),(R Z5005 u96 96),(R Z7733 u40 40),(R Z718 u80 80)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨Z2574,Z6676,Z2574,Z2574⟩,⟨Z3710,(R Z7309 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4147 u96 96),(R (R Z7442 u80 80) u92 92),(R u65 Z63 65)⟩,⟨Z1133,Z5186,Z1133,Z1133⟩,⟨(R (R u39 Z2000 39) u40 40),Z6134,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u49 Z2902 49),Z6839,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4418,Z7536,(R Z295 u72 72)⟩,⟨(R Z1354 u92 92),(R (R Z5302 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2253 44),(R (R Z6347 u64 64) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3179 u64 64),(R Z7030 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z536,Z4732,(R Z7648 u24 24),Z536⟩,⟨(R u29 Z1503 29),Z5619,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2448 44),(R Z6510 u92 92),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3512,(R Z7215 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5042,Z7763,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),Z5856,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6749 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,(R Z7343 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4199 u15 15) u79 79),(R (R Z7464 u40 40) u80 80),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),(R (R Z5225 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,(R Z6204 u40 40),Z2133,Z2133⟩,⟨(R u124 Z2973 124),(R Z6858 u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u8 Z364 8),Z4496,(R Z7565 u64 64),(R u8 Z364 8)⟩,⟨Z1404,(R Z5458 u96 96),Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R (R Z7081 u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z565,(R (R Z4927 u15 15) u79 79),(R Z7673 u24 24),Z565⟩,⟨(R u29 Z1555 29),Z5666,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z7239 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5071 u15 15) u79 79),(R Z7793 u64 64),(R Z932 u84 84)⟩,⟨Z1847,(R Z5984 u24 24),Z1847,Z1847⟩,⟨(R u56 Z2737 56),(R Z6780 u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3848,(R Z7371 u40 40),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z4226 u15 15) u79 79),Z7492,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1199,(R (R (R Z5247 u15 15) u79 79) u96 96),Z1199,Z1199⟩,⟨(R Z2183 u108 108),Z6272,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3021 u60 60),(R (R Z6934 u24 24) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z475,(R Z4536 u96 96),(R Z7584 u92 92),Z475⟩,⟨(R u20 Z1427 20),Z5502,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2330 45),(R Z6420 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4973,(R Z7703 u92 92),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5719 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6608 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,Z7281,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z992 20),Z5122,(R Z7850 u64 64),(R u20 Z992 20)⟩,⟨(R u109 Z1906 109),Z6022,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R Z6798 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3879,(R Z7402 u80 80),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R (R Z7410 u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),Z5129,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1945 u40 40),Z6034,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2786 u120 120),(R Z6806 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4232 u15 15) u79 79),(R Z7500 u64 64),(R Z189 u72 72)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R Z5253 u15 15) u79 79),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R Z2188 u108 108),(R Z6296 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),(R Z6944 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z485,(R Z4552 u96 96),Z7591,Z485⟩,⟨(R u29 Z1471 29),(R Z5535 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z6434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,(R (R Z7151 u40 40) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4984,(R (R (R Z7711 u40 40) u64 64) u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5733 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6617 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3671,(R (R Z7295 u24 24) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4119,(R (R Z7429 u24 24) u80 80),(R u65 Z31 65)⟩,⟨Z1102,Z5158,Z1102,Z1102⟩,⟨Z1971,Z6094,Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6827 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4328 u96 96),(R Z7519 u92 92),(R u8 Z263 8)⟩,⟨Z1327,(R (R Z5278 u15 15) u79 79),Z1327,Z1327⟩,⟨(R Z2237 u108 108),(R Z6326 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6977 u24 24),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z505,Z4655,(R (R Z7634 u24 24) u92 92),Z505⟩,⟨(R u93 Z1492 93),(R Z5599 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z6478 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R (R Z7201 u64 64) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u8 Z788 8),Z5014,Z7739,(R u8 Z788 8)⟩,⟨Z1762,Z5788,Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3730,(R Z7319 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4164,(R Z7450 u80 80),(R u65 Z68 65)⟩,⟨Z1138,(R (R (R Z5211 u15 15) u79 79) u96 96),Z1138,Z1138⟩,⟨(R (R Z2078 u72 72) u103 103),Z6154,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z6845,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4434,(R Z7543 u40 40),Z300⟩,⟨(R Z1359 u92 92),Z5433,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2264 44),(R Z6356 u24 24),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3198,Z7044,Z3198,Z3198⟩⟩,⟨⟨Z546,(R Z4910 u96 96),(R Z7655 u24 24),Z546⟩,⟨(R u29 Z1508 29),Z5636,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6516 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3531,Z7223,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5056,(R Z7771 u40 40),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1820 44),Z5962,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u124 Z2662 124),Z6755,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3771,(R Z7350 u92 92),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4206 u15 15) u79 79),(R (R Z7478 u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1181,(R (R Z5233 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u44 Z2150 44),Z6220,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2984 124),Z6874,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4516 u96 96),(R Z7572 u24 24),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z5468,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2318 109),Z6396,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z7098,Z3260,Z3260⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4935 u15 15) u79 79),(R (R Z7684 u24 24) u64 64),(R u44 Z575 44)⟩,⟨(R u93 Z1592 93),Z5678,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z6567 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R Z7245 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z945 20),Z5095,(R Z7805 u40 40),(R u20 Z945 20)⟩,⟨Z1856,Z5994,Z1856,Z1856⟩,⟨(R u56 Z2749 56),(R (R Z6785 u40 40) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3856,Z7386,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R Z7414 u80 80),(R u65 Z19 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R Z5138 u96 96),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1949,(R Z6058 u92 92),Z1949,Z1949⟩,⟨(R u56 Z2792 56),(R Z6810 u40 40),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4236 u15 15) u79 79),(R (R Z7504 u24 24) u40 40),(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),(R (R Z6302 u24 24) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3032 124),Z6950,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z491,Z4587,Z7601,Z491⟩,⟨(R u29 Z1475 29),Z5544,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),(R (R Z6450 u24 24) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7170,Z3339,Z3339⟩⟩,⟨⟨Z682,Z4992,(R Z7725 u92 92),Z682⟩,⟨Z1735,(R Z5741 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3677,(R Z7301 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4124 u15 15) u79 79),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),Z5164,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1975,(R Z6110 u80 80),Z1975,Z1975⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z6831 u40 40) u92 92),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z282,Z4344,(R Z7523 u40 40),Z282⟩,⟨Z1341,(R (R Z5284 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2241,(R Z6334 u80 80),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6991 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z509,Z4676,(R (R Z7640 u24 24) u92 92),Z509⟩,⟨(R u93 Z1496 93),(R Z5606 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R Z6488 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3489,Z7205,Z3489,Z3489⟩⟩,⟨⟨(R u8 Z792 8),Z5020,(R Z7745 u40 40),(R u8 Z792 8)⟩,⟨(R u39 Z1784 39),Z5809,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3738,(R Z7324 u40 40),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,Z4182,(R Z7455 u80 80),Z88⟩,⟨Z1144,(R (R Z5216 u15 15) u79 79),Z1144,Z1144⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6176 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2953,Z6850,Z2953,Z2953⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4452,Z7554,(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨(R (R u44 Z2268 44) u60 60),Z6364,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3208,Z7066,Z3208,Z3208⟩⟩,⟨⟨Z558,Z4919,(R (R Z7659 u24 24) u64 64),Z558⟩,⟨(R u93 Z1532 93),Z5642,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),(R Z6528 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3540,(R Z7229 u24 24),Z3540,Z3540⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z5061 u15 15) u79 79),Z7782,(R u20 Z897 20)⟩,⟨Z1828,(R Z5970 u80 80),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6764 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3827,Z7360,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4211 u15 15) u79 79) u96 96),(R Z7484 u80 80),(R u65 Z128 65)⟩,⟨Z1192,(R (R Z5237 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2161,Z6240,Z2161,Z2161⟩,⟨(R u124 Z2988 124),Z6881,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4526 u96 96),(R Z7576 u24 24),(R u65 Z447 65)⟩,⟨(R u20 Z1415 20),Z5476,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2322 109),(R Z6406 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,(R (R Z7117 u24 24) u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u44 Z581 44),Z4956,(R Z7691 u92 92),(R u44 Z581 44)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5707,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6580,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R Z7249 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z981,Z5103,(R (R Z7811 u40 40) u64 64),Z981⟩,⟨(R Z1865 u108 108),Z6006,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2768,(R Z6791 u80 80),Z2768,Z2768⟩,⟨Z3868,Z7395,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R Z7420 u80 80),(R u65 Z23 65)⟩,⟨Z1065,(R Z5143 u96 96),Z1065,Z1065⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6817 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4250 u15 15) u79 79),(R Z7509 u24 24),(R u65 Z226 65)⟩,⟨Z1304,(R (R (R Z5266 u15 15) u79 79) u96 96),Z1304,Z1304⟩,⟨Z2209,(R Z6309 u80 80),Z2209,Z2209⟩,⟨Z3044,(R Z6958 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z497,Z4600,(R Z7606 u40 40),Z497⟩,⟨(R u93 Z1484 93),(R Z5587 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z6458 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,(R Z7189 u80 80),Z3395,Z3395⟩⟩,⟨⟨Z695,Z5001,(R (R Z7729 u64 64) u92 92),Z695⟩,⟨Z1750,Z5754,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,(R (R Z7306 u64 64) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R (R Z7438 u80 80) u92 92),(R u1 Z44 1)⟩,⟨Z1124,Z5177,Z1124,Z1124⟩,⟨(R u39 Z1993 39),(R Z6126 u92 92),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z6836 u92 92),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z292,Z4368,(R Z7531 u40 40),Z292⟩,⟨Z1351,(R (R Z5297 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u44 Z2247 44),(R Z6344 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7007,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z522,Z4704,(R (R Z7644 u24 24) u40 40),Z522⟩,⟨Z1500,Z5615,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6500 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3498,Z7210,Z3498,Z3498⟩⟩,⟨⟨Z796,Z5036,Z7757,Z796⟩,⟨Z1801,Z5842,Z1801,Z1801⟩,⟨(R u113 Z2613 113),Z6742,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3758,(R (R Z7335 u24 24) u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4194 u15 15) u79 79),(R (R Z7460 u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z5222 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z6186 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2969 u60 60),Z6854,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4470 u96 96),Z7561,(R u8 Z354 8)⟩,⟨Z1401,(R Z5454 u96 96),Z1401,Z1401⟩,⟨(R u45 Z2301 45),(R Z6372 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3233 u64 64),(R Z7077 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z562,(R (R Z4924 u15 15) u79 79),(R (R Z7664 u24 24) u40 40),Z562⟩,⟨(R u93 Z1536 93),(R Z5656 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2502 49),(R Z6540 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3575,(R Z7234 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z929,(R (R Z5066 u15 15) u79 79),Z7789,Z929⟩,⟨(R u44 Z1838 44),Z5978,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2731,Z6774,Z2731,Z2731⟩,⟨Z3832,Z7365,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4218 u15 15) u79 79),(R Z7489 u24 24),Z141⟩,⟨Z1196,(R (R Z5242 u15 15) u79 79),Z1196,Z1196⟩,⟨Z2179,(R Z6252 u92 92),Z2179,Z2179⟩,⟨Z2999,(R Z6920 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z465,(R Z4531 u96 96),(R (R Z7580 u40 40) u92 92),Z465⟩,⟨(R u20 Z1421 20),Z5494,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R (R Z7127 u64 64) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z585 44),Z4965,(R Z7699 u92 92),(R u44 Z585 44)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5715 u96 96),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6588,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,Z7260,Z3639,Z3639⟩⟩,⟨⟨(R Z986 u84 84),Z5118,(R Z7845 u64 64),(R Z986 u84 84)⟩,⟨(R Z1870 u108 108),Z6014,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,(R Z6795 u92 92),Z2778,Z2778⟩,⟨Z3876,(R (R Z7399 u24 24) u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R (R Z7424 u24 24) u80 80),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z5151,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z6080,Z1966,Z1966⟩,⟨Z2828,(R (R Z6821 u24 24) u40 40),Z2828,Z2828⟩⟩,⟨⟨Z247,Z4320,(R Z7513 u92 92),Z247⟩,⟨Z1315,(R (R Z5271 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2231,(R Z6314 u80 80),Z2231,Z2231⟩,⟨(R u124 Z3083 124),(R Z6972 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z501,Z4616,(R Z7626 u64 64),Z501⟩,⟨(R u93 Z1488 93),Z5593,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z6470 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3422,(R (R Z7194 u40 40) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z719 u80 80),(R Z5006 u96 96),Z7735,(R Z719 u80 80)⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨Z2575,Z6678,Z2575,Z2575⟩,⟨Z3719,Z7311,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4148 u96 96),(R (R (R Z7443 u64 64) u80 80) u92 92),(R u65 Z64 65)⟩,⟨Z1134,Z5192,Z1134,Z1134⟩,⟨(R (R u39 Z2001 39) u40 40),Z6136,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u49 Z2907 49),(R Z6840 u40 40),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4420,Z7537,(R Z296 u72 72)⟩,⟨(R Z1355 u92 92),(R (R Z5305 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2255 44),(R (R Z6348 u64 64) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3180 u64 64),(R Z7033 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4904 u15 15) u79 79),(R Z7650 u24 24),(R Z537 u15 15)⟩,⟨(R u29 Z1504 29),Z5620,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6512 u92 92),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3517,(R Z7216 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5045,Z7764,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1814 u103 103),Z5868,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6751,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,(R Z7344 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4202 u15 15) u79 79),(R (R Z7465 u40 40) u80 80),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R (R Z5226 u15 15) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R u124 Z2975 124),(R Z6861 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4506,(R (R Z7567 u24 24) u92 92),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1406,(R Z5459 u96 96),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3245,(R Z7083 u24 24),Z3245,Z3245⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4928 u15 15) u79 79),(R Z7679 u24 24),(R u44 Z569 44)⟩,⟨(R u29 Z1557 29),Z5667,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R (R Z7240 u40 40) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5072 u15 15) u79 79),Z7794,(R Z933 u84 84)⟩,⟨Z1848,(R Z5986 u92 92),Z1848,Z1848⟩,⟨(R u56 Z2745 56),(R (R Z6781 u24 24) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3849,(R Z7373 u40 40),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4227 u15 15) u79 79),(R Z7493 u40 40),(R u20 Z161 20)⟩,⟨Z1200,(R (R Z5248 u15 15) u79 79),Z1200,Z1200⟩,⟨(R Z2184 u108 108),Z6274,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3022 u60 60),(R (R Z6935 u80 80) u92 92),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z476,(R Z4546 u96 96),(R Z7585 u92 92),Z476⟩,⟨(R u20 Z1430 20),Z5508,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3324,(R Z7136 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4978,(R (R Z7704 u64 64) u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5720 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6609 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3647,Z7285,Z3647,Z3647⟩⟩,⟨⟨(R u20 Z993 20),Z5125,(R Z7851 u64 64),(R u20 Z993 20)⟩,⟨(R u109 Z1917 109),Z6024,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),Z6800,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3880,(R (R Z7403 u40 40) u80 80),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R (R Z7411 u24 24) u80 80),(R u1 Z9 1)⟩,⟨(R u20 Z1004 20),Z5131,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1946 u40 40),(R Z6042 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,(R Z6807 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4233 u15 15) u79 79),(R (R Z7501 u24 24) u92 92),(R (R Z190 u72 72) u84 84)⟩,⟨Z1254,(R (R Z5256 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2189,(R Z6298 u80 80),Z2189,Z2189⟩,⟨(R u124 Z3029 124),(R (R Z6945 u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z486,Z4556,Z7592,Z486⟩,⟨(R u29 Z1472 29),(R Z5536 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),Z6440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4989,(R Z7718 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5736 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6620 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R (R Z7296 u80 80) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4120,(R (R Z7430 u24 24) u80 80),(R u65 Z32 65)⟩,⟨Z1114,Z5159,Z1114,Z1114⟩,⟨Z1972,(R Z6100 u64 64),Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6828 u24 24) u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z267,Z4330,(R Z7520 u92 92),Z267⟩,⟨Z1328,(R (R Z5279 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2238 u108 108),(R Z6328 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6979 u24 24),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z506,Z4656,(R (R (R Z7635 u24 24) u40 40) u92 92),Z506⟩,⟨(R u93 Z1493 93),(R Z5601 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6480 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3455,Z7202,Z3455,Z3455⟩⟩,⟨⟨Z789,Z5015,(R Z7740 u64 64),Z789⟩,⟨Z1763,Z5797,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3732,(R Z7320 u24 24),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4168,(R Z7451 u80 80),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5212 u15 15) u79 79),Z1140,Z1140⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6156,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z6846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4436,(R Z7544 u40 40),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6358 u92 92),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3205,Z7051,Z3205,Z3205⟩⟩,⟨⟨Z547,Z4911,(R Z7656 u24 24),Z547⟩,⟨(R u29 Z1509 29),Z5637,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6518 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨Z883,(R (R Z5058 u15 15) u79 79),(R Z7772 u40 40),Z883⟩,⟨Z1821,Z5964,Z1821,Z1821⟩,⟨(R u124 Z2668 124),Z6758,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3813,(R Z7351 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4207 u15 15) u79 79),(R Z7481 u80 80),(R u65 Z125 65)⟩,⟨Z1182,(R (R Z5234 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u44 Z2151 44),Z6224,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2985 124),Z6876,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4518 u96 96),(R Z7573 u24 24),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),Z5471,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6400 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R Z7107 u24 24) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z577,(R (R Z4936 u15 15) u79 79),(R (R Z7686 u24 24) u64 64),Z577⟩,⟨(R u93 Z1594 93),Z5688,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),(R Z6568 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7246 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z962,Z5096,(R Z7808 u40 40),Z962⟩,⟨Z1857,Z5996,Z1857,Z1857⟩,⟨(R u56 Z2750 56),(R Z6787 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3857,(R Z7387 u64 64),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4054 u15 15) u79 79),(R (R Z7415 u40 40) u80 80),(R u65 Z20 65)⟩,⟨(R (R u20 Z1015 20) u24 24),(R Z5139 u96 96),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R Z1950 u40 40),(R Z6060 u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6812,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z194,(R (R Z4246 u15 15) u79 79),(R Z7506 u24 24),Z194⟩,⟨(R u93 Z1287 93),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),(R (R Z6304 u24 24) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3033 124),(R Z6951 u40 40),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z492,Z4588,Z7602,Z492⟩,⟨(R u29 Z1476 29),Z5545,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R (R Z6452 u24 24) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R Z7173 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z692,Z4995,(R (R Z7726 u64 64) u92 92),Z692⟩,⟨Z1736,(R Z5742 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3679,(R Z7302 u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R (R Z7434 u80 80) u92 92),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),Z5172,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6833 u92 92),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z283,Z4350,Z7525,Z283⟩,⟨Z1342,(R (R Z5292 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u44 Z2243 44),(R Z6336 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6992,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z510,Z4688,(R (R Z7641 u24 24) u92 92),Z510⟩,⟨(R u93 Z1497 93),(R Z5607 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6494 u92 92),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3493,Z7206,Z3493,Z3493⟩⟩,⟨⟨Z793,Z5023,(R Z7746 u40 40),Z793⟩,⟨Z1789,Z5810,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z6736 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3739,Z7326,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4184,(R Z7456 u80 80),(R u1 Z89 1)⟩,⟨Z1145,(R (R Z5217 u15 15) u79 79),Z1145,Z1145⟩,⟨(R u45 Z2084 45),Z6180,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,Z6851,Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4462,Z7555,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1380,(R Z5443 u96 96),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R (R Z7070 u24 24) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z559 u79 79),Z4920,(R (R Z7661 u24 24) u40 40),(R Z559 u79 79)⟩,⟨(R u93 Z1533 93),Z5652,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3543,(R (R Z7230 u24 24) u40 40),Z3543,Z3543⟩⟩,⟨⟨Z908,(R (R (R Z5062 u15 15) u79 79) u96 96),Z7784,Z908⟩,⟨(R u44 Z1832 44),(R Z5972 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R Z6767 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3829,(R Z7361 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4212 u15 15) u79 79) u96 96),(R (R Z7485 u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z5238 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2170,Z6244,Z2170,Z2170⟩,⟨Z2990,(R Z6882 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),(R Z4527 u96 96),(R (R Z7577 u24 24) u64 64),(R u65 Z452 65)⟩,⟨Z1416,Z5479,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R Z6408 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),(R Z7119 u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z582,Z4959,(R Z7694 u92 92),Z582⟩,⟨(R Z1629 u64 64),(R Z5708 u96 96),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2517 113),Z6582,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,Z7251,Z3633,Z3633⟩⟩,⟨⟨(R Z983 u84 84),Z5113,(R (R Z7816 u40 40) u64 64),(R Z983 u84 84)⟩,⟨(R Z1866 u108 108),Z6008,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,(R (R Z6792 u64 64) u80 80),Z2769,Z2769⟩,⟨Z3873,(R Z7396 u64 64),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4078 u96 96),(R Z7421 u80 80),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R Z5146 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1961,(R Z6071 u40 40),Z1961,Z1961⟩,⟨(R u39 Z2801 39),(R (R Z6818 u24 24) u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4251 u15 15) u79 79),(R Z7510 u24 24),(R u65 Z227 65)⟩,⟨Z1307,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1307,Z1307⟩,⟨Z2215,(R Z6310 u80 80),Z2215,Z2215⟩,⟨Z3051,(R Z6959 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z498,Z4602,Z7618,Z498⟩,⟨(R u93 Z1485 93),Z5588,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z6460 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3397,(R (R Z7190 u24 24) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z696,(R Z5002 u96 96),(R Z7730 u92 92),Z696⟩,⟨Z1751,Z5768,Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R Z6672 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3686,Z7307,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4144,(R (R Z7440 u80 80) u92 92),(R u1 Z45 1)⟩,⟨Z1127,Z5182,Z1127,Z1127⟩,⟨(R u39 Z1996 39),Z6130,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2893,(R Z6837 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z293,(R Z4378 u96 96),Z7533,Z293⟩,⟨Z1352,(R (R Z5298 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u44 Z2249 44),(R (R Z6345 u64 64) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7008 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z534 u15 15),Z4706,(R Z7646 u24 24),(R Z534 u15 15)⟩,⟨(R u29 Z1501 29),Z5616,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6502 u40 40) u92 92),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3503,Z7212,Z3503,Z3503⟩⟩,⟨⟨(R u8 Z797 8),Z5040,Z7761,(R u8 Z797 8)⟩,⟨Z1811,Z5846,Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6743,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3759,(R Z7341 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4195 u15 15) u79 79),(R (R Z7462 u40 40) u80 80),(R u1 Z101 1)⟩,⟨Z1167,(R (R Z5223 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z6188 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R Z6855 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u8 Z355 8),Z4488,(R Z7563 u64 64),(R u8 Z355 8)⟩,⟨Z1402,(R Z5455 u96 96),Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6378,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),(R Z7078 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4925 u15 15) u79 79),(R (R Z7665 u24 24) u40 40),(R Z563 u79 79)⟩,⟨Z1553,(R Z5658 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,(R Z7236 u24 24),Z3585,Z3585⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5067 u15 15) u79 79),(R Z7790 u64 64),(R Z930 u84 84)⟩,⟨(R Z1841 u40 40),Z5980,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2734,(R Z6778 u64 64),Z2734,Z2734⟩,⟨Z3843,Z7367,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z4219 u15 15) u79 79),(R Z7490 u92 92),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1197,(R (R Z5245 u15 15) u79 79),Z1197,Z1197⟩,⟨Z2180,(R Z6261 u40 40),Z2180,Z2180⟩,⟨Z3018,Z6923,Z3018,Z3018⟩⟩,⟨⟨Z471,(R Z4532 u96 96),(R Z7582 u92 92),Z471⟩,⟨(R u20 Z1424 20),Z5498,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2328 109),Z6416,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z7128,Z3319,Z3319⟩⟩,⟨⟨Z593,Z4969,(R Z7701 u92 92),Z593⟩,⟨Z1659,(R Z5716 u96 96),Z1659,Z1659⟩,⟨Z2522,Z6592,Z2522,Z2522⟩,⟨Z3641,Z7261,Z3641,Z3641⟩⟩,⟨⟨Z988,Z5120,(R Z7847 u64 64),Z988⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6016,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2779,Z6796,Z2779,Z2779⟩,⟨Z3877,(R (R Z7400 u80 80) u92 92),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R (R Z7425 u24 24) u80 80),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z5152,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨Z2831,(R Z6823 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z249 8),Z4322,(R (R Z7514 u40 40) u92 92),(R u8 Z249 8)⟩,⟨Z1321,(R (R Z5272 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2232,(R Z6316 u80 80),Z2232,Z2232⟩,⟨(R u124 Z3089 124),(R Z6973 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z502,Z4619,Z7630,Z502⟩,⟨(R u93 Z1489 93),Z5596,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z6472 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3427,(R Z7197 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z720 u80 80),(R Z5007 u96 96),Z7736,(R Z720 u80 80)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3725,(R Z7312 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R Z7444 u80 80),(R u65 Z65 65)⟩,⟨Z1135,(R (R Z5208 u15 15) u79 79),Z1135,Z1135⟩,⟨(R (R u39 Z2002 39) u40 40),Z6146,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4422,(R Z7538 u64 64),(R Z297 u72 72)⟩,⟨(R Z1356 u92 92),(R (R Z5306 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2257 44),Z6350,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3181 u64 64),Z7040,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z538 u15 15),Z4906,(R (R Z7651 u24 24) u64 64),(R Z538 u15 15)⟩,⟨(R u29 Z1505 29),Z5623,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R Z6513 u92 92),Z2469,Z2469⟩,⟨Z3527,Z7217,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5046,(R Z7765 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨Z2626,(R Z6752 u24 24),Z2626,Z2626⟩,⟨Z3764,(R (R Z7345 u40 40) u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4203 u15 15) u79 79),(R (R Z7466 u40 40) u80 80),(R u65 Z115 65)⟩,⟨Z1175,(R (R Z5228 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u44 Z2140 44),Z6214,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z2976 124),Z6869,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4508,(R Z7568 u24 24),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R Z1407 u92 92),(R Z5462 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,(R Z7087 u40 40),Z3246,Z3246⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4930 u15 15) u79 79),(R Z7680 u24 24),(R u44 Z572 44)⟩,⟨(R u29 Z1566 29),Z5670,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6554,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7242 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z934,Z5089,(R Z7795 u64 64),Z934⟩,⟨Z1850,(R Z5988 u92 92),Z1850,Z1850⟩,⟨(R u56 Z2746 56),(R (R Z6782 u80 80) u92 92),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3852,(R Z7374 u40 40),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4228 u15 15) u79 79),Z7495,Z176⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5249 u15 15) u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2185 u108 108),Z6276,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3023 u60 60),(R (R Z6938 u40 40) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z478,(R Z4548 u96 96),(R Z7586 u92 92),Z478⟩,⟨(R Z1436 u60 60),(R Z5521 u96 96),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,Z7139,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4980 u96 96),(R (R Z7706 u40 40) u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5723 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6610 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,(R Z7286 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z997 20),Z5126,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1920 u103 103),(R Z6026 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z6801,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3881,(R Z7405 u80 80),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R (R Z7412 u80 80) u92 92),(R u1 Z11 1)⟩,⟨(R u20 Z1005 20),Z5133,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1947 u40 40),Z6052,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2789 56),Z6808,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4234 u15 15) u79 79),(R Z7502 u24 24),(R Z191 u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z5257 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2191 44),(R Z6300 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3030 124),(R Z6947 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z488,Z4572,(R Z7596 u64 64),Z488⟩,⟨(R u29 Z1473 29),(R Z5537 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,(R Z7166 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4990,(R Z7720 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R Z5737 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6624 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3674,(R Z7298 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u15 15) u79 79),(R (R Z7431 u24 24) u80 80),(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),Z5160,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6829 u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z272,Z4334,(R (R Z7521 u64 64) u92 92),Z272⟩,⟨Z1329,(R (R Z5280 u15 15) u79 79),Z1329,Z1329⟩,⟨(R Z2239 u108 108),(R Z6330 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6983 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z507,Z4668,(R (R Z7637 u24 24) u92 92),Z507⟩,⟨(R u93 Z1494 93),(R Z5602 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6482 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,(R Z7203 u24 24),Z3456,Z3456⟩⟩,⟨⟨Z790,Z5016,(R Z7742 u40 40),Z790⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,(R Z7321 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4170,(R (R Z7452 u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z1142,(R (R Z5213 u15 15) u79 79),Z1142,Z1142⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6162,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2942,(R Z6847 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4444,(R (R Z7545 u40 40) u64 64),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6360 u92 92),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3206,Z7059,Z3206,Z3206⟩⟩,⟨⟨Z548,Z4912,(R Z7657 u24 24),Z548⟩,⟨(R u29 Z1510 29),Z5638,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6520 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3536,Z7225,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5059 u15 15) u79 79),(R Z7773 u40 40),(R u20 Z894 20)⟩,⟨(R u44 Z1826 44),Z5966,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6761,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3823,(R (R Z7352 u64 64) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4208 u15 15) u79 79),(R (R Z7482 u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1183,(R (R Z5235 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u44 Z2152 44),(R Z6232 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2986 124),Z6879,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4519 u96 96),(R Z7574 u24 24),(R u65 Z441 65)⟩,⟨Z1412,Z5472,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z6402 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R Z7108 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R u44 Z578 44),Z4953,(R Z7688 u92 92),(R u44 Z578 44)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5697,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2514 113),(R Z6572 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R (R Z7247 u64 64) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z979,Z5097,(R Z7809 u40 40),Z979⟩,⟨Z1860,(R Z5998 u40 40),Z1860,Z1860⟩,⟨Z2754,(R Z6788 u80 80),Z2754,Z2754⟩,⟨Z3861,Z7390,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4055 u15 15) u79 79),(R Z7417 u80 80),(R u65 Z21 65)⟩,⟨Z1042,(R Z5141 u96 96),Z1042,Z1042⟩,⟨Z1951,Z6062,Z1951,Z1951⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6813,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4247 u15 15) u79 79),(R Z7507 u24 24),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),(R (R Z6306 u80 80) u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3034 124),Z6953,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z495,Z4595,Z7603,Z495⟩,⟨(R u29 Z1477 29),Z5566,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6454 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3376,(R Z7177 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z693,Z4996,(R Z7727 u92 92),Z693⟩,⟨Z1737,(R Z5745 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3680,(R Z7303 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R (R Z7435 u80 80) u92 92),(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),Z5173,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1989 39),(R Z6122 u24 24),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6834 u92 92),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z290,Z4352,Z7526,Z290⟩,⟨Z1343,(R (R Z5293 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u44 Z2244 44),(R Z6340 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6995,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z511,Z4691,(R (R (R Z7642 u24 24) u64 64) u92 92),Z511⟩,⟨(R u93 Z1498 93),Z5608,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z6496 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7207 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u8 Z794 8),Z5024,(R (R Z7747 u40 40) u64 64),(R u8 Z794 8)⟩,⟨Z1799,Z5816,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6738,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3741,(R (R Z7332 u24 24) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4186,(R Z7457 u80 80),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z5220 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u109 Z2110 109),Z6184,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6852,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4464,Z7559,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,(R (R Z7071 u80 80) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4922 u15 15) u79 79),(R (R Z7662 u24 24) u40 40),(R Z560 u79 79)⟩,⟨(R u93 Z1534 93),(R Z5653 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6534,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R Z7232 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z926,(R (R Z5063 u15 15) u79 79),Z7785,Z926⟩,⟨(R u44 Z1833 44),Z5974,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),(R Z6768 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3830,(R Z7362 u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4215 u15 15) u79 79),(R Z7486 u80 80),(R u65 Z130 65)⟩,⟨Z1194,(R (R Z5240 u15 15) u79 79),Z1194,Z1194⟩,⟨Z2171,(R Z6246 u24 24),Z2171,Z2171⟩,⟨Z2991,(R Z6886 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z455,(R Z4528 u96 96),(R Z7578 u92 92),Z455⟩,⟨(R u20 Z1418 20),Z5489,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3302 124),(R Z7125 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u44 Z583 44),Z4961,(R (R Z7696 u64 64) u92 92),(R u44 Z583 44)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5710 u96 96),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,Z7255,Z3635,Z3635⟩⟩,⟨⟨(R Z984 u84 84),(R Z5116 u96 96),Z7835,(R Z984 u84 84)⟩,⟨(R Z1868 u108 108),Z6010,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2770,Z6793,Z2770,Z2770⟩,⟨Z3874,(R Z7397 u64 64),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4079 u96 96),(R (R Z7422 u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z5147 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z6072 u40 40),Z1962,Z1962⟩,⟨(R u39 Z2804 39),(R Z6819 u24 24),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4252 u15 15) u79 79),(R (R Z7511 u24 24) u64 64),(R u65 Z233 65)⟩,⟨Z1309,(R (R Z5268 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2229,(R Z6312 u80 80),Z2229,Z2229⟩,⟨(R u124 Z3079 124),Z6962,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z499,Z4603,Z7620,Z499⟩,⟨(R u93 Z1486 93),Z5591,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R (R Z6462 u24 24) u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3413,(R (R Z7191 u80 80) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z714,(R Z5003 u96 96),(R (R Z7731 u64 64) u92 92),Z714⟩,⟨Z1752,Z5769,Z1752,Z1752⟩,⟨(R u113 Z2558 113),Z6674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3688,(R Z7308 u24 24),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u96 96),(R (R Z7441 u80 80) u92 92),(R u65 Z62 65)⟩,⟨Z1132,Z5185,Z1132,Z1132⟩,⟨(R (R u39 Z1998 39) u40 40),Z6132,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u49 Z2895 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4396,Z7535,(R Z294 u72 72)⟩,⟨Z1353,(R (R Z5301 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u44 Z2251 44),(R (R Z6346 u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3158,Z7029,Z3158,Z3158⟩⟩,⟨⟨(R Z535 u15 15),Z4730,(R Z7647 u24 24),(R Z535 u15 15)⟩,⟨(R u29 Z1502 29),Z5618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6504 u40 40) u92 92),Z2435,Z2435⟩,⟨Z3506,Z7213,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5041,(R Z7762 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),Z5852,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),Z6748,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3761,(R (R Z7342 u24 24) u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4198 u15 15) u79 79),(R (R Z7463 u40 40) u80 80),(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),(R (R (R Z5224 u15 15) u79 79) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6192 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2972 u60 60),(R Z6857 u40 40),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u8 Z358 8),Z4492,Z7564,(R u8 Z358 8)⟩,⟨Z1403,(R Z5457 u96 96),Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z6380,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R Z7080 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4926 u15 15) u79 79) u96 96),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z564 u79 79)⟩,⟨(R u29 Z1554 29),(R Z5661 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z7238 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5068 u15 15) u79 79),Z7792,(R Z931 u84 84)⟩,⟨Z1845,(R Z5982 u24 24),Z1845,Z1845⟩,⟨(R u56 Z2736 56),(R Z6779 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3847,(R Z7369 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4220 u15 15) u79 79),Z7491,(R u8 Z159 8)⟩,⟨Z1198,(R (R Z5246 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2182,(R Z6264 u40 40),Z2182,Z2182⟩,⟨(R Z3020 u60 60),Z6930,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z472,(R Z4534 u96 96),(R Z7583 u92 92),Z472⟩,⟨Z1425,Z5501,Z1425,Z1425⟩,⟨Z2329,(R Z6418 u40 40),Z2329,Z2329⟩,⟨Z3320,(R Z7129 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4972,(R Z7702 u92 92),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5718 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6599 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R Z7267 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z991 20),Z5121,Z7849,(R u20 Z991 20)⟩,⟨(R u109 Z1905 109),Z6020,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6797,Z2780,Z2780⟩,⟨Z3878,(R Z7401 u80 80),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4104,(R (R (R Z7426 u24 24) u40 40) u80 80),(R u65 Z29 65)⟩,⟨Z1095,Z5155,Z1095,Z1095⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6824 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4326 u96 96),(R Z7516 u92 92),(R u8 Z261 8)⟩,⟨Z1322,(R (R Z5275 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2235,(R (R Z6318 u40 40) u80 80),Z2235,Z2235⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6974 u24 24) u40 40),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z503,Z4620,(R Z7631 u64 64),Z503⟩,⟨(R u93 Z1490 93),Z5597,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z6474 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3430,(R Z7199 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z721 u80 80),(R Z5010 u96 96),Z7737,(R Z721 u80 80)⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨(R u49 Z2586 49),Z6682,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3726,Z7314,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R (R Z7445 u40 40) u80 80),(R u65 Z66 65)⟩,⟨Z1136,(R (R Z5209 u15 15) u79 79),Z1136,Z1136⟩,⟨Z2067,Z6148,Z2067,Z2067⟩,⟨(R u113 Z2927 113),Z6843,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z298,(R Z4426 u96 96),(R Z7540 u40 40),Z298⟩,⟨(R Z1357 u92 92),(R (R Z5312 u15 15) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2260 44),Z6352,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3182 u64 64),(R Z7041 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z541,Z4908,(R (R Z7652 u24 24) u40 40),Z541⟩,⟨(R u29 Z1506 29),Z5624,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R Z6514 u92 92),Z2475,Z2475⟩,⟨Z3528,Z7218,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5049,(R Z7767 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z5956,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6753 u92 92),Z2628,Z2628⟩,⟨Z3765,(R Z7347 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4204 u15 15) u79 79),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1179,(R (R Z5229 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2145,Z6216,Z2145,Z2145⟩,⟨Z2979,Z6870,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4510,(R Z7569 u24 24),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R Z1408 u92 92),(R Z5463 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z6388,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R Z7094 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z573,(R (R Z4931 u15 15) u79 79),(R (R Z7681 u24 24) u64 64),Z573⟩,⟨(R u29 Z1568 29),Z5671,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R Z7243 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z936,Z5092,(R Z7796 u64 64),Z936⟩,⟨Z1851,Z5990,Z1851,Z1851⟩,⟨(R u56 Z2747 56),(R Z6783 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3854,(R Z7375 u40 40),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4230 u15 15) u79 79),Z7496,Z182⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5251 u15 15) u79 79),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R Z2186 u108 108),Z6280,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3024 u60 60),(R Z6941 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z482,(R Z4550 u96 96),(R (R Z7587 u64 64) u92 92),Z482⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z6430,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3327,Z7141,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4981,(R (R Z7708 u40 40) u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5724 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6612 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,Z7288,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z998 20),(R Z5127 u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1924,(R Z6028 u64 64),Z1924,Z1924⟩,⟨(R Z2784 u120 120),Z6803,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3882,(R Z7407 u80 80),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35216 ok35216)
