import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211559) (lf 9002893894868871446548) (lf 90117)) (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 7527091332868290822190) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 138001863278660) (lf 1843423) (lf 1843423))) (node (node (lf 1140924423) (lf 3490133) (lf 828752496758816804) (lf 1140924423)) (node (lf 15906218149) (lf 8265006115321614434320) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852041) (lf 9371954895824997842998) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1108016360619688046) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 9003056034351061729318) (lf 11745222791)) (node (lf 134702591025317) (lf 7527172385566955733016) (lf 134702591025317) (lf 134702591025317)) (node (lf 130856783495310) (lf 1062934733338279944) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792662171752) (lf 1153030365385375752) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13745439023113) (lf 94568939651116) (lf 9076861041537218084932) (lf 13745439023113)) (node (lf 106115288719513) (lf 109956800512028) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401685) (lf 1044920335768289302) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 9003056020057410568204) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3359031) (lf 6789140491931134230550) (lf 1597579)) (node (lf 6912598055) (lf 783705503086903312) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 918829989012013102) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1130522267014070342) (lf 843877) (lf 843877))) (node (node (lf 900803498022609030) (lf 3473761) (lf 7969885242734605287460) (lf 900803498022609030)) (node (lf 11745452175) (lf 1143993478645710864) (lf 11745452175) (lf 11745452175)) (node (lf 972888033719779464) (lf 1008911877164236864) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108541542600) (lf 666607517010395144) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731940489) (lf 878296495538143256) (lf 8707755016679445807160) (lf 9731940489)) (node (lf 65424633258023) (lf 9371954879332323426328) (lf 65424633258023) (lf 65424633258023)) (node (lf 101553901350691461164236816) (lf 1130511268005314572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852564565) (lf 9003074032256896827400) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094462613) (lf 900825489529700416) (lf 9076861042636729712710) (lf 101715094462613)) (node (lf 1548459) (lf 1144031961552699420) (lf 1548459) (lf 1548459)) (node (lf 119311441666201) (lf 972867689868099620) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304291655872) (lf 9002749776382260445198) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 882787995705966614) (lf 11074084997)) (node (lf 7046750217) (lf 774698306382430224) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 135250333057104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3309943) (lf 8781623046772594769956) (lf 24740957921293)) (node (lf 12886327468) (lf 1008889885857382424) (lf 12886327468) (lf 12886327468)) (node (lf 42336231399437) (lf 1008918473160163404) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 7969732104954111623176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980732527781374738436) (lf 95668450738204) (lf 9076843020541638803512) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 900815587817930780) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 747682759824424974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323415) (lf 6125057699778824273932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1946329101) (lf 918844286085726280) (lf 8707908156658962727000) (lf 1946329101)) (node (lf 4362575917) (lf 810742498443296812) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 972868789379727398) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 1044913185855504398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 9003056025554968707094) (lf 4764852231)) (node (lf 15772016811) (lf 810727103401459728) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 1008905280094470196) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3359103) (lf 8560118003799113007142) (lf 112711552835717)) (node (lf 31339638464533) (lf 7895990173451506008088) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1130481580922486792) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7969822176946659196936) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 117653515821084) (lf 972885277557784644) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 864791188308672540) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 828747553519894548) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 8781478918390379118604) (lf 7852597305) (lf 7852597305))) (node (node (lf 532497) (lf 117653516222499) (lf 1153056760107286632) (lf 532497)) (node (lf 532543) (lf 9371864818334892130348) (lf 532543) (lf 532543)) (node (lf 6510321693) (lf 101165472284728) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 7231862348601457147924) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 9002902902068126203924) (lf 77978150488493595035746308)) (node (lf 3020201989) (lf 6346364587667236257808) (lf 3020201989) (lf 3020201989)) (node (lf 12953559225) (lf 9371765740242601426990) (lf 12953559225) (lf 12953559225)) (node (lf 2089183) (lf 1130531062973005892) (lf 2089183) (lf 2089183))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 9002839860469435924516) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 7896107262643771342864) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527523827993837576) (lf 8265042170506912530496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 8707493781512778776584) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973581) (lf 963877532305375248) (lf 1153052357631524902) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 9371846792941266337816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 1130537656016338952) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 1071931485487497224) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 1008901980485607470) (lf 1044943972181082182) (lf 31337759301641)) (node (lf 101717040857240) (lf 1144024264971190300) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973401625) (lf 1107970730551590934) (lf 5973401625) (lf 5973401625)) (node (lf 141304358953199) (lf 1153051256375050252) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 872488965) (lf 3506487) (lf 7969732112650693017622) (lf 872488965)) (node (lf 100617059360903) (lf 900799095143366672) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 1144009971320127534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3195235) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 16040452263) (lf 1008885488885170192) (lf 16040452263) (lf 16040452263)) (node (lf 1044953874296242312) (lf 918844282663174216) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638249672) (lf 9002677715489687502856) (lf 15638249672) (lf 15638249672))) (node (node (lf 3422740499) (lf 918841536568459288) (lf 1044936275599687736) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 819749693805658140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 972862741059141644) (lf 14430134419) (lf 14430134419)) (node (lf 16443654324) (lf 6051171644292049518604) (lf 16443654324) (lf 16443654324))) (node (node (lf 119309428007063) (lf 918839882200670272) (lf 1098997064119550032) (lf 119309428007063)) (node (lf 1564843) (lf 7379481350381815316524) (lf 1564843) (lf 1564843)) (node (lf 119311374549144) (lf 1130533259848810532) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162371) (lf 1153012773601722382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 1153029266813255702) (lf 13221601413)) (node (lf 7046897673) (lf 9371720687753653223440) (lf 7046897673) (lf 7046897673)) (node (lf 98531217821732469624815622) (lf 864790092018352180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1044953871208480856) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3449251) (lf 8781695104366632828964) (lf 42334217805837)) (node (lf 12886311056) (lf 7084324427007554584600) (lf 12886311056) (lf 12886311056)) (node (lf 44535388872717) (lf 963882477960216652) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 9002749773083725561864) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 105564055535644) (lf 9076861034940148318264) (lf 99516071190675)) (node (lf 105015642742935) (lf 1008901980485435420) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 137998239399950) (lf 52232775721031) (lf 52232775721031)) (node (lf 1144050111280365782) (lf 738667310071709708) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 516119) (lf 1008916278633300040) (lf 9003074076237361938520) (lf 516119)) (node (lf 4094074909) (lf 7527136367765052981292) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 1062940781927301158) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 9003056021156922195982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 6789149506826970382372) (lf 9597689991)) (node (lf 24741897609229) (lf 9371756716550672252944) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 7527136373262611120182) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401546) (lf 3473791) (lf 1153022670817132582) (lf 918828891648401546)) (node (lf 93091568025198314593337380) (lf 7084360455804573614104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062970472097464460) (lf 747682759421771784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291503) (lf 7305793433487435923464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879239) (lf 123151745310748) (lf 1107993268392165444) (lf 118207768879239)) (node (lf 3825655833) (lf 963870381587218460) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1130522263658627092) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 8560172032700990390284) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 4362313753) (lf 123158389325908) (lf 1153055660864077932) (lf 4362313753)) (node (lf 8523341879) (lf 8265105209906579554348) (lf 8523341879) (lf 8523341879)) (node (lf 761933) (lf 1044936279022436408) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 8560027921910960783380) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 9002983966861419020308) (lf 1335429)) (node (lf 125906229502117) (lf 7379382255796850196496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 1098986071620747332) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 84122371432581) (lf 3359067) (lf 882795692287361060) (lf 84122371432581)) (node (lf 25841409253391) (lf 918813494458548240) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906183) (lf 7896125303430559924288) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 8559928836122088685576) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957263) (lf 89619862257680) (lf 882806687403638840) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 918817894384107544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192777) (lf 140754333794312) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972893717) (lf 963869282075697204) (lf 140750776565830) (lf 5972893717)) (node (lf 499763) (lf 112157702848540) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 1130494776941264932) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099734106334) (lf 6789140487533087719438) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 9002749780780306956310) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1008885487810871312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 1008901981559586862) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 140754334302278) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3309933) (lf 1044925280483409956) (lf 13624254603)) (node (lf 96218744414351) (lf 783709901133414424) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 109958679658568) (lf 1679563) (lf 1679563)) (node (lf 13355938164705535279146) (lf 675614716265152520) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14161207443) (lf 1008895936929988632) (lf 1107986671322398776) (lf 14161207443)) (node (lf 101717107957927) (lf 94563637493788) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 1130533258238197772) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896983) (lf 6051198665889813790732) (lf 7986896983) (lf 7986896983))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 1099005860212703312) (lf 119309428007049)) (node (lf 1466523) (lf 8264925065921484406828) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 140754334023716) (lf 761939) (lf 761939)) (node (lf 3252619) (lf 7305793436785970806798) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 1044917583902015510) (lf 7231862348606289805445)) (node (lf 1333122668064702472) (lf 7895990169053459496976) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 13490512007) (lf 9371846808334429126708) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1071975468972752984) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 8781713118765142343716) (lf 81000834017453136398098442)) (node (lf 3691405331) (lf 7895981166252251250712) (lf 3691405331) (lf 3691405331)) (node (lf 100344827885064449117683724) (lf 123152819290196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 7969741112153366380552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966248267922) (lf 109955995164700) (lf 1153055657374416952) (lf 98966248267922)) (node (lf 9076653869361651925158) (lf 864790088797028380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1062934733740933134) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 8781388846397831544844) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1288081174635397134) (lf 1144024264971190339) (lf 1153055659521900632) (lf 1288081174635397134)) (node (lf 499741) (lf 900814489111822380) (lf 499741) (lf 499741)) (node (lf 1728667) (lf 1098969578946330662) (lf 1728667) (lf 1728667)) (node (lf 3260685) (lf 6051207677487115059220) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 7969741127546529169444) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 7896026197850478526480) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 140754334580840) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154255887) (lf 89619861569552) (lf 7969885243834116915238) (lf 3154255887)) (node (lf 101716973740197) (lf 819738702581776408) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681615) (lf 882790748243132424) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023))) (node (node (lf 819738705199775878) (lf 13087146012) (lf 9002983993249698086980) (lf 819738705199775878)) (node (lf 466997) (lf 900825483422728220) (lf 466997) (lf 466997)) (node (lf 8191327264458147414166) (lf 1130537656821645332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 8560181039900245147660) (lf 2089211) (lf 2089211))) (node (node (lf 6510092313) (lf 1008923977362178134) (lf 6510092313) (lf 6510092313)) (node (lf 12953575607) (lf 9371954890327439704108) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1071957876786708536) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 7969822183543728963604) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 9076861015148939018260) (lf 1335431)) (node (lf 1026919682161262724) (lf 8264825971336519286800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 140754334285892) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 684626317392527492) (lf 3490139) (lf 8781532974780047196196) (lf 684626317392527492)) (node (lf 11142328842320922066958) (lf 9371864802941729341456) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502109321) (lf 1008911876090396736) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161865) (lf 6124985639985762959368) (lf 7584161865) (lf 7584161865))) (node (node (lf 5435957257) (lf 1143993478645571600) (lf 1153029269094957112) (lf 5435957257)) (node (lf 31339772698647) (lf 1143997876692221976) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632368042000) (lf 738675560435449868) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958579) (lf 8781695088973470040072) (lf 958579) (lf 958579))) (node (node (lf 5972893705) (lf 1008906378532118582) (lf 1153040265150922822) (lf 5972893705)) (node (lf 417835) (lf 7516880924) (lf 417835) (lf 417835)) (node (lf 5973286937) (lf 891802896575283236) (lf 5973286937) (lf 5973286937)) (node (lf 9408965512754617893054) (lf 7969732108252646506510) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8560117995003019984918) (lf 4630683653)) (node (lf 2617548809) (lf 6715389541134645952528) (lf 2617548809) (lf 2617548809)) (node (lf 918844288368394372) (lf 8264961099116549947444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 129752774836304) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 1107975676206120996) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 900803493189877784) (lf 12953444525) (lf 12953444525)) (node (lf 15772246155) (lf 9371909869724328706120) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1153003977105915912) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 1144003925751349272) (lf 9002983986652628320312) (lf 46731190542357)) (node (lf 105015777091735) (lf 1144008871808172060) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 140754333827084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975031351) (lf 6051207673089068548108) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878684850667656) (lf 105560633008192) (lf 1108015258624950352) (lf 972878684850667656)) (node (lf 2056347) (lf 7379508371979579588652) (lf 2056347) (lf 2056347)) (node (lf 1558297154291384394) (lf 1130511269750145062) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3350935) (lf 8707745986390446866446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 8560262110191096102934) (lf 2617319431)) (node (lf 11745468587) (lf 6715425569931664982032) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 9371864822732938641460) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 1108004265991782488) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3441021) (lf 1153056755543883812) (lf 112711552835723)) (node (lf 16308936883) (lf 7084333434206809341976) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 1144037459111051360) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1153012773199069192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 112163272884252) (lf 8560181070686570725444) (lf 1237015)) (node (lf 9076653868811560468630) (lf 963869282075574300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 140747891392526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815065) (lf 8707610877302113878028) (lf 7986815065) (lf 7986815065))) (node (node (lf 794653) (lf 112161125695564) (lf 9076870068527682142312) (lf 794653)) (node (lf 105565801316524) (lf 918828887621337132) (lf 105565801316524) (lf 105565801316524)) (node (lf 1810525) (lf 882806692436803640) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 9002686729286012026900) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 9076545771971115532324) (lf 13355901063)) (node (lf 11611234445) (lf 7379562399781945344016) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745221) (lf 9371864823832450269238) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 1108015261108060268) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956875) (lf 783715955024183312) (lf 1071947978161913894) (lf 9731956875)) (node (lf 103916265447589) (lf 7896071238244798824472) (lf 103916265447589) (lf 103916265447589)) (node (lf 130856783528134) (lf 972862740790706184) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946257) (lf 7969885227341442498568) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386017198214) (lf 918841537910636588) (lf 8781695121958818873412) (lf 963870386017198214)) (node (lf 4362543129) (lf 1008911876090232860) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 747682760361295894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790460) (lf 140746884251660) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 352291) (lf 123156241973344) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 7896017207143898185774) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 140754334187576) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 1153029266679037972) (lf 155653)) (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 7896026214343152943150) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 972885282054144068) (lf 17114603743) (lf 17114603743))) (node (node (lf 1140924421) (lf 3539285) (lf 7969822192339821985828) (lf 1140924421)) (node (lf 12684992653) (lf 864770300809052176) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874249) (lf 7527172407557188288576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 140754334695542) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 900827137522073616) (lf 1153049059096592422) (lf 783705509597364358)) (node (lf 134702591025301) (lf 7896107267041817853976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978770662473870) (lf 1130533257969762312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662171728) (lf 972852292208951304) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 48929945346069) (lf 107213927350316) (lf 1153051260133146692) (lf 48929945346069)) (node (lf 106115288703129) (lf 963880277192015900) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 1130531059885998102) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563640382) (lf 1153049057351761932) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335443) (lf 3408183) (lf 7231862349700968775702) (lf 1335443)) (node (lf 30239724199943) (lf 810727101253779472) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 9371864819434403758126) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609028) (lf 3490145) (lf 8560181053094384680996) (lf 900803498022609028)) (node (lf 16040452267) (lf 8265105194513416765456) (lf 16040452267) (lf 16040452267)) (node (lf 1044945627757707400) (lf 9371954901322555981888) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638249700) (lf 7969660047360073564168) (lf 15638249700) (lf 15638249700))) (node (node (lf 79724123619464) (lf 864780748853870616) (lf 9002902921859335503928) (lf 79724123619464)) (node (lf 34638307581975) (lf 1143997876692451352) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 9076861008551869251592) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307280507029) (lf 900825483422752832) (lf 1153051260267364422) (lf 119307280507029)) (node (lf 1548443) (lf 123152819290140) (lf 1548443) (lf 1548443)) (node (lf 123709622395033) (lf 1044925283906158628) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304291655872) (lf 9076536752677232869390) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 7969876227838769135638) (lf 13221568645)) (node (lf 3825508361) (lf 7895981161854204739600) (lf 3825508361) (lf 3825508361)) (node (lf 12027736550504451858498) (lf 864790090139303988) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 138005219033168) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3375481) (lf 9002983975657512042532) (lf 42333143965709)) (node (lf 11678351504) (lf 83570400133144) (lf 11678351504) (lf 11678351504)) (node (lf 59928551710733) (lf 112157702914124) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 8560027915313891016712) (lf 7315742765) (lf 7315742765))) (node (node (lf 83418980840616371656237074) (lf 95662008287260) (lf 1153049060304551992) (lf 83418980840616371656237074)) (node (lf 100617327796375) (lf 918829986595848220) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 828747553117241358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323383) (lf 6789140486433576091660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 4093878285) (lf 109956800512067) (lf 9003056061838852423768) (lf 4093878285)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1130522264866586662) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 1062927584633421838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3162443) (lf 1153049058022850582) (lf 2617434119)) (node (lf 15771984011) (lf 7896017190651223769104) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 9371954894725486215220) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1071984265065775208) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3383707) (lf 8707691956389057855526) (lf 774698310208405636)) (node (lf 64325255864357) (lf 8264925054926368129048) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097464516) (lf 698139315229851656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856929839) (lf 8560117987306438590472) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615582834835) (lf 117658683621404) (lf 1044942872669454404) (lf 100615582834835)) (node (lf 4362543159) (lf 900819985864507420) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 85222083919892) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 1153022669072302092) (lf 7852466233) (lf 7852466233))) (node (node (lf 794641) (lf 117653516222531) (lf 9076870070726705397868) (lf 794641)) (node (lf 8523358271) (lf 1008900880974118956) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 138001057972280) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1044916484390387732) (lf 1106053)) (node (lf 6778363941) (lf 6420151563962208682000) (lf 6778363941) (lf 6778363941)) (node (lf 141300197728441) (lf 7379562416274619760686) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843297) (lf 1062957274601717828) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3490135) (lf 9076626836764408348708) (lf 84122371432583)) (node (lf 130303739076749) (lf 8265042144118633463824) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 900825486107148352) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 1152998479547695112) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 1008895936393117712) (lf 1153055656166457382) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 918817892505059352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 1107970729612066824) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913395) (lf 1098953083654373384) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945346057) (lf 1008913530592428078) (lf 1062958370958999622) (lf 48929945346057)) (node (lf 105565532897432) (lf 112155823800348) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332425) (lf 140747891458070) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953183) (lf 6051198666989325418510) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 8560027923010472411158) (lf 1409359877)) (node (lf 127005875364007) (lf 918813493921284112) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8265105211006091182126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3309923) (lf 9076689887159191650340) (lf 2885804043)) (node (lf 12819226767) (lf 9371954874934276915216) (lf 12819226767) (lf 12819226767)) (node (lf 1663051) (lf 9371864833728054919240) (lf 1663051) (lf 1663051)) (node (lf 15638233288) (lf 1153002877594271752) (lf 15638233288) (lf 15638233288))) (node (node (lf 10134659219) (lf 83568521404440) (lf 1062950674377605176) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 864785690750451740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 1044920335097200652) (lf 16309182611) (lf 16309182611)) (node (lf 134706416615604) (lf 7231763265011608305676) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 1108004263508508752) (lf 101715094446217)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 1071946881670430756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3187075) (lf 8560117990604973473806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 891795194960723990) (lf 11074183301)) (node (lf 1333122668064718884) (lf 7084333429808762830864) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 12027736550504384708614) (lf 900818887158333492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 9003056033251550101540) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 7379472332187444281368) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 1008918474234003532) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 1153011673687425032) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516071190661) (lf 105557613084700) (lf 1153051259327840312) (lf 99516071190661)) (node (lf 135802505322663) (lf 95665028186140) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 972862741193359374) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365750) (lf 7969732107153134878732) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 778263) (lf 1008916274136809539) (lf 9076861052532334362712) (lf 778263)) (node (lf 499765) (lf 8265006130714777223212) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 1130533259983028262) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 1153049057485979662) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 7231871364596804927524) (lf 10134560903)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 864791189650931766) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1108013062084804712) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3506559) (lf 7305793449980110340134) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 7896017195049270280216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062970472097415308) (lf 1130494775062216712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718443) (lf 882780299124572168) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782161559) (lf 123158389325852) (lf 140750642348100) (lf 118209782161559)) (node (lf 4362543157) (lf 1008906378532012060) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 1044920335634071572) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 8707745985290935238668) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 4362313745) (lf 7516880963) (lf 4362313745) (lf 4362313745)) (node (lf 516143) (lf 963864885774172204) (lf 516143) (lf 516143)) (node (lf 6241755165) (lf 1130531062167699512) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 8707908119275567382548) (lf 1597573)) (node (lf 810742502000967812) (lf 7526956208386795044880) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 864786793483468846) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 1130537660042870852) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110510650499205) (lf 3391835) (lf 7969876235535350530084) (lf 110510650499205)) (node (lf 61026049777679) (lf 7896125277042280857616) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 8265060184905422045248) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 8707502788712033533960) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 79172353941520) (lf 7969876246530466807864) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 9371864807339775852568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843385361) (lf 698139315498287116) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 8707836055084459556872) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 1008905279020490804) (lf 8560262136579375169606) (lf 31337759285257)) (node (lf 499755) (lf 1144026463994478620) (lf 499755) (lf 499755)) (node (lf 5973385241) (lf 828752501791981604) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099734106302) (lf 7231862345302922264590) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 9076536757075279380502) (lf 2483134469)) (node (lf 1035927981061849222) (lf 79172353622032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 9371954891426951331886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 138003205521488) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3285391) (lf 1062939679261327396) (lf 11476787339)) (node (lf 131403384971431) (lf 810731499300290584) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 1144024264971288648) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 7969669054559328321544) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 1008889885857701912) (lf 140749837041720) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 963864884028997660) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 6789068428839538032652) (lf 8523800663) (lf 8523800663))) (node (node (lf 828746454143238280) (lf 1008911876090257472) (lf 1108013059601662032) (lf 828746454143238280)) (node (lf 2056371) (lf 783720900679024684) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 828753601303609382) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 882783597659455502) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1062931982679932950) (lf 1105927)) (node (lf 1400875) (lf 8264925050528321617936) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 918833285667848244) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1130534362850115672) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 9003074047650059616292) (lf 81000834017453136398098436)) (node (lf 7717969971) (lf 8264916047727113371672) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939107644646129676) (lf 1144037459110920276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810731505810817156) (lf 109964249595932) (lf 1153056756886061112) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 900818886352863260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 1071941932995690510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 9076536751577721241612) (lf 7986913385) (lf 7986913385))) (node (node (lf 237593) (lf 112155823800355) (lf 9003074085033454960744) (lf 237593)) (node (lf 12953559221) (lf 8265042159511796252716) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (node (lf 3326221) (lf 6789077440436839301140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 8264961079325340647440) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 900819988549009462) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 1071986464089030764) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154239499) (lf 79169333723152) (lf 8560181054193896308774) (lf 3154239499)) (node (lf 101716973740181) (lf 7379562404179991855128) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966907023) (lf 1130511267736879112) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 9076680864566774104072) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 139648916504604) (lf 9076770969544670511172) (lf 963853893275631750)) (node (lf 3825639449) (lf 918839882200645660) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 1107970730417373204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 972854491232206860) (lf 2056435) (lf 2056435))) (node (node (lf 10625756967207180632080) (lf 117655261069379) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 12953575599) (lf 1144008871808729132) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 3211553) (lf 8707691946493453205524) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1153051256911921172) (lf 1597575)) (node (lf 8412526040113556504708) (lf 684626315713904656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 900815590502498350) (lf 1614019) (lf 1614019)) (node (lf 140752589668572) (lf 108862053679174) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 9002893903664964468772) (lf 7379382255801213173892)) (node (lf 11142328850567594852366) (lf 963849490866536464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 105560633147456) (lf 128106595131529) (lf 128106595131529)) (node (lf 925801) (lf 6789068426640514777096) (lf 925801) (lf 925801))) (node (node (lf 79724190736521) (lf 1144021517400522768) (lf 891813886658396216) (lf 79724190736521)) (node (lf 65424767508519) (lf 8265105198911463276568) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716465226405969936) (lf 747682759690207244) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958549) (lf 9003056017858387312648) (lf 958549) (lf 958549))) (node (node (lf 5973155865) (lf 1008913531129298998) (lf 8707908146763358076998) (lf 5973155865)) (node (lf 1414164371881738282) (lf 139646433132572) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 103971162662587912732344344) (lf 1130512369127571492) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358772929) (lf 8560027918612425900046) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 8707691947592964833302) (lf 4630814725)) (node (lf 7046750245) (lf 7084324422609508073488) (lf 7046750245) (lf 7046750245)) (node (lf 8412634141899923931268) (lf 819754095744565300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 138004547862608) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3457393) (lf 140748494864420) (lf 1155085)) (node (lf 11745468561) (lf 918817891967795224) (lf 11745468561) (lf 11745468561)) (node (lf 1679437) (lf 1008916275210747976) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 1143997876692082712) (lf 9076770962947600744504) (lf 46732801155093)) (node (lf 135802505339063) (lf 810743593928343580) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 698139315632504846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113039213249465437307715638) (lf 7231799293808627335180) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 972878684850651272) (lf 107215269527616) (lf 140753326932048) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 7527082324569524437036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 891790796914212878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 9002983967960930648086) (lf 4764803079)) (node (lf 11611234443) (lf 7084360451406527102992) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1008905279020630068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1130538760896692312) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3473789) (lf 7231952430489609371686) (lf 95117487743109)) (node (lf 12282388627) (lf 7379481339386699038744) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 698134917183275016) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833036972) (lf 7231952413996934955016) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3691192343) (lf 10939432988) (lf 8707755023276515573828) (lf 3691192343)) (node (lf 1515577) (lf 1008905279020367900) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 698140415546802196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815033) (lf 1153012773467504652) (lf 7986815033) (lf 7986815033))) (node (node (lf 204817) (lf 112163273179212) (lf 1153052362060709992) (lf 204817)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130511270958104632) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 1153003977911222292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1153012775078117412) (lf 13356032135)) (node (lf 15906218155) (lf 7527136352371890192400) (lf 15906218155) (lf 15906218155)) (node (lf 48933166948361) (lf 1008906378532257846) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1130538762238869612) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 810737552788455440) (lf 140748629082150) (lf 9731956871)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 122059348295822) (lf 1130522262853320712) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913489) (lf 8560181037701221892104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 963864884028997667) (lf 9003056050843736145988) (lf 963870385950048390)) (node (lf 466969) (lf 105560632983580) (lf 466969) (lf 466969)) (node (lf 1777753) (lf 882790749182656534) (lf 1777753) (lf 1777753)) (node (lf 208914994659388) (lf 8707836057283482812428) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 417827) (lf 123152819290179) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 778327) (lf 891820488761327684) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 882786896194338836) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 891794095449096212) (lf 90119)) (node (lf 1351717) (lf 139646433361987) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 8264961095818015064110) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827031) (lf 1130522266879852612) (lf 1827031) (lf 1827031))) (node (node (lf 4899086345) (lf 3359063) (lf 8560118002699601379364) (lf 4899086345)) (node (lf 15906349229) (lf 9371810759746200797200) (lf 15906349229) (lf 15906349229)) (node (lf 57730333745161) (lf 900825484228100160) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 918841536031588368) (lf 9076861025044543668262) (lf 1187857)) (node (lf 134702859460757) (lf 8265042148516679974936) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 1044909887320621064) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1677910025) (lf 819750800632234030) (lf 1153055658179723332) (lf 1677910025)) (node (lf 864792845495992472) (lf 1008916274136809500) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 1062934734277804054) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884563509310) (lf 9003074034455920082956) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7305649325995941199894) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 819734300642738192) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 1008901980485746734) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3514795) (lf 8707755005684329529380) (lf 1138699)) (node (lf 12819226791) (lf 963849492611383312) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 918844280784126024) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 8559955857719852957704) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 864774695835664408) (lf 1153030368606601272) (lf 1204243)) (node (lf 65424633159703) (lf 783720896249823260) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 85221547048972) (lf 5839167571) (lf 5839167571)) (node (lf 16443654372) (lf 1153051256106614792) (lf 16443654372) (lf 16443654372))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 1044953867785797712) (lf 101715094462601)) (node (lf 2056381) (lf 1144037459110920220) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 1130531060825522212) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304291655872) (lf 1153011674090078222) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 8560172038198548529174) (lf 10000375941)) (node (lf 7046897701) (lf 8264916043329066860560) (lf 7046897701) (lf 7046897701)) (node (lf 12027664485213765386246) (lf 7896071253637961613364) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 17181139024) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 3408249) (lf 9076770951952484466724) (lf 42334217707533)) (node (lf 105564794618000) (lf 1143997876691763224) (lf 105564794618000) (lf 105564794618000)) (node (lf 51132727140421) (lf 1144026463994544204) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 8707601867903835865096) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840614172431630340) (lf 98966985670684) (lf 8781713129760258621496) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 95663149137948) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 882790748645785614) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 7231862344203410636812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038557708) (lf 963880282359513160) (lf 9076843038133824847960) (lf 10478164998020038557708)) (node (lf 532541) (lf 819749697698054188) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 8560262105793049591822) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 9076861016248450646038) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 8264952072126085890064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1144013269855240244) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130534363923857512) (lf 15906676901) (lf 15906676901))) (node (node (lf 918813498284261508) (lf 3408255) (lf 9002839861568947552294) (lf 918813498284261508)) (node (lf 64325255864341) (lf 783709905562746904) (lf 64325255864341) (lf 64325255864341)) (node (lf 990904631520952460) (lf 698140414741495816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856897071) (lf 8707691939896383438856) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118207768879251) (lf 117653516083228) (lf 1062957271447371844) (lf 118207768879251)) (node (lf 3825655833) (lf 918834384642424860) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 137998642053140) (lf 122610110881943) (lf 122610110881943)) (node (lf 7047159865) (lf 882782498147827724) (lf 7047159865) (lf 7047159865))) (node (node (lf 794689) (lf 123156241842260) (lf 1153052362329145452) (lf 794689)) (node (lf 4228309039) (lf 94565516869676) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 972878684984377400) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 738671708118220820) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1062930883168305172) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 6641512492847125954576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 7527136368864564609070) (lf 17248559293) (lf 17248559293)) (node (lf 6510288977) (lf 1130533261996294212) (lf 6510288977) (lf 6510288977))) (node (node (lf 110510650499207) (lf 3178841) (lf 1153022670682914852) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 900799097828081680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 9371846814931498893376) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 6051171642093026263048) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973577) (lf 1008885487811190800) (lf 1153056755678101542) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 7896125281440327368728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395921) (lf 1130538755527983112) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 1107960283043332104) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893641) (lf 1144009973803499566) (lf 1098987168514834502) (lf 1677893641)) (node (lf 105565532881048) (lf 963882476215304220) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 140754333909014) (lf 6510288981) (lf 6510288981)) (node (lf 141304358887647) (lf 6051207674188580175886) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 8707601875600417259542) (lf 2483101701)) (node (lf 819750800901554310) (lf 79170474573840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 963865985285799982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130537660177088582) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3359083) (lf 1153030367264423972) (lf 9597722763)) (node (lf 16040583343) (lf 1143993478645940240) (lf 16040583343) (lf 16040583343)) (node (lf 7181279307) (lf 963880277192114248) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 6789077433839769534472) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 107212584943640) (lf 1071957873766563896) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 900814488306286620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1089988771729391762) (lf 1130531059214909452) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443539636) (lf 8559928838321111941132) (lf 16443539636) (lf 16443539636))) (node (node (lf 119307280490633) (lf 105558753960000) (lf 140751984590928) (lf 119307280490633)) (node (lf 2056383) (lf 783720898799976492) (lf 2056383) (lf 2056383)) (node (lf 123159866572952) (lf 1130534359360454692) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195139) (lf 8781478919489890746382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 8560181045397803286550) (lf 13221666949)) (node (lf 10920940896786177097736) (lf 7379481334988652527632) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14430052551) (lf 8265042163909842763828) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1062968269717995608) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 9076843009546522525732) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 7527046284777389129752) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 9371954907919625748556) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 6789149491433807593480) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 107215269134364) (lf 1153052358839484472) (lf 810731505810817156)) (node (lf 135801968320663) (lf 1144009971319816220) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 1044920335231418382) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280234678) (lf 8560027917512914272268) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 778255) (lf 1008916280780783688) (lf 1153051261475323992) (lf 778255)) (node (lf 4094009373) (lf 864785693971841068) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 1071947981182058534) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 9076861011850404134926) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 7305658340891777351716) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 7379517363785671557136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 1130538761970434152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401540) (lf 3539327) (lf 8560172046994641551398) (lf 918828891648401540)) (node (lf 93091568007182266614972436) (lf 8264952076524132401176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040681671) (lf 828747552714588168) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 7969876220142187741192) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145171) (lf 10939662364) (lf 8560262135479863541828) (lf 118209782145171)) (node (lf 4362543157) (lf 100063074762780) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1130531059751780372) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 9002893890470824935436) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 6509797393) (lf 139646433132611) (lf 6509797393) (lf 6509797393)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 761885) (lf 1062950677531951160) (lf 761885) (lf 761885)) (node (lf 3408159) (lf 8560036929110215540756) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 9003056024455457079316) (lf 1138823)) (node (lf 1026919682631049378) (lf 684626313834856464) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 900815588623450158) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 1107993270875504708) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370117) (lf 3440987) (lf 8560172045895129923620) (lf 110511187370117)) (node (lf 11142112669538808283150) (lf 8265060158517142978576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 918839884616663104) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 5534689829625983565832) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 107212048302096) (lf 8560172056890246201400) (lf 44531361882121)) (node (lf 1499191) (lf 1008889885857841176) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 1130484879725854732) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1153040260990173192) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 1008913530995081268) (lf 8707836089169320017990) (lf 48929945329673)) (node (lf 516147) (lf 117653516222492) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 1130504672546062372) (lf 6510288969) (lf 6510288969)) (node (lf 9445881521099733975230) (lf 7305649321597894688782) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 1153011674626949142) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1143993478645252112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 1144009971320356910) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 127553751547984) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3375473) (lf 1071946878650286116) (lf 13624270987)) (node (lf 131403384938639) (lf 819738698689249304) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 8265105225299742343240) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 8559964864919107715080) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 8560262128882793775160) (lf 1220629)) (node (lf 135802102669491) (lf 1008900880973791260) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 1107970729880502284) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800631) (lf 8559955859918876213260) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 1008913531800387648) (lf 140753058463824) (lf 972861642219094152)) (node (lf 1400987) (lf 9371729710346070769708) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 1130504672680280102) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 7969876223440722624526) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1107967979624726550) (lf 1006706695)) (node (lf 3154485291) (lf 783705507516235792) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 8265060178308352278580) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 1098997066737025112) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3391869) (lf 9076861023945032040484) (lf 95117487743115)) (node (lf 12282405043) (lf 774702706307989528) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 1008923971792142422) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233612) (lf 8707610875103090622472) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 98966046916740) (lf 112161125400604) (lf 891820483728162884) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 918833285130780700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1130534357884059662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 1153011673955860492) (lf 7986913369) (lf 7986913369))) (node (node (lf 237585) (lf 112155823800387) (lf 9076861061328427384936) (lf 237585)) (node (lf 12953559213) (lf 900814490990870572) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 7969669061156398088212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3260753) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 819734304535265296) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1099008061853302892) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239495) (lf 107212047613968) (lf 1044926379995037734) (lf 3154239495)) (node (lf 134702591025331) (lf 7527136356769936703512) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040648847) (lf 1130512367248523272) (lf 16040648847) (lf 16040648847)) (node (lf 1144045712696983726) (lf 1153029265873731592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386017198226) (lf 139646432993308) (lf 1153040265016705092) (lf 963870386017198226)) (node (lf 4362543129) (lf 105558753935388) (lf 4362543129) (lf 4362543129)) (node (lf 9076770979996205891734) (lf 140754333892628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 1044912086343876620) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 1144031961552699459) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 7379508373079091216430) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1098979474550980664) (lf 8523620447) (lf 8523620447)) (node (lf 3244321) (lf 9002839851673342902292) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204363) (lf 3473717) (lf 1153055654958497812) (lf 1204363)) (node (lf 1368103) (lf 9371630615761105649680) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 140752589668568) (lf 138001997496390) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 900799099506311300) (lf 3375457) (lf 9076680879959936892964) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 1008885487811330064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906121) (lf 8265105220901695832128) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161865) (lf 7231790284410349322248) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956877) (lf 89620398440472) (lf 7969885253729721565240) (lf 9731956877)) (node (lf 65424767508503) (lf 963853890657894424) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078755344) (lf 828747552983023628) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 958517) (lf 9076842994153359736840) (lf 958517) (lf 958517))) (node (node (lf 48932092846089) (lf 1144014371850010678) (lf 9003056051943247773766) (lf 48932092846089)) (node (lf 1564861) (lf 1008923970718318620) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 90170356006948) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249059040) (lf 8707601871202370748430) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 1153022669743390742) (lf 9463472261)) (node (lf 3825524745) (lf 7379472327789397770256) (lf 3825524745) (lf 3825524745)) (node (lf 1026930679425286276) (lf 9371765743541136310324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 138004682096720) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 3482023) (lf 8560262117887677497380) (lf 24740957888523)) (node (lf 12953444497) (lf 83568521084952) (lf 12953444497) (lf 12953444497)) (node (lf 44535388921925) (lf 9371954905720602493000) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 6789140484234552836104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 94568939094044) (lf 8707908139066776682552) (lf 46732801187861)) (node (lf 101717107859607) (lf 819750793317302300) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 698140415144149006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 675616915288408076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 1144019869408149568) (lf 140753863868496) (lf 1269907)) (node (lf 1548349) (lf 810742496564248620) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 91269867634726) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 7969885230639977381902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3375433) (lf 9076770944255903072278) (lf 1543626759)) (node (lf 15772000427) (lf 7379508356586416799760) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 98963563380788) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 140754334449752) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3506557) (lf 828753596270444582) (lf 112709673787525)) (node (lf 16308953267) (lf 7527055291976643887128) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 1130480481410842632) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 7305739390291907379208) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838675991) (lf 5637693468) (lf 9002902928456405270596) (lf 5838675991)) (node (lf 3825655861) (lf 98963563118620) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 738675560972320788) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 8560117989505461846028) (lf 7986683961) (lf 7986683961))) (node (node (lf 532505) (lf 1144026463994478627) (lf 9076897090125446414440) (lf 532505)) (node (lf 4362592311) (lf 8265060173910305767468) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 891813891691561016) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 6125057704176870785044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7231952429390097743908) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 864770298930003984) (lf 12684992677) (lf 12684992677)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 8560262118987189125158) (lf 11745239183)) (node (lf 134702859493557) (lf 864774698855563288) (lf 134702859493557) (lf 134702859493557)) (node (lf 130855441318030) (lf 1044920334828765192) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695761) (lf 8707754990291166740488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 1008900880973979692) (lf 9076843027138708570180) (lf 1253401)) (node (lf 106115288719541) (lf 1144019866924613660) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 891797948437413910) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914457788476) (lf 8707908114877520871436) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1351843) (lf 123158389456992) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656622) (lf 9371756733043346669614) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1040479) (lf 1130512371275055172) (lf 1040479) (lf 1040479)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 8560181044298291658772) (lf 155659)) (node (lf 3557138469) (lf 684626310076760080) (lf 3557138469) (lf 3557138469)) (node (lf 17248559295) (lf 819750797209681966) (lf 17248559295) (lf 17248559295)) (node (lf 17114587351) (lf 1044942876092203076) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899151881) (lf 3408215) (lf 8707691955289546227748) (lf 4899151881)) (node (lf 15906218125) (lf 900799095949033488) (lf 15906218125) (lf 15906218125)) (node (lf 99135754527527676485877828) (lf 7896107289032050409536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 8559919828922833928200) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 107212048072720) (lf 1153051258119880742) (lf 9346855575561)) (node (lf 134702322458773) (lf 900803495874592792) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 1098963530357309448) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527921232) (lf 1062924286098538504) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5972893719) (lf 864786796906020910) (lf 972886377069412422) (lf 5972893719)) (node (lf 105565532897460) (lf 109958679560220) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 1071941933532561430) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884026638398) (lf 9076861010750892507148) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1089541) (lf 3473719) (lf 738672807629848598) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 864770297587531792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 95665028497454) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1062958374113345606) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3162467) (lf 8781541981979301953572) (lf 1006739467)) (node (lf 11745419407) (lf 9371909838938003128336) (lf 11745419407) (lf 11745419407)) (node (lf 1044953874296258696) (lf 8265060189303468556360) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108541542600) (lf 8707529810309797806088) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 878307490654584856) (lf 972878680488017976) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 810742494416699420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 137998105182220) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 1153056753664835592) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507017) (lf 918839888039215168) (lf 1062968266563715152) (lf 119307280507017)) (node (lf 1564851) (lf 139646433361948) (lf 1564851) (lf 1564851)) (node (lf 123159866687640) (lf 1062939682415673380) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248813248) (lf 6789149494732342476814) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 8707745990788493377558) (lf 11074117765)) (node (lf 7046733833) (lf 774698308261478416) (lf 7046733833) (lf 7046733833)) (node (lf 12027736542807803314182) (lf 8265006135112823734324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 17181925456) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888517) (lf 3424633) (lf 8707908128071660404772) (lf 24740957888517)) (node (lf 12886327440) (lf 6420241640352802766872) (lf 12886327440) (lf 12886327440)) (node (lf 59928820162629) (lf 8265105227498765598796) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 8781388844198808289288) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840616371656237060) (lf 100066497314844) (lf 9003074058645175894072) (lf 83418980840616371656237060)) (node (lf 135801968418967) (lf 963865983540641820) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587207) (lf 1130511268139532302) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 7305649320498383061004) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 188431) (lf 963880277192015939) (lf 1153049062452035672) (lf 188431)) (node (lf 4094074925) (lf 7379562415175108132908) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 8707908115977032499214) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 1153051257046138902) (lf 4765048839)) (node (lf 1417261) (lf 810727105280507920) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 7379562420672666271798) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1099005862830047336) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 9076626837863919976486) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 9371729699350954491928) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062962225558880396) (lf 738675560167014408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574767) (lf 1153022668803866632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615582834823) (lf 123156241842204) (lf 1098986069003206724) (lf 100615582834823)) (node (lf 466999) (lf 100061195714588) (lf 466999) (lf 466999)) (node (lf 135804250415303) (lf 972862741596012564) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 7969876222341210996748) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1946361873) (lf 123151745450051) (lf 9076897092324469669996) (lf 1946361873)) (node (lf 516151) (lf 1144008871808499756) (lf 516151) (lf 516151)) (node (lf 6241820701) (lf 1130522266074546232) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 7969732111551181389844) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 140747421122580) (lf 1204357)) (node (lf 99517413499013) (lf 7084234350616960499728) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 864786791604420654) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 1130534361507938372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3277145) (lf 7305793448880598712356) (lf 110511187370119)) (node (lf 1433647) (lf 9371846788543219826704) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 918839882737614912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 6789041405042750504968) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 1008913528579162128) (lf 7305793459875714990136) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 8265060162915189489688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418129) (lf 140747891343368) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662547) (lf 140746615816200) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410069) (lf 864790095440904244) (lf 1107994367903793222) (lf 3825410069)) (node (lf 516157) (lf 1008918473160097820) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 747687708499165220) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 6125057700878335901710) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 8781388851895389683734) (lf 4630585349)) (node (lf 1035927981531652258) (lf 963849490866077712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 9371909855430677545006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1130538759688732742) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3244397) (lf 972867685371740196) (lf 11476770955)) (node (lf 16040452239) (lf 774702701744455704) (lf 16040452239) (lf 16040452239)) (node (lf 12175328511995280900106) (lf 1008916274136907848) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 7231799291609604079624) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 963853888912908312) (lf 1098979471933440056) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 918828887084204060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 1062934733606715404) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 8707502790911056789516) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 963875879145463872) (lf 1062977062656868432) (lf 119309428007061)) (node (lf 1466539) (lf 7895990184446622285868) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1107975678689460260) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 9002839848374808018958) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 972859988790345750) (lf 13221798021)) (node (lf 1333122668064718856) (lf 7527055287578597376016) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 15503794375) (lf 900818889037381684) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1130533263338471512) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 1153049058962374692) (lf 81000834017446539126980612)) (node (lf 7717953587) (lf 774702704428941336) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 1144026463994773580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 747672310303211528) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83572884127876) (lf 109962102112284) (lf 9076897063737167347768) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 819754091852234780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 1130531059349127182) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 8707601870102859120652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4228046863) (lf 109958679560259) (lf 9076897081329353392216) (lf 4228046863)) (node (lf 499757) (lf 7527172396562072010796) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 1153051256509267982) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 747687703466000420) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 7527091316375616405520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 864791191529979958) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 140753058881640) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 878285499884830736) (lf 8707745999584586399782) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 810731503327019032) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13624729743) (lf 1130504670667014152) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 8560172030501967134728) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145159) (lf 7516741660) (lf 8707836088069808390212) (lf 118209782145159)) (node (lf 3825639449) (lf 1144014369366392860) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1062934734143586324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 1153029266142167052) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 4362280977) (lf 1008923970718318659) (lf 4362280977) (lf 4362280977)) (node (lf 1040447) (lf 1008900882047959084) (lf 1040447) (lf 1040447)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 828743700665794580) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1153049057888632852) (lf 1204359)) (node (lf 1026915284114751620) (lf 7895891089861657165840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 7896107279136445759534) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 1130538759554515012) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110511187435657) (lf 3473755) (lf 8707745998485074772004) (lf 110511187435657)) (node (lf 11142328850567594852390) (lf 918813496337596432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906181) (lf 963875879145603136) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 6051198663690790535176) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 1144003925214478352) (lf 8707746009480191049784) (lf 5435957261)) (node (lf 31339772796967) (lf 83570400591896) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396716473473078755400) (lf 698140415009931276) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 864791194952532022) (lf 9002983994349209714758) (lf 3825410057)) (node (lf 516139) (lf 123151745450012) (lf 516139) (lf 516139)) (node (lf 6510288921) (lf 882795697320525860) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099197104318) (lf 738668409583337486) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 6789149499130388987926) (lf 2483200005)) (node (lf 3825524773) (lf 6641602564839673528336) (lf 3825524773) (lf 3825524773)) (node (lf 1026932878649893058) (lf 7527091336166825705524) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 138004279394384) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3408241) (lf 1098968476817162276) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 864774695634042904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 963880278936961096) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 8707538817509052563464) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004497941) (lf 107212585173016) (lf 8707836081472738623544) (lf 29139004497941)) (node (lf 105015777091751) (lf 94565516541980) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667668) (lf 105564055928896) (lf 1099008059235991632) (lf 972878684850667668)) (node (lf 2056363) (lf 7084360466799689891884) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 882796796832153638) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 8560172033800502018062) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 140747555340310) (lf 1543577607)) (node (lf 7181033515) (lf 9371729694952907980816) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 918833287546896436) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 1130537661385048152) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3416479) (lf 1153051257985663012) (lf 112709673787531)) (node (lf 12148170899) (lf 9371720692151699734552) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 9371954913417183887446) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233580) (lf 9002758780282980319240) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 98966248267908) (lf 112155286855708) (lf 7969885260326791331908) (lf 98966248267908)) (node (lf 9076653869361651826838) (lf 98961684070428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1098963530759962638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 7231871351402665394188) (lf 7986913337) (lf 7986913337))) (node (node (lf 532509) (lf 963882476215304259) (lf 1153051262549065832) (lf 532509)) (node (lf 12685058221) (lf 9371846803936382615596) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 140754334040102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 8707538824106122330132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 9002758795676143108132) (lf 11208417415)) (node (lf 11611234469) (lf 9371765723749927010320) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 918834387058524214) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448974183116652550) (lf 774708755769425936) (lf 1062940778772955174) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 864774696976515096) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040845455) (lf 137997836746760) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 891787498379329544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026202252887867526) (lf 918828892922937388) (lf 8707908145663846449220) (lf 7896026202252887867526)) (node (lf 532537) (lf 963875879145439260) (lf 532537) (lf 532537)) (node (lf 9076798002144061472918) (lf 738675561106538518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994790492) (lf 1062926485121794060) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 319523) (lf 123152819290147) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7527082325669036064814) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 1130537659237564472) (lf 794719) (lf 794719)) (node (lf 3277089) (lf 1153022669609173012) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 6125057705276382412822) (lf 1335435)) (node (lf 3691372583) (lf 774698303697944592) (lf 3691372583) (lf 3691372583)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 140752589652184) (lf 972886381565771846) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 900803497552822404) (lf 3408225) (lf 891802891542118436) (lf 900803497552822404)) (node (lf 11745452199) (lf 79172354080784) (lf 11745452199) (lf 11745452199)) (node (lf 1044953874296258756) (lf 963875880890449984) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 860233) (lf 7305577260705321746440) (lf 860233) (lf 860233))) (node (node (lf 9731956873) (lf 107212584484888) (lf 8560181064089500958776) (lf 9731956873)) (node (lf 30239992635415) (lf 1008889886931681304) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078722576) (lf 882790748511567884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7852433461) (lf 1153049057083326472) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 1144014369366499382) (lf 1153049061244076102) (lf 84122774184073)) (node (lf 1548467) (lf 117655261069340) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 137999715794980) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249059008) (lf 8781388847497343172622) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 7305793441184017317910) (lf 10000343173)) (node (lf 7046897703) (lf 7527046280379342618640) (lf 7046897703) (lf 7046897703)) (node (lf 1026932878448541828) (lf 7379562419573154644020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 138005084799056) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 3252619) (lf 8707836070477622345764) (lf 42333143932939)) (node (lf 12953428113) (lf 963853888912588824) (lf 12953428113) (lf 12953428113)) (node (lf 59928551710789) (lf 1144024264971518024) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 738665111048454152) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 107213926793244) (lf 9003056044246666379320) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 864786790262095900) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 738675560569667598) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310421687) (lf 7969669056758351577100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 918844280247222307) (lf 140753998102608) (lf 1269899)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 137999850012710) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8560181040999756775438) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3408201) (lf 8707908120375079010326) (lf 2617368583)) (node (lf 11745452171) (lf 7527082309176361648144) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 963869283820683316) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3539325) (lf 7969822193439333613606) (lf 112711552868493)) (node (lf 1482805) (lf 783709903683698712) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 698136016694919176) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 828737103596027912) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5838921751) (lf 13086916636) (lf 1153030369411907652) (lf 5838921751)) (node (lf 3825655861) (lf 1144013269854748700) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 747682760227078164) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852597337) (lf 8707691942095406694412) (lf 7852597337) (lf 7852597337))) (node (node (lf 794649) (lf 1144026463994478659) (lf 1153055660595642472) (lf 794649)) (node (lf 4362592303) (lf 918828889500385324) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 1130512370469748792) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 6789140490831622602772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3473749) (lf 7305739405685070168100) (lf 1122313)) (node (lf 11611185293) (lf 7896071233846752313360) (lf 11611185293) (lf 11611185293)) (node (lf 57730333810761) (lf 1008906379606097974) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 1099009161364930670) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 8707908129171172032550) (lf 11745222795)) (node (lf 101716973625493) (lf 9371810764144247308312) (lf 101716973625493) (lf 101716973625493)) (node (lf 130856783528078) (lf 1130531058946473992) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488510992464) (lf 9002902895471056437256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 1008913530458210348) (lf 1153049061109858372) (lf 1677910037)) (node (lf 101717107974297) (lf 918844280247222300) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 972862741730230294) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711431637323710524) (lf 8781695091172493295628) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1368227) (lf 1144037459110920227) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 107762542051396) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 8560172037099036901396) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p36208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fa970c1db03aa2b0296fc3f30de94b760f081db03aa2ada96dc1bf01c94b66100825b00494b5e50381d914314b56683875519f11eae3d58851229d4b4e00c8640a39f1a048a7c415088d10de20d8436855b0ab43c786f4a277453c3b0875f2275453e8a78765239d4b4620a806708914b3e20d8043087d4b3616a83baa5970c441c652c98232044c7ba52c7834e4a32962c7570eaa44d2961c04d029d4b0609885610a594afe30084faa5331a3c03682309cb31c7438d8a608ff71fec720c8d10f8d358e956886e9a27214446787c491c323844718878918f14e443ec8d90ffb232443e47cf9732075454f47bd8de6040c27d47b1883612643d7c0430879192e54184db83ae28ca0f6c6410ee61c4c2eb40378cc21b5436b84db006e07b43b8878d0f124a6434d84dd0cc21cb433086bf0c96198414092a91b45192e1eb83b1037a106c37082050e0222e43de88c70c961e9c2078309255201347358de9087a1d747248499048633f2325c41b0e2e185c2bd876f06b60c24026843d0b46053a0f6c79f1cb21e7201bc6610daa136c26e84e108361b5c13384bb03da182c72c879f0ee21e343c492990c2e06f40df872d0e4a18c431f82810de64af41638105006e34ac6d18e350066147443887af0f9a034c06781c1014e35ac6a6804d01f6009201bc2df006e1ebc438851d1a4a39046ce875b00664afc6f087fd06061ec46b187cf0382034a01bc2df0ff64b0469a8d190eb607d43258d1d041a0c0c01b8d12a5831fec3e682df257e36bc3ad8d93060635740e0803101a54afe0fa80330c96083295ec4970d4139663cd87250c620ae437a41ed8cc21e9c3ce87710f124a640f6840f057e4aa489892bb0c1a39646f2875b1c914aee5d181d515514aa634186a283db0ec40de87a707aa1e741fa86610e5a1c94318840f05020afc18486a3009a053c0d681a306a64aa41b38c7f16da07b453a52a99bd2364c1238cec89b7198436a86d709b61dc43c792a9109e0a1413d83bb0e231c4439252b9919e1ea295bc8e310591ffe0fa87ff04190f7e1ef8400a56b23643b592b38f7a231a958c5df0eed4abe209842a8887105422152ad919e2142427c5c30baa13923dcc7b9109d4aae5b881dd15713f4e0c68185032e3f4a507c1d7141d4aa633082870dad4a9e034806f09f5356e6ad8ce502fe338a6adc18d030a356a94fc3cb0ef1136e94f86610dae1b543ce8613254e136a950c07b09f5136e3ce86130c22497433084db0e4a1c3e3b9870ea53f198436a92a10f3a17bc94f52a18cc21b5436b92a10b864a9e2ea828709c94a8633086d7050e1e3c3b886610daa1b5c950871124b617bc3d383d525354a96209864908ea10aa951c1910a662c52950c6610e494a6e13d83baa533198426b84dd25364a7c3c69298a53f1e7494ec6010c2d4a6e94d86110f1a1e7294dc66109ae137494cc7250e1f1c3c2eb425984b202cc08140ed8256053a074c0e9001a03b294ac7710c0e1d143ca45b3879e1b343be44d58c064a52268c4d10b66135294bc5db0b16183a8fac5e90d8a47d294ac7710f364a4e1fa8796a52348e43f7415783b62b0a0a8c151001e055a947c1fd008219a418082188147028c00580a0a51b01ac050528b809a10e2944c0090f5e1eb2943d1ef11394a161fd8798a507197421b528183fe0cf4119527f86a60b540aa527d8ace116a93dc1ff0d1208c293cc0b30562040a93bc65b0d4549d6348870d06821d3a939c2dd077549c616a8350a26349c489391290eb244c2938d271234a1d748d952718eca1d6c8d5526f825605da3ccc7710f3149b620d81fd009e0092935c66309ba10da934c66309ba10fa933c8d10fb94996335804f0875498e44d884ca4c31c343a7525f825a0eea05cc1bf01710a96152829f0775223e459888ea4bb17bc92dc4b109c9496600e817aa4af1a4c1195255825605c2929c6f309fd49463b886090de61e5a11ac1ff0d2a08d2927c849249b22fc3e7524b8fbe0512924c6490c9e1c1a923cccb0f363252922c84b248722cc3ef48af917e22ba920c70d0e49207e2f784e48f871f0c40f523f91a2211a91ec695046548ee45788bf1091221647188849023235c408488b914a222a91cc7bd111148de44588a510511ffe426889b0ffd47b631191ed10891e4e3b88792a46b087c14e52338e3a0f2c3bd52318d661b5a917c8bb0e0548b640d88c911b11aae312874a8d531aa431286aa91ab1f0446e47bb91aa1b1c3dd88b70e0d22ee47088e311691efe3df88baa41f0f34907522ba3de234a914c8e5244f47c490f4a8f83aa2a3a90fc3c9243d489610082030775488e0978024a4431a6c38242f3836a0bcc0dc521f8bda1c743bd47e591ae1f9290ed2070801486e20f84210bad48662c085250a79485e2928556a42b0384107828ca42747cc38352118d8e09ca907c5ed0d8e1df2906c2d5241709641eb83baa4130db438e84010ef2481e8f8883a83df481c0f481ef1451481e50881eb15714816166832aa40717b43bd52018cce10f2476c8ed080221063e18840914f1eac4538622a3ff059c0dc51fd853647ee4748817917a205a8fcc29b116a20564718814a3ef04ac01251f58e061df48f9c8b723e3235c46a47eb91c61faa3f8c8a50fe147be47188e0a3db233c45347e791c2238c41c47c18f821f9a8f5c4b509f1) (ReplayFast.packedGroup 6 0xe1c97782ab277a0b22400c3bb0e2a1d2c400874ea77b1a1490586a90e2a16843a753bb9b3e367419a833b27734d4c164840907760a8497753b7847a42041c5838d05aa367c6ce833b276b4d4c16453b385be0bec17e8fe5216e14dc0938144a763044c7a453118d0e10742489310a75f0a9c93d53ad8c6618d401253aba4f60a9c9d4c10d1f2d4e9629b90b6a4fb1074342849124f94e5685a938b8cf2453a400c6070f2d138685888010c864a6c9cb90b9271641bc11e908100b2190c310807f213e4e949bf86310c661aa427086a90c86125c848865327294e9e150827b016609929d2c6432166193485b93a38d464e863188724a733103c3cf53978c864e029c5c64326dd4e2602d935ea6bb18243cc434b868a0d2c1dd4801900242c2992c18b00ae4e5a400d35d0cb2200494dc6870d4520069ae939b2172196403f909f00b619f49bf86330c5e1a24837823d21021aa440084e1a15e12849af885910a2226c46788050f8a4a6c9a2838b02fa022401384e126494a6e85781f7062a089c147934505820a1c99293a0900308f4840880127324e22400c6a9092e42449b381f7217219f402d84150cb2367c6ce831527124e2c14783f7044e200440388d1106e211c42d842b264212ec81386d906660a1494d538ba71642ea460c8d11152188a39dc67d082a4c842a888590e76226c460538b82fa367c6ce840f05820e34142827b05aa0eec19c938aa73719649c0c6850d454d769ae8687270242bc9cd90b90d46196c3aa90b6a7374e7c848802f215e4e6c8378059047a42049b9884711a21f1c9d0c19901114e6e34381ff273608ca9cfc687273b12349bb539ba15e0cfc1a69081204e067402b936f0cba196c84890b7272f00bc99a8e419c8202229c0d35d26c71244354535da13e016c9ae9081270241bc9cb9362a73305f49c85397a1661a0c85a86af0d0a42e431286310d0207dc20a91cf10a6234445486230e164e5639290b6a71b0c0c395538980b64d9c9c35363a71242bc0cc805b272a4e048378681272e016c9c684150f9220dc42d938526c611229cbc199062a016c9c1902706824e5685c935f10a2233c3e2938d811200bc848865d0d454e0e02d84150a9a11244288857119e22cc3e287e327054e269c4817d271a4e469a2838aa71b4e240be9367270241bc02d938d0d4618ac31686270cba196c8489393217242dc385906f0d0207dc20a90b3085610b426685371e923f949ca8623272222a29cad0b31b3e367435790b521760114156840f071a0b5417d8359077604ac0578024a727211c9c8c8d1271f214c8e7538d86824e2e0c29026a7134d9c9c0906f00b64e1e9b08088a70b18a4351538180b610540ff8689250208cc8138315067e42e4990855110a2215c46788b30f8a1f8c9c090af03164e0e044800302c14e0602d9367030a02229aed09f00b6105411e906f03fe1a24118935d054e0a3c85a8f970cf2111c4288855119e22fc3e287d701ee00040cb8088a6ff1964351537d867e08ca937c1a124dd4d9620d9364a6f74cdc36a5379a1721d5498c90b6a6ef19743535373882600bc21693350a664dcc85b83031fc939067208846a6eb00bc99a5373805e4cd485b865b0ea14dc632d872aa6cb01349b2536f8d121a8a9b6c68925014dae3c490baa6d307fc1195367804e00bc848841b0cba4d9624b843ca6c715143a753618f9220dc42d91cea6bf105433e854b08914d76154927aa6b7071c7cb53598362028a9abc31507154d569a38ebf021a3e5c039824120dd4d4e141827907754d4693090b6a69f48fc429534d852642d23d7c2270f5e201a9a5c83710b54d261818152a68f01a47cb806b038e409a9a2c40f21754d0e3a6874f0d1613523d5c7ab10894d063458789267f4b942b2c6370de915862b285610bad4cf61a090b8a67707dc33a8622a6731b5c99bc6370e494cd620986530a6210b23d7c83710b6453a2bbc41d091e1eba2bac5750b8a15da999c70d0cce1902998c53308594cbe209806508c61544996d32126574c8c0b053298cce1ec2900c41b24014c9e3b2875f21020c0c85b5325805a00a47a45323a616215a990c67d0aa2112298fc1a7263b01ac04f43578d2201bc22d435586aa0e9c1ab531b807a046c97653198cb61a9a98bc05d014e0022401c803262b22fc3eb53138c7a18c4988c56908b54c3e007800b02e14c360058172a61722cc3f14313893a028a187c313073e0c3a984c605089a15ba91ec07b24794c1e300861aa4a30fec9284bb7878a0f3c5db4179807a026400a80e682eb05e400b817495d307f402382128e5b0dec1bb8ae88e5312c427d46df8e5a18a439446db8dbe189c36d530591b6204e45e8812816b140427c80b502054c0e12a829a843719ac10d5301815a038a97fd2e125394bf61fb834ea5f704ac0b95223a4460eea97cc62525ef189c37a52f58b9213ea979c58d15794bc697891b1234a1d8c89452f1a5e246a43b09126a5e31d943af912ea5df02b408152ed815a039a3d0c7710f411d46386872a8e9b1d343188750a56f0e6c95b88d289c3138421f52eb83b6078c58f41e78bde4a720abc15703ce075456152e78b764b9a974c6010c2e4b9e2df84f8a5c3106c2f7843e8c3f078c970461d8c3e16ec30e48358736210c41a482591922092972c68b0f121d2a971c41b0cce)) (q (ReplayFast.packedGroup 6 0x1a043f080530016005c9118545276a053c7f253b5882a112442b88b30fc6214c46887dd024e05840ea8315027e0b7c1c452238fc2002c6cf8d9d2756488c98053879d7e4d9c93e909f20de014c9c3536b8e1a1d22995c17d213e3afc3f08053265601c40d4816902ce06847cb90af1fca043401580890f9220dc42d935f271642e485a936b0e994cae84f927d20de1a040fb8ebf0fc210540299027265642bc2a6844910b2226c40293b5267b041499e90b9064a4f1e11390bb051e4ede20782c6a76b3afc84f8681215e05f49c1d383064a4e9685c933d8d0a4eda995d02702fa10549b381af1fca049c9b0808902263d2499e90b90aa24c84192932aa67b04140d78fe50d0a4e949d5859f0b421a9c0f1933d195d4eae34293850e9d4e966cf8d9d0702488c164533d8cba196c9d29090a4fb01dc93e532da76a4e2a992c02b088b111404447e1a7561f8293ec2ed204d1886310914e888b1f2441b885b082a11123f0c7e100ee41bc840823d1d7d22362a8831d26591f868408ebf204e08f483782ed80e64d6a050c65d0cb6424499290b6810342c40408ebf05da04140508687092a1f8498c80a3013a42dc0be81a5036206ac021803d204e42bc7f290911e924cf4094d24504990286176810501023afc858909f082a4eac93e831301420264857849b001e009c01f803d21223f947a4853302524db4446906f00ce1a04224885311a2211c214842d0976133432190b30d464f1631786d48253020475f90b105da4eac082927d013200fc7f280a10936424418990af204e060c094527da162020475f82ed275604140be81a503624f1404e849b24f94f160408ebf21620bb49d581a5036205f4082804324fb04a484842ed81023afc858927d05d94de60ff923c9007200c07b527d8d0e107424a845b24fa4c442b69379215d4e4e0cf809ea4fb1a1c24a90270fc24c649cf86a70c8649f404f803f007a3f949b190af03064f0a93ed091082642dc0be81b1035642bc7f2853100722a1c216884b11661f7c0e3824d1f2e046c7a447e1a1021a1c24a86a70cb642dc3f08763215d1f8685b908124fa1f8299ec02700864cd484842eda13e020475f90b127560bb40be933d204e4db483786a9093a126c85790912726026401f81911fc94e4e340806702fa105404981911fca04ac446844910a6234442381211e9200d499a9349216d4cf699e849d030e42ba99ec17d013e00fc575c17f1fc90bb685880811d7e4eac354849d093642bc84882ed0252069404c803f1fca14cc50a488d8a8a152c99e8176825342bc0408ebf213e105481380650a9a04a40fb86810892214c46888470f5a1f744468099004e00fc01e8fe51e92049c2998009028202fc214488d8a9a1054032844910a2233c446885311a21f740d58fe5024e00e429993c5028104a684f90af204e153403290b101023afc20a906f025207fc344823303560c5419f8fe52172049c99642eda162020475f909f27561aa424d9091093a42bc0908f49006a0bb49b6906f0d02047c9de90b50d061a8c32d90b727264cd240ec65b25510bb685880811d7e427c9d586a9093642440908f49006a024c04b849d215e105481380650a9a04a4340844910a6215c46888b3108e1f743f19335216e09347f2830307120c540b0812502a5093601a81270a6607040a04129a13e42bc813854d00ca42c4040835b082a41bc0ff868904660c5419f90b90aea4c8442b824d0eaa22cc40690b70fc622f40b0881d0252049c1768fe506062baa9e2c1d90b354d2e34081f7062a0d0411390b9100e4d2c9af53939f2e01849c953c39fca3d249e0c1c115714efe20d843ca77b019c090811f1e923e5c05382932773453c9dac0f7262a21529d5d08127561aa29d8c5cd0b8e15ba9d5c49d215e1d8c3ae90b721724e5e32d9240a71f211c4688067271d1f863ab90b889c300e42998127085a05844228283919e1f82040d0b109c20a0c0408687273e4244327937f21650bee17d838ca3db15ac1a081748507427c02d8081020a01fc6cf8d9d275641bc11e9081021a044c7cb8f49015a47b49cb90b9277a4d1481386330c6a42ec20786a9058e0b2414184a0a3db08f4840909f00b6367c6ce91ed21724ef481381a927724e429b9c2a107754d1632186a2a3db190c342939b0d4e42cc24b864f2121200625884fe810302049d8467f8d5e1b3a040c083020a4eac83781f7047a42044008687273e424404090b90cfe4d8c0868f9723da4d1416351eda15e42e415790b50d46104c32d8659216e42cc38593350d5e47b2179d24508590206400939f21224eac837823d2102020403f927d215e4dcc426889b100a0bcc9d45223866a0cec9a942f3a68a49f434381f7020a488c14782ab055e42d433d9385044e0c541c3838b0e9e4ed42b682f2a44704141634801a75641bc11e90810102041403f8d9f1b3a427c0868f97015a200485c93bd204e4efc85d840f0d524edc16482c7094218cc31a8283850609e4155804924454efe84f90b9277a409c0d49391213e42e49de90271b3e36749dcc33306724ee29dec681082a07dc192932110b2226c40293bb844e0a3c977480180fe1a1440093b78d461aa432e84a0a76b367c6ce93b490031a1411e90811b3e36749dd93b70812103c20192ef055e0a8440053b7847a42046cf8d9d276e) (q (ReplayFast.packedGroup 6 0x1d443848661216502fe02981270072192433984150106367c6ce82df229e214c46888470f5a1f742158009027e12ec05f86ac8e13020c6cf8d9d09761334356d2551e91111e34593da885b047c7cb4177810642bc0d88fe5082a014c03593552122192401c8447216e1d4c29b90b9085a0d042b5884b071205dc45982df024a492a223cfe5010642bc9aa90910072014c3398415088e112442988d101064d5484880530c921054423842b097606c46cf8d9d0e620ce419992551e921334356870921651cc604181b12721111e04190af0362151422383150e6e0e2c85c870d2686169a223c083215e4d5484880390362014c3398415272a0d0419c833321721cc435688d110a6111a356c0530c92020c6cf8d9d1152211c99d842b0d5a12ec92a8f49099a42cc9d2c6610da94e56029869b15e11c2633087090e494d560218499263d4cf635991ea85631c3c029808300da4df485c93ef01061c3c0d8806d26fa42e40ff8fe500a6427c6cf8d9d0ea642dc9949091264a409c093932f062a08b41c4838b07a60bd41f983bb05624d6a992c053010601b49be90b90ea642dc0d881ff1b3e367419e822d04660e241c5868f07a60bd41f9885187760ac427e470f90a21c3a92bc765215d21468408053213e020c428846321224ca49e44851a102014c428823f20dd21460418851204e014c03590811d7e4e1a92ac12126a605e275fc1ff069a495a428d0811fca427c041812710a242e4446906f00da02d2446c23f00a502d634980b490a3105444640b583fe02d23ebc5cd0af1020e0298ebf04924204041805b274a427a041cebf00a60924840824120de020c9c6902703fe01ec34a80b584620a9c9ad40839d7e020c85781990106014c84f8673082a3afc238933d0a8a112442a88bf0fae214446787c5048241bc1249081016a01dc03993550aea3e5c04493f100020bb614780f6816b014c75f824120de07fc124908126fa15d419e93e281074c947f280531d7e09048378249210206bc0419027067a01dc92a40839d7e06140298ebf048241bc1768053213e19cc20a8ebf08e24cf42a2844910ae22cc3f18855117e1f5c120906f03fe02d400080030106058418a822d051e0a9c07b8f96816b3afc029909f0ce61054238933d0a8a112442888cf0f8a09048378089020a4ea40ff82a704621a3c05a53259d7e00ac029824120de07fc1249081264a409c19e8077045a0a9c7cb818d213e014c33984151d7e11c499e854527d6112299ec0531d7e427c238824120de07fc124908127ba0cf403b926f045a3f94153939500563e5c42888cf0f8a4fcc0be933ca7e7014c75f824120de0924840833d02e94f760298ebf048241bc81382ed27b94fc60ff833f0d2608ba9eed02700a63afc120906f049242049be90b927ba4fbe3ac90aea7bb3afc0c293dca7db12c427c53e183fe08cc118833105494f7675f8053049242049928fe5035e427c20a8471048241bc9be90b92642215c45987e30aa207fc34b8b03094601349ee822d062a0584092814ea7bb014c75f824127ba41ba992c0531d7e427c120906f005606049f080731f2e4c949f690b8a64b014c75f818108e215449aa9324a7db014c75f8471048241bc0ff824921020cfc349822f272a4fae42888cf0f8a4cf29f0cebf0302049c029909f08e21054120906f03fe0924840937d21724c842a8885711661f8c0b0831527c208ca9bec1ff26f94fa62b485a890f7235c43d53318826192499853cf882a4f3a387d3cd215d04c638785d7026214b29f3c5650e914f7615393dca7cb14dc9d3c41308591ade35b93a6a7c74a049f0c22d0d1e0a9c27e53df881e0e2a9eec2a909f94f6e3c48748a72b0aa49ca5355a6aa014a9a8c0530ec24d429ecc66124814f5e02993d58ce6453a9e9d3d300a54f369e68052a71b07fc9c653d38eb242e29e8c0ff00494f3e2a68448a79b1d9484053cb835216a29e4c761216d4e9602c93a503fe41ba9e3c553111316e444488c911294e9602c805720de409c9c6c33d24794e1e3ad90b8a7071c34333938ca6fb1a4c9be53678de64a129b2c1af0b514d86093818302c14cae0d5932aa62301e4988534d89e6175a9a5c41d00f215b422d4007800e03da280c4b10bad13f627e85c70a0147b607b87d5919e1f52858c1a923d9014e029845d0d5242c29a3c1ad265700fc04f527d8cba4d9221ec41b009210f205ac6050169488e301861a8fc308c4050c0fd01450206471882d0735014e858808100a601d47cb806f1d7e01e4813868726c642bc351810d0141014e040934700a5051609381830a6600e40a247af8f624242029d0b101021f8475f927d20de427c9959223269601c4029800b002e06347f29391062a0ce419987af06fa054a3d7c68103ee1ebc6cf8d9d051e0b1c160935302454d2e91180711f2e4cac93e906f1d7e1f840299361021a4d9c42888cf0f8a42bc75f909f011200bc848865d2176103c1c592a9269a4d2a9b3d0af213e4d7c9d25361a13e4d9c9b0933d821a0222911cebf204e061493e9027213e41bc34081f70fc210540299223215e153422488591136201499e909f0d0242bc9c18ebea44749f4813909f20de1a040fb87e1082a014c9c38105244642e4990832510b2226c40293c6a4473afc9c381131e9204149b3927d00fa409c995909f20de) (ReplayFast.packedGroup 6 0x49a23efc41b25051f760399278826706f40994265840209923c8c7710f211e563b887948f2f1dc43cb423183fe08c2117c1ff045d08660fe8218842b07f410a421783fa085a116c1ff045910e620d8438887f106c21f46bd8eea1af222dc41d08b514b6210852c842707f410947d987a2480a21dc41b08751ee603b8ebe8f5b18249b347318d224d2a35dc07726d91ade10086b68d5b01cc9d742f387f24a5211ac07b0469020e20d926480c701840338f8e80a70ebc1d48350806f020c029909f006e01847cb811f00a6427c01b806720de020c031806b05e601847cb8099001a10b6153810285e7014c84f803700ce41bc0318083034a0bcc84042f782420262029c08300c60bdc02990af034e4fa219dc1a525190bde0418493215e014e03180530eca1d643af9081217242dc158c56d24e908ce17b83ba80c7018c8408083204e014c15880650466427a199c06d03fe0a9c11843238b7e13fa158c0370106018c8408053046708cc15890ae8467018c9e641418cce15da094c135036d018e041806300da409c0a090af046600dc09484930d7508ce0418141215e06c4031806d03fe409c032805d213e3e5c34a84930fc104a60418141215e06c4031806d03fe409c01b841d0d2a48f42498231062a4cac04f80a308b60a3c0508fe5007a04142a28f97024e3d240b080a70fc604a407b41418106018c3d793d2825322cc3ec4063a04e41bc19986ad215e061c813906f0666018c7f2842d0d5a0cec85740ab823e0262031c063006e020c119848f2122104c22e86ad215e0d6c029867503ee049c29980bf00722134422884b1136233c45988050f521f7c0048145028204a47cb80ab064603cc113432387920c7c191839b105a238c40c875f05d11c2608f81028253018c01b80830d5a42bc216806f0106047c0948098885b014c0318037010608cc247909108ba1ab4857806f0cea06ac04b8fe5017e2134425889b116620143ef824d1e92071c7cb844d085a018c0fb93ba885b1ab48578063006e0c5419290b90d22014c930875f216d08ce35690af010608cc0d58fe50252018c01b806f038e10b404e41298106010c01e8709212204a47a447098106014c0138043212211e499842338d5a42bc0418063006e01bc0fb808300a6027c0518043023e42447cb847904651aee041932b15d51ab60418063006e124c0e38f970857047c9ac433380a6420492b902720de42040298063006e020c158c0b5270d08ce209808300a6009c01f803d1fca3d240939331262e4ae442240bf80724cc205ac493083a159c1ab40378106014c84f80bf006e11b423190af26aa424201bc0bf016a05f402986ad210200dc8578759217242ec0a9c34127bd00de3569081017e02d40be8053213e19cc20a80831b3e367415881531fca4d548488039216242e43a98233217642dc837840f07160e3419c833305fa0eec39881050242047c9de8f491f2e42d40e080a705461aec160803704ce42cc06587090fa61ee421547318d5a420405a817d017e42ec207838d07160ccc19c87ac880b1acc36a4233817e1ab4840808300a61d4c85b90bb00d602d40be8d9f1b3a07fc19e838b071208b4119840508160bd434788508d5b0dec05a42f380a61d9417990ae817f02d48138aeb016a05f484f808300a600fc19d90af017e11742319091265242dc3b090812656005c0a7433b80a61d9499390810c8e42ea05fc083016a05f4029909f0ce6367c6ce873120de223484086ad217242ec20780bf07160e3416a833b07761eb408293bd216a1a2c3c486bb05461bd23d6cd9f1b3a1402398c083007e409c05a817d00da1cc404c45ad8b76157e2df84fa8a030b1c90582c885f70fdc90640bf88160bea05ac08300a61a5c05f80b5215e1d943ac875f210242e485b90bb03564e0c24f93df06821eb405140b5817e427c04180531b3e36740d680b508ba118c848841b26524a2c85b85a90b5a17bc3a985ff2172157c28047af80da4df205ac0bf010606b4029909f0ce602d483781f7111a42040a990bb081e0e2c18a87ad27ae216444d8805044e0a3c16347ada04e020c398c11f26b51c3e41b88068d5b014c3a990bb216e0c0c323c40f0719054e04181ad007e014c035812b269242dc3a990b9068215ac93740b5810602fc0d6803f213e014c0368647204e02d4840937d268e42e424c8753212242dc181838902a60c54092932e816b191c813808300da014c3ad80b52171191e029932521020bce3ad90b90d2615ac1a693508563020c02986430c921eba05fc053213e020c6cf8d9d1fca1c3c05f87590ebe42e485b90bb05624f7c0d29027038e103c7cb8387023e0bf417a82c705564dca158c05308da19cc20a83150682409c2a69361264611220bbc1c1019902fe029869f017d04fe25884e8817f1c3c85782b120de3f94029909f082a05dc81380bf216e1d4c85c90bb216e020c0d88fe5081e0e2c1c68335062204fc8488499014604849e1413f80a6191c01c853705e64eca05fc0830362014c3398d9f1b3a4ca484880390d3602fc18a821f07120e2c17e82f508060eec09f90b502be4ed40e393bd1f2e0a84505413f85462b9205fc0832652424409381b100a64cbc85c8af1066a0cec0fb805301064ca48488127265e42e401c8649036219cc20a80bf229e214c46888470856)))) (q (q (ReplayFast.packedGroup 6 0x229445590b90362495409083552422492c18c88a2a58b02c407250b9900642e403788a506ae071c814902b0eb240ca85cd2c51f3122b601b88ad1006235c0d890b8a50701b404e509194ea057c55248ad915a4244810803d08721ca430085a4a47b0b6c09948ada122408401e803724d222b2848d021007a4242810c803006e4a0c81081ad036242e491e93171e523e4c7c584c9038216b492d8b7ea62f00dc94190211b3e200c0d681b1217248f40e39316a19b433484053179e7240948119299014e00d42648061019a1f2c92692ad1092188291ec06f114a22ac85d8f911f3608fc7c750bba422495c11f924aa17342e485d926b247942e685c81c7204a117c81150b980de229445590b9262e11d492b5317a12a08fc83e5021a506200c01b88d720423ca47c98f8d1f324b147ca80650a9a4c847cd803711ae4c5a990c0350ce642049a78448a58b01bc45292c51f354b062998ca4a527171c30b5021806e4084935928311ae200c2af92c10cb64a540e39023206218342988cae8f5700d484086730f554a3603688e2a13f3ce48159025204619cc03080350f564202810d321035600dc6cf909f2506235c40184fd0abe4a2c810808b11c64a349495321a5064c82997c54d0a9e42aa990c0371b3e200c990532789924c9601a90810a324c8e4398848a13f00dc94188d7100601bc1ab88ab1f2e00dc6cf8d9d264206ac1aa909f038e40a4819901f0c1a0c6c6385321838e3ce4814902b1fa24a6481180a7017e00c426490cda49e033246bc8d700de2294866909308ea42f298bcf9910063e349358f950a9a4c4e01b860d0abe32d2962c3570eb23e8a960d26b112a13f294cd2991e714ae67a381c11fc54a660e08fd0a52b071c814528b9516071c3069028a50742dc9415021a04241fc9459082a527407c836928b20e14a36468823f2056428c945c60d0a9a32d2941c0430b5a4efc21c92798cc604fa937c60d214142de021909180de42da7f2cfe5212149ae03788a4a4d319749df5265a052119c8124d9b9b32366c2eb5257838e40aa92acfa31f361d6c7c8524b838e407a908c1c720410c6618c831b2065483626492ae8c431884957480390064842837c06b02e5200e925806b20de2294401803f007a483401b524b80d641bc45288030086003c01b88d7034e05ca91ecf9508be3e4a837d06f242301ac40190b3801e05ca837d0b3006e200c0078043007a41bc01f920d834e02446cf8a890abe2a2c5148a870afa3d2c0e08fe6a167200c007806b02e601ac7cb88ab006e200c0078043007a41bc0d38091241636746cf90b2a0df01ac866906f115605cc905c1a5034e23464689082a4073d04264906aa39f41f42648f42a0df41bc8518475211d433623f84732129200e3548802a16b42d440c50c590e6147a7cbc68d08b5200e7cb8802a1773e6c23a8f92a17341cc23a906aa16f116c31293bea16b358c28f50b38c1a2a2a401d0b30abe00dc456880300d6027404f8121034a067c7a190831fbe07043068b84a167200c0358731213e42c60d2809ea15f3e6423f8f9aa13f420c848d08b0eb24212840c4c9254941be234845f2129409e331843a9fcb1d743b290cc9f2f069c2d44f498b8a173427d4ebf814e070401880cd03e61fdc3e84d9f8222045c79448ad915a428423490bc9b3b4a743008322900701ac4018af191562bae27e88e38552233e3478230900701ac04e8121013e067c98f835b006e200c27e855f0b5a233c44a865d0cb2196c275830f11ae238c3068fe71e96430c0e082e516a5238e5c28ca7189a32bc09e8f3109923f8246bc8d72142117c84948d788e6119c84748cf919e2346838823f2179233e30688ad170a226c11f8fe903823d3244dcfdd03823d02401c1050882116c452866f0d1a200c3b2823f20e1200e7cd90731e9a226c864805f014e0a4c40182269193182c2d548bf8c021ca2004d243001122f657d81d7158122ce32c86a0915b11fc23390a291571a5422d48a58d0e116a451c11114d9226e83990a306361cc4866455fa53a18042af44e18eb643120c1c18309c104c690d813091331a2c9f3424d8322093239dc0650e75225e1e7921085ef00f417b40ab80d202aa44ac6830d49224e20d933290871054990420d8ea64b120fac1f50419109e20984268853104c214442f882610ba113c1f7044d112620a84488897105422540bf88f202fa415c84310551fa642187e890cb22944324881914a228a436c8a5110120de452886c8f6f20dc3db47d3906e1f4a3e4c8370f9120c644d88308f6b226c3da486b917a21aa430c8bd10c1203645e880c9037232440d480b9192202a431c8d710c51ece46b87b28d63238c358486791c6219a410c8e310411fde45987f6895f22fc2574873917e21ca3fac8bf0fe91f3646887cc9067233c41947a9919e1ea2358c8ad0d61188e45586228b7322542dc4891912e16e2433c8910b71219644c85b890c7224c2dc44af90ca12ba419c863095d20c643384ae873720c41cd482f90660e6a3d9c82f073500263d980088f531ea400447b58f6a00223dbc7b7001122a63309338911b18dc36b485980c24e2a428c07926250c4e0d8831286af10741ab484d88de4e2210dc1fd0435211e0ff9298905b1084960481980ce473a403c41b251520163b892928fc7106c93547e18836) (ReplayFast.packedGroup 6 0x9461ad80370c1a00dc6b184c5097a09444048fdf0a92151c4334fdf8abe2a8a451c319012e117401b87b71032215443980ed0936125424e8fe1114604967ef81111fca484401b881910b61c3c340805f0ec642b46b184c706ce089c147829305860494143932f21ae434c45690d09fbf00dc6cf933b0a9a2a942d6855f24b64cc455148a38632117424a8037012e126c7f0817d093a067c451803702222064429923f1fca40bc7ef908b0a6600e43429345274d40be01b8fe50ec640bc30683670abe29ca817c81910b61c3c340805f062a089c1478293058e0b0c1f883d5050e10443068d63098e434486a88ad21a53f963ae87552112207427e4fe1a0fa1d8c3ae909b272e4272451c81910aa1fd442987cd1b3e228c3068d631fa3132426391cf1e9e1d7432c93811ea5228e7f08f450c1a4c923dbc31901da126c24a849d08ba00dc850908f02221edc451808d02423d1c05384c925724bec85c48a3a6664a223dbc319092a127485087b720fe069485c47b78ec61d7485493972155169e42a88730a2e182c2d34125a05e40ca076c0ed024a1edc451924b252a495c01b81110632117401b881910aa21cc2d3860b213d234626392a49147228c94a47b7824a03b418c9295092642e23d5d3230a350496076831908ba00dc035920b05ee3f4403087b7024a41cc3d58f40824b0c642118061006e105403582f708ba07dc340881910a6216c387812520611ede3db9071093241aa3dbc061082a01ac17b845d03ee1a0440c885310b61c3c81887b7093204923dbc7b711a13f467e8906d092641c27e8cf39241601ac0fb805f1fa2124c81a90a29fa3017c0fb90bd21663d2a79ccf390926433279cd0a1091e424a076d081205603b47e89257006e0c642bd8423093e01bc17b8d9f08ba4a2c0e38f389fa30c6422e9257006e04443b280370c1a1a6c28f8871247e02fc7e881ab24213f460e38fd081db0c642bd90812056108c24f806f08ba00dc7f280ed262e41ca076c05f03ee0bdc211887701da1d943ac90b326263d4c0a98f549fcb0c64840902b0846117401b8097034a067c088860d215e0d1e01b860d0af6127c7f28691210a1d8c1b883772196433c38688ad0e9e36741a38a8114ca103418450af8eca3f7c05f869b218a2122840d08124960c6422e8037103221544399257022200dc84f90ad8c1a00da840d081215a41cc3b2875920d241e40a9907aa15b00dc03582f71b3e018420a831908ba07dc40c885510b621cc818860d213d420601b831908ba0694088860d210241cc3b29068a1033f940308441215e206442a885b10e61c3c28f869b210a1d8c1b390cb219e089c4568293219140ae18c902b2102408e0e39022a1030c6424790a30eb21d7c84090aaa0570564856848f212a1d943ac875f205641f2856d0a30eca1d6483f90ab215a06940a94d639032358c28c4fe78a6610a2073c0e700d64a52073c2f701323d2c01f81771fcd0296088819f1fce00e40bb8f4b2186131c07390bf014a0a1c07b9349851e0b0a861d2af0c9e194c85f90c3050e22a20bbc0390222029c2648176a6773ce430684c90a314ce643b9023030e153450b487780d621da999d33305ed4a267a384c9014e042c850926f25724a2401f8099266701ac85c52899e8e132401a9288a65f0d549978a70a5733d1c01a8fe3257214cc066924f08514a267a380a702161f4c95c819f217140968128f289e630fe41dd4125a47e017c0fb817302ea4bec0928315044e03cc94493331e8a00e47985333919200c47f042c9881e0b2281ad0b31e8d1ede03581a505ee3d2c053817325f604943db8fe6a06301ac17b8f4d014e05cc97d81251fd21ede01887b6a05f40bc81a88ad20614cc62858a92a64b029c01881c1019607cc13383ff05914c5e17b8f41021618348358f4124064c92945c8c9099249d642488730c1a1462076c0ed1e9942ce20980a7119200d493a884490ef42cc04c47d38a3203343e9887681db00d494585331fd200fc076528b8826029c264927525154c4e08281210c1a4a667a191cf26494a2e4228428a4eb1ea40928172a19b12648475081a15242b445684fca057408c84e9275213540969c788c8960717bc27140e78976131c0738287217d2bc69a788c886330c640368af0919300d484048ad8e1a111a401c653274d0c6635490251f1e3e6c4018f8d115a0c6401b902b1f2a028c082823f1f22206442a8873119205fc0c38f8b26ca3e62464cb030a9a3e64464909f8d36147a815c06f06ae3e8c3ad8f9105ee4cac7948f8b02fe4f02812c1c70632028c0908105219a22b44018037204a40ac80f909f1032010c42a88732516077c28f85190dfa12ec813902ca5171a6c58350cd8632200c01b806f0146027c0828027008600f401f81c72056408c79c9299014e132486652658086495632e843a915b0c642d488aca177171c30d50af8cea1a0485148ad806e22b48578f9924d6119c7ca502180da027a46bc6850d4d22b618c8037100622b40e39264915b235c021806f013d0c668108121063222b4810803d25063e3c0d88f91047e1aa47cd48ad8632408440186a9007a228c0909282914706c485d43198632228c7ca88031f1a3e642a688ad262542e60e3902491470c6445690211006048401b855f02224a2a18cc8ad2042200c01b806f06ae)) (q (ReplayFast.packedGroup 6 0x1ac0cf8099017e3f3401f824d20ca067c2d391a100c201ac082812123723e1c3068467014e4c743109105251a478c42c8855262a21cc07b851f051e1bec93d91d48c43119c6b190b50992460424d869b23a9169e0358099020a04848dc8f870c1a027c2cdd1b908ba123c24a9181264e47522a4c06f0633125404e424d817e071c7e64183847e452205fc069023e02fc8c080430cea027404c91d50932472c0c185492031060e034811f017e460433a91d50b363e1c021809d091e46848dc84992396060c83285750a9a045c0e08a2e830701a408f80bf230219d48ea859b1f0e010c04e91b90932472c04c81a5229221dc08b860d0382435433592ff146102fe08f80690f6e11742d39149030644144478099035606c40d29019239641943108853017e212c921824d1f0e166c8ea849523421a0428b40bf8b4e4524034811f111e02640d590190362472c29980390f6e117405f93a723aa195c18c90d48c43169c8a48069023e223c04c81a520ca06c48e581ab20321edc22e923f24ce18841268f86911f060c88287b708ba009c020803f21aa406432b823b23aa127424a91cb234214cc9c793a68307169c8a487b708ba047c03486ad06660a9c8ea8695045a19248d08315067a41940c1809910df0034081418380ca104c0d581b12032472c2a681828b4f1edc22e80691cf639e443b90d500820c648ea859b0b4e08fc7c3910506660a9c3128695045a085c10c91a105aa09f413b83bb06924194032914f15e246e218cc069023e010404c87b708ba108c24e84950cbe472c8d091b9042e086413f82df1f0e139c26483192032067c8328575022e15345494319806a05f429983190f571eac42547b7823e01a4051809d004e010401f803d21aa40647c386570f6e21bc8a48877848a08dc8ea86ad220921be0d8833b23964194299824d248a4e9a3dbc069023e027402090d501461edc8ea86ad220a08dc8a481b1239611cc8dc47b7848a11e48a481b123951eae92181c1028d19d6021849b0139188601c853308524e9c25d8657263609fc86a45a78cde19d419991048b3702b401e811f0b36435413f80e28b3701a408f823b220a0a9c97745498eca06ac8a44547a39608ec11f90d522924a3c3af91e689d7493c06744e789ce16fc275431980723f9a073d25b096216ec27c40a5856a233a031c31901ce018c7ca8493014a3e6228bc065279d138601a84c90a3621c4437923f255a1882262c2d506110d1e3498230866b098432042938b8a173427f42518b96175427d40e781ce018e220806302a701b457540ed8d1e13f2073c319006e039c0a9811101d9054e0a990a3093a42820a9c493092a42f2076c31901ce3ce4031806d08ba00dc076825111c60bdc85381531e8d0946036845d0926238c17b90c102a63d2a076c0e700c601b4575831900c6124c94a81a50f72138484140e7806e044401b831900c615ec03680ed05ee094430682932146126c07390b8852701b422e8495091e3d3484a80a7006a13243e981c11fd24bec92b425180c601b417b88e309fa00dc18c806300da238c306869708ba123c12886fb0a3e21c491f87650eb240ac94c88c90f5e3d4a128d099264e3d420a9c6fb119213243d540ed80c601b447180ed09fa0c6404b8495091e495c0cf81a5068d049625e886681db00dc34d860d0632025c031806d11c615ec6ce8aa881cf4bec84790a1006e49bc7f1855f25450236341937e80c702347c7831908ba00dc0318f99093a124c24c8f9b1f2a3e4c073902501da206434d85a681db048425d84c702f20a1c7ce40e7836208fc7c84063811a3e3c18c80370af618340528f9500c6039c7c880ed024a3e342a68187163618742078af903ae2afa092c60d08ba01ac17b8f291b3e04947cd849b1f2613246b1412581ce3e443ac8fa302a63e92076c68108ba05f404a81a503563e347c5854d0892215442b88732616223c9b0859b062a0c9429985351f463e4c7d0849b0cce49847cd843f0d1612ec7cf86fb0a2d039e3b287630eba3e6c7d093971f45029601b860d0af60c6420e849500de123c7cd87650eb21d7c7c88fa31f423e9420786910e1a22b493087491b3a0d0419a86091f1a13fc0c385cd096e22f47c9809503563e2c099853313ca0092046c037063203b4052849b20d61274838845d022218340738125011a04849018f41014e00d43e9889b25f6492a092c0e7006e0c64076849d014a41c43068111092a41b443b8fdf0a9a407a073c037063203b424e80a520e21834088849520da025c7ef854d0a96407c83c81a50d0a41a43b1927720ed029618c80ed0936127422e80370f6e206442987cd014a0494849811101ce04847a580a7006a132406681d91ac50496052831908ba00dc3db80ed09360494090860d020a206442d870f10aa4c54340805f1ac612ec12884c50992131c7a7865925521a8c7a8862f05261b6411382bf26ad131602f8f45014e132c07b909705261964954909884a33f447f04125814a0c6422e80370f6e03b424d8495093a21dc09281110632126c24a849d0d2e117403f82512671049601b881910aa21cc0928fe0814b0c6422e80370f6e206442a931510a61f3491f805f01da126c24e8097012a131484980a52529131618c809708ba00dc3db80ed0936125424e869700fe228c0d290230222) (q (ReplayFast.packedGroup 6 0x99c9a991b91f0e132405384eb0965223e02d82a90d1e08c4005822f00623c8c73d8e790492091c8a490d50662103c578888f05810cde02d82a90d1e08c4005822f00623c8c73d8e791526475412482472292435419b833111452a4e954805a829b00c4791845d08ca053435246438ad2122c455430780960c1c32148cf8cd6013c9df45638ac615742eb48ad809a4802448c86b1121212e277934c9033197c17f82188feb195c95744b38cae483219cc4b30d790be634386a485db0b541a941798cba4af20a9c07b27c1053632e918080b7478c0188f23029a009c02d91d502a605e47c38049008e01148c090d5203208e41218657220a452434486ad0d763f348328055103246e408780890fea1f1c8d0923f274e060c29b91cb23ce124498c417980b64754013800b00623c8c0bc910504724354025865f20324a6c8d091b9031a21da0cec68703131244353417980623c8c356927b1f9a0a3c02a80a7020e4cb48d08179011247b43e2417980623c8c0c480311e461aec9889149033a472a02dc027001600c479182410492091c882914921aa013c0258047230240647c3847d02f2468402d82ed20ca0cf4116828f054e3f34053810726590bb60188f23030222b20bcc64900623c8c23e824721aa09248a48241220a39ec73c8a93271a1a547e6906527c20154083818104fa0be404482150f8e19a491f93e523cd05368f180311e4639ec73c81791f0e053417690d502a64754120824908e244148a48b1b23410bb60188f23048e47540a9c84b234200c4791939f230211dc8dc414d80623c8c176814d23aa054c86a8239048644148a486bb03130614832415380623c8c73d8e790cbe086410b83d7031241940a99105047a452413b833882a701dc0a94339831241940be8e7b1cf20bc41dd840306720e2a0c4c0311e4606240c0914905fe40620a6c0311e460bb40be8e7b1cf209041248247220a452486a88cf002e01dc832818120320bfc0a648cf95e24f843128219042e0bc413b82a507760cdc11642ed80623c8c0148e7b1cf2233c8d08aeb1f9a015408380890f8e1f143e687d505da47541208249048e44148a490d5163701ec34a93e115e309f417c821285db00c47918107014e015457890d50472441403d82ed24f52bc60188f230052197c10b8267019e12ec5789181099246e2578c48d08752bae0188f2300522a4c8ea91b90d5a0454882823900b208f486a80892292197c3e38219247e0c048f386870d4e4e7c2489181266a472a549c07500623c8c1209105054e279634a8230919f00c479188ad90ee46e2451c219042e0be4447c277077521de33c805b005204543e9914e909700c4791846b23711fd602a87f482f300c4791817921aa08e4882824723aa090c8a486ad1f9a1aec425481980620614791417980623c8c43b914902f24414120881890ef00c479182491033475413f828882f339ec73c817904fe085c57486250c4e0bc49f082a5002a08bc132833707751fd642c87d39a2602220bcc2f902f119d629e87fd0b71190e33482188c430b541fb83528b4f16ec2b9459b8c4a085a214c0df09cd0cee0b2813285f701ac85842898cbe085a126c65d0aed060e29993a682f30a241094177a4020c3a0a9c6890cbe4da4118821905f6085a05fc66b043100c6310803080bf19ac10b4031806202fc02f8153220900c602f910500da02fc7e6937900623e1c01e8121013a124c24a91cb23aa1d948a4833d109500c605f8fcd2372017c882806d006218348e58493115615a442540318b4e40640e080bf1f9a46e40858031014e1f4c25d84c92302010c247843880bf02fc7e6884b017e3f343108183020a46e40908f8702f2472c2d3901903220704306803100be46842cd81770fa21fdc0f98ab9034a0ddc8a441778b4e40640c181211f0e00c405f8fcd014e07048dc810502ee03348c084bb01ef010c21c405f814e017c40c885310aa1f3498a87f5019603dc0f98267051e0ffc160418382f2472c31085a72032060c8ea824d00d619d48c080390a660cec24a91b923422064429923f274e10a43218657099243547c380410a8f09fc10b433b849a01ac04e833b0082452411b90d4849b093483241838a8e05e631085a7203221dc24c8493093a46048d091b923aa00e440c8853247e4a9446484bb1f0e048444781790362060a447c27f115921de31085a7203221dc090888f229206c435491d5114605fc832931f008222b611d90d4914740649e08f8691370104109488f8d5208fc8ea4877817e3f3405181a71097071c83246218c4246e2004c0390826049c00481448c43117405f8621239611fc233847323aa46848c0806f114a197493288950f6f1814400462188ba188435491d48c43117423484752342460403780432652027c8f381b10ec245222d3c03f0b4e472c0d68621234201bc249809e8c43169c8e5803f017e3f34310812123723e1c4258877220a4a343db885923c521de2d391cb0c4246e442580bf1f9a04847c3803f0f6e2062425c46908be475493e91808f6f214c91f81c720ca4c7c9aa849d230223248ea46218b4e472c0d6803f0df6441431080a28df701b404c46218b4e472c24c9181093a47548dc80bf1f9a0184339845d229e214c91f88c91f0e00fc11f91490476435413f82ff0425169e01f824d20ca) (ReplayFast.packedGroup 6 0x1dac7c9877a865703b40f7835b0232075c1958ca4a3c71004903877c994b075c1f3861d170e0f143cf84010c0620ec30b91f10bde3294876c71b17010cae1f3857b0b3e2e0c5c085fb02be1cdc292832a906f20dc26740ed823203b43f1c71b190903b608c907d15e607bc07690b10fc61f645b847e391a622148ea88d925664a747f685fd0fc53fb646c92b311a647bc7d287e3991a32142f78c830b7616f418a835b19161aa434d86c50ed21dbc39787370f5a321c605822d0ae6087c87f81a11fda1f8c29990eca3ab15ec2cf8c87190a17ec0af8737242d2a1e36284ce81db046483e8af301da07ba175c3cb05d503b6543800b16e2075453c808b01f603b23f7c8250fdd473e0aa81b481db302c18a821f0246037c1438c8b0d52320c34d91cf045e08d407651cfa1ea440487f84c721da199c21d51cb845e08d437784fca3731a3c11750d582be04f47ec4a8785762a1a7d1c5fd1f4540be39a87851fc61da20f7c11903de40bc543ca7903aa2dc20f7d02f06b607bc1f081e114da2a1c1bf8a5d20630efc86a502f86b6046483e902f03ae42c48d08b8707c240c28d0d03316c60dfc5a95031877e100441d91f12062037c5bf871d0bd21dea818c3bf080220f4959883b23e21a6c38e877b24121dbc2ec85e90d7e15ec84e8b7ea05f0d6c5798c6706fe30fc5b88c8b0d3640c438e87d911b2236c95987bf0ede1da42bd872f0c3a40bc1fc879ea05f322c30e879f0c061e6430b86e10bde40bc380518182d615ca8a7c7e9110545265a983bf06b62e0486ad21d20f1434e3998784a16340c45b881e51709046615f8118a10316345c04a4d864e071c14a4119a102046454583d521a639e415c90d507ea180c208879527e21aa488581d5216229b48828a4ca2171aa45c38b631682441634d821f2205435608c8a8e85d70bac40d88d90ef5434e3cd8a8f951e2e22866c777218b236c861c7bf21831a6c38350b5a4261dda08cc119216942e6345933ea16b0afc545d0b51516076451450b583aa078c5c250b3843e442a856c71f0ed5429e63881d916c5427e10f8328823304648594c4b859a1cd410f8329104a239c7d2411987aa420408c8e790bfa0fbc62581d516c61cd43c288e9102e0ae45a086e7213d312e1ea9081023239e462590b516c628a41ad8383057a2d4c5a082cd2159312e2fe83ef214e23948f88c4b216b0afc3548a6d0d360d9c8a150a78f0e1e14373873517fe0af453641198bfa0fbc840811907020e0c85a90a70f0e1e14373873505722ffa853c5fd210204641c08383216a0d6c47392b321722d8c5a987350e3a429a85cc8e523e2420408c8c4b8706312c3ec50b5970e31cc62792291f49046608c90b3970e0754858c2bf1519046615c85fd07de04643c387850dce1cbc39987350c02305c5ff816b0b3e15cc60ac5bd2539046647291f1182a1b9c08c4c1585722d043ec871b1829046647291f1023207543ec871b057e2a1a84ed29309d1046684e82bf11d61fc447487bf102e17f41f78a2901e2074414e829b02b2094c10e83d5080e1aa434d821f0e0a1c045b18119022e143c35f834f1d0e2dfc14684e705aa010405f509d91d61fc447487bf102e23942fe83ef01760afc13f8407213a42c451480f10d36074414e870502b2087410f850f16c62dfc1a782dd0c0212c42f783b107660b6c30b85d70b3e14b2858d1f10fca07543ec921f0bda071438b8a5d026a0c3a857c59f253942761c983d1213a28a2856c5fd07de1b9c10f878711ce23a4412881721570c9c0e3829ca14f1a6c3b4509f81e248d284ec0f10535426e2cf845702d215d284cc6291e8d424e28791f498971c6c38e8c4a994b1de43bd86c50bca3292845cbf521071a6c38e8371227d420683e82bf142328440ea8ab8a0ff2374440860ea0fb05f482c82bf20653f961b487351f4a1c6c2c98fe4a0f31794919506d8e361dda835c8d920cb4acc34d876ea0b3074c0ed8a28a06b48bc3c35033a556075c0e98af2a06307640eb8c88a05f1b14641502b8d8e483c812d30504dd408e166821f105e205c14b501f91ca47c491950198bca1c6c3bd4fe98e361f627f3d22b0ef53f963b58fe3a566239a7f0d22b1f493f7e3fe85389fa314942a94fcd8e721e127d2c3e91f471cd43c248919122133a7d0c3c70bc603247cfc13d03893e7691587849f2b1da47c9d2b311b13e3644588ea906f20dc46e4f8b8cd208527c3c8d925661dba7a9c71b23913d467e281c720b13d2e0e08ffc9e8f18dc36a4f458096084a79cc3ef03a21e140ac872f06a53ca632f82149e4708541098625001608c273dc1d3170d39e61f883810821367e32f8d138082085a58dc49524d504c62de813095e301140aa480380e247da0a6c86710f2150202dc537100500c60a6805b00623c8c052910504722bc486a40a580e60292578c05b00623c8c120881923a92bae015847b03052a4e335804f042d228e0238216911f101c1dd414d80623c8c0a69105111e09048ea432b865648dc2ab488f80623c8c0a69105111e08e486a488f80b6206632f92a889d7012c40c44df910e154a259c4df066f012421c43318cd6013c21f414d9f9a016c154868f046201ec8d0822f00623c8c73d8e79066e189c37a860907f21e5444791d5029a197c32e90d52302090c01691490662103c9db82c1020a))))) (q (q (q (ReplayFast.packedGroup 6 0x18740d1831f062e40f260cd28b09a92e2615e8b8907ea180c208879527e2442a579c3cf241e39ea43ac94f15e6182c08283ff0fef23a43df88e523e205f436383cf241e1df40f985e90fee21d434d85190e0d305e10f829695e7103c354894f0f362c1415e84071832305c60e869b15e631d41b3821f268a4382579cc1d04aa0fac1e786c702ce05ac65990390252180465e412982522bca81cc73111560d4265ec4fd23d613e407c82650baa174c1dd4cb385960b549a7820718a1305e1f785fd0f0a2c1c5ff87330dce05ac60b4c19857a101c3548c1907de17f43c28b0717fe1cbc373835305aa1b7c8454c19880e0af41e786c70d52253c3cd8c1d0d360fac12a8c19196632e436d85ef1712483c46988db264a020440986e105964bfc1a980bb09fa4a7405a81229973417c0e38fc69967047c0dc81b30af6167c09a8b89196632e490785ed0e361494653d24b11b1306634d8c1d0d5231d41b3821f207243840e3822d01f63eaa5ffc5fd160e3e943738bfe97eb1b9c5834b4182d60d4a583c3ef0bfa1e1a582c94f08120af420686a907a60ef434d914306e22d4c5fa86c7241e0fac99286e10dce13546284adb8c0220024a7c94f160e0f4c9b683bd0d8e4d944e6c71d1393236446d881b10260dc4999494f929e2c1a4a9c69b0d8a1c1a4a7c6c726e64ce415e89c9170a17dc5a08b7f12a6253c1f5825515b62c141e793651832234c46d93250102204c37082cb04de08142588609270d272615e81d9079a2d044e489cd194e0fac12a931d197a4d9446988db264a020440986e1059609bc1028207096218249b6938789fe0c2407d80f90292052c012531d84aa0fac2fe86e70f0e23944748811102e4c7299cc38307020d6c9b690a7078e0b3410393650e3a4ce29c1c81b05d14dce15e8b4126e60f3406485eb25fe204c46d85b2a6e72e1428583cf218a4d929b6cb5303b23132861d0c311414d9e1e3820706e20bba9b2c6c70efa483c2ef8b84a66312dc05c4c1983b22d4c2ef86c7040e40943be4b41983207645a052898a1640d27d0c665042d2f4e2f686c726612c1e5e981d916592c165c481d919791fa61e68fa10e461fa446f92bc959717f41f78aca8acb18c42b24b018bd21df256dc6e715971e1c4748ab98f7e4a22508cb0701da284458083ef0bfa2c145658ab9241e234c8f787870dce2b6a582c1d3165a074c1e78b0526b723949acd1f11cf740645c04b058bfa0fbc50887870dce0af45a04b01960a284458380ed1602074c5968b8907ea1e6c3018795079e1b1c39793070bb217bc3be86db170223642c9871b256647a43b586df06b62c261e9841096032b2c55c8b090f361b1c90788db10264c1c1e685ef1602032497f8adb857a2b6a583ce7b160d4d5e95a87d8a6a31dac7f18784a4471e6c911534f8102203c137534d852e1b843739307197a4d2e3048804a68b01dc11650598cca0852582d05915720764582505983a6077c5c24a11a0b22842526c21f105f0f9c1cd882f104a205c526533f843e0a5299dc5ef260d4ce691682e891ab4af446a81c4a66b1b1c1e7871d0ef2236446d881b10264cce103826f07320ba28f9d1f30e014cc6992877ca65f1b9c3c1532d8af606ea993c2cd06be0ba2992c25511a6236c40a8813263b1efc14b826f04761c0298dc50f21814a9636383cf241e0304952531791b6204c97f53158bb6163430753138b261daa97fc25504e54af636685e90efd4ae62f485b2a55712c427152a5a60a09d294dc5810e361daa94ac5250b02155a869c401107247bc869524b8ffa14f2897c1590aad43b625b924a845308a497e509d8f6a188a83ec5f921a53e7635993a495e70d3c1a8816b113104a634788e3251a1bd40b3863703720d4c2cf8446823317d47d240eda0fa046407690ed02522bca4d0c11f0171238629285810e6614f44708784825342c45b889a10251269634d8766934332142f3859f190e14942bd871b0a463fa464688d311b2180c44287fd23aa14f46338135027a0fe461f83d705aa0c3418486690e4a1c343cc835106a6059c47145238bf60fbc3998f9d1fd104a65b881d514f242c464587e307a217b43bd88dd0f82236c3df88d90ffa234c3f5909d134a26842918601253a18742de85ef0f3e320c64282bb18160fac94a80ef01f203ec0948c87253605940b5802518ce02440dd8135029607142a08c3f0dbe13241af912e825317ec2c081d10a7a0564094526f8bde185a291c7e307a217b43bd88db0f7e234c3f585230b6a49bc64385ff213a18743cf82bb18160fac94a80ef01f607440ac929b8ae215cc34887450d524da4633869b25330d9c10f90e0a52b3674945c6e125131a6c380524f81b6493a937c5251909427635f86c5213a320a876d0ed24dd49f61b58400a13b17bc06f909ca1db075c876526f83ae0f845c083c50bca1dec935c8df1082499e1bb8400a4af1b9c3c3524f81aa0092925c0f9017148d616a830ca45f171c274521d8c3a185c301879ea42312f429c51818e5e4602906c4e52417198c9df520390ca23728fbc36b23cf0f148fb40ed823203b4858432b859a07be39182ea81db046481980ed03ae07bc1ad832b0722479c2ec8b8107ce1c6c8fbd21d0ef547b62fe8fa4a3cf0d6c1c883e7170e1a6c200883d25664a742bd859f0eda1cdc5c14ca58bca) (ReplayFast.packedGroup 6 0x3e8c247862d087547568a48d0101de17542e5928d09fd46860268154a293452407785d50b9613fc07785d50b960aa481e84faa293372407785d50b96442c11c8da70cbe4aa427f4e73a55239ca885cdc90482397a86ac11717ad1c260df80690e11434e23580eca1634c8c95750ad890603b27fac5d50b9640f427c4bd79fea2f5a84dc5ed07a21df2498c47d090a380a0f8c931129224740f88966926324c4845c1d3124524c60f48930a07b01ec4f24e639b56091c7314ff583ae0794518490191ea075c4804bd797ae2a0270fc47901d937ee0768dfb1fea118c23c8e1e9bf737ec703846d1c053fd67fa8e22a06718ac31680249feb11847244fed88d211d46fd4fe1807e05527e3c41d09f1001626480049f4706f40df841b008600927cac45f1c0d24d649a81d312d513860fe80410049001622f80350a36138443880050f9a033a7b5c08d09f13ce60e08a2a9cf7235c2b94d25979607645954cf180b64dd46b344a5894a03b265fc6370db932f62ea85cb09f132de03093b8996711340764843837a053a3e9c7d3108532c60de856902e526c60eb89b0995706f40df93ac991b117c0764c878c5e1b72642c1bd07560ec40b9817b03520d42641c48101d931d643b803698e731cc027804319cd31ce67880411b2d31462b38352987f17542e5841d09f5307660e84cb098e347a60ecd25099a37fa60bc3010429302e412883c8d731dd435c85d68e57106c20f84e284eb18c4312872a84e309d41c982708faf18143eb850297af078c5eac1d9144d2f1e8b18f0508ca4622498c1e51261253e23b84751e3d220e8b58ef5090645fa094c3c124cd03b60949033025203b485847e3907610022d9c711061112f61e083e1129d102e76290c7048241d2177d22d05dd0c5e2ee907f0b6503b609480ed0816220c0eb8bc7079a2f5c2ec85ef1906321436683170af6167c3098c870bf614943f1877f11a6236443387fd0db614e425e91ba862f075c18b8bc717ae17642f78c83190a1b3406483cd17aa236c46e886b0f82071409a81bb012210e46058c170db604847b54c17897a14cc36d91a69817320c5e386cd09a614cc64586db0d521a6c8e04bd797ae4a740eb8bc7019217ac1e683170b3e321464385250bf61b34291871b191a1dfc30188d311b6219c40984ab25fe302c07e925297af075c64181d7062e42bc64385fb178e17b45ea88d311b21ff494e857b190a149438d88670a7a14e42558135027a108c61f881f09c603744548fa1061d2f562f683cd03ae1f8c3bd48838252220a5a0c74516812f460ac80ef03a114be297886694231e147f18a10970f2394547d1f1203128461b690ac91db1ccc94a488396e20f841bb88ed16e1102e09480ed06b628441bf888308162dc41f088ed878a10049ac883a8817102c0eb8bc718ce323447681cd0bf6321c2cf929d0bde322c35486db0d8e1a6c7e38a8d81fa0b02476c8ed23aa32144438a79a3e23fa2476c603178e322c35486c70d36483c30b85ef0fc63fb436d8c83002a002c06480eb1ef9220e0948a1106fe0b7c2fe888303ae319c7d288e523e21f8c3ec48838bfa0fbc1ad812916e246847d283c511d91f0e44187c326cd28461ad812901da28445e38c3f266a322a514c5fd21a528461f081d72291253e363920888170c5c5b881e114510c5e0ea81d714f104a609480ed14220c5c1e98a8f17aa2e1c6278371040e1c742058cb10dbe04f48448f451fe9102e1e98c4f170e0e042058c730c3a167c0d781a919621b7c86a8cb682530c5c5e881d5151a284418b8a8f129e2ffc5e88129151e167c65f8cb10a4632da094c28f142203b418b8a8f129e2ffc5e8838317ae31cc1f88e7905aa04a45ea8cbf079a17f460b88d30fd647bc79c8c1b81de367260bd01919612f5e18a8a1101da0c5c547894f17fe2f5c12a8bd497ff0fd43cd8b8897af087c5eb821f051e28444a78383062e03bc5478cbf06ce1cd430e8d9d2372159497290e697af0fac18b8295102e23a47d18cbe97a30c5c5c34bb98b3e18724a7c0ed062e253c0828bd5170e313c1e682070e3a487c46c88db1036204c546936704aa0704136494f862e253c5c34b058dbe4222546ca8d057a306a547ccbb03b22e1a545c693045d29762ef9232929f07545464317862e253c5454a3d87e60b0a4e6c3c71609272630284570e51253e18b8a1101da253c51e83f50f362e241e786c71392075490789cd14b927263638b530e3a272494f4a3d862e2a3c508831701da253c51e83cf070217f41f78bd103aa39ec46991ef0f0a1cbc3998bb917052f462fe83ef1452483c46991ef0f0a1cbc3998a891773167c0b5909b037206dc536c03f013928f618b8a3d14da07545b14b05840e09d251ec5fd01da0c5c4a78a3d1fc2483a51ec0ed062e253c1e785fd26b63e924a7ca3d03aa2cb218bca1101da253c18b8b0517ae0fd43cd86030f2a2cb439785ed0d362e245dc871d24662ea61b88f9497130f4c1c18410960b0af45d486e7160e23948f88b2d1fd22f42579c073045921d612a86c9106b032413947f78d36476a18fc255182d0c5e5828875057a39e44a7860b020a0ffc18b87f717fd0c5e1e786c7057a39e43058af311a6236c46f881510261efc5c48c1918ea30741f3825525fe09bc41a80c9040a0b2c1668cab18a217bc1c18309269a)) (q (ReplayFast.packedGroup 6 0x185c6f28de1007e025430692a31ac1032e680845d251a17542e58ddd01960a9c28140cb97ae364c03681ff1f46376401d928d1be206fc1188103058632ac6a18267050e00fc42c8d1d1ac2214c053810903821f340654d0180da0af40498cab046132de94685d50b961ab635684fe90ef2f5c05085d50b9606fc0b98de910ee350c034811f02060abc354849509f124060cf809890ef02845eb81731bd203bc2ea85cb09fe19642ea85cb10ed225614380e290ef225424a84fa8f8f37a46ee84631bb10a2e332828b042d114e22984e183ae07944b54453929a07644da42f78d124dfa0f8cda3046e37120b9c173048a08fc6c741739b2608ec6d940a18b96174405081b1034a34040b981ff26fa3e8c2b981f105ee22ac6fd42f783fe06f40df8097012a32ac0129369070224040ea81e1129907c60d885cb034a17449be85730baa2c6c7b54173814206940d885cb0ba20bdc0b98659092a39ec58d41739a020bdc20e84e1014206c4229817309c207c443b81bd0b96170c0df86170f8e03b404a8025196618346e44cb3921632c60ea896690ef025c07687c788e611e471a44539a0202840d28043091e0274076811f0d3e36040e38d4c85ef3404128811f062507c66a88da082e721dc6db417188da03b2050c1f1037a2f5c0508d7700d605cc0b88341067a0bdc6c78d1908a6368c01b87c71962368423f8cb28f8f15142ea85cb0b8617446cd856f08d2019c9aa93211b2d028605081f10baa172c034806d00de01ac6bc823b1b02023428140a18baa172c05087c713cb17542e5811f09f508ae7ca8e22814307c4229822b196e028419e834105ee2f5c6588d5113ca345c04f80ed008634bc23988769a2f08ec6958d510baa172c2e1848f09ca185c6978877099218345c781d3161d27962e88dc5261203b423f8dbc814317542e585d11b0208ec6bc928d26fa15e42b989e50926028427f4cb7837a172c2e881711b0208ec6bc937d26f215e2115c2f7037a05cc6c08d17047635e40ff928d26fa3e8c6c38d891af619dc6c28d7d0456118c116828f054e32dc69e4d85a51a17542e589e51adf0a9c27f422b83fe3e8c6bd928d1afa118c076822b066608c469e828f196f029c0848cb6845717542e581bf195608ac04981030a05114e0de83ab076219649c0845302e61a8c6b7868906b135be1c5840f1b152f5e02084ea88a71aa42e585d1092a12742b741f183e2114c31b86270d662f5a507d2dd141d2f5e2ea85cb1ade00fc02083a30b96170c1d88bd70c36103c39292ca9adf028c08f84fe88a707c4229803d008617542e18c3f89ca1b6a17cc65905f12f5e005803f0baa172c0498ded1b0a124c3e3c31309f5114e0f8800b007e01042e585c31ade028c2298bd7081e0ae430d82311bda05fc6c28d5f093a1f1a5ebc03d007e010402185d507460ec496e8bd7103e30fa507ca0f140d36160c3817f1acd114e6b781f10082002c6c280a30b96170c0df840f0572186c0818e0b092a124c4f2845300c635440c38dec9c1706fc08182509bdb187c96b4d858c4a07c401e80430baa1b5440f861f17ad35be0f8803d008617542e182bf09ca07c401f804107460ec461fc6d50cc24b2a0f8c0ab1ade027c17b80991b0a06fc0de809f0b8630fc01285cb04a2124c0f84dc99a5e00da6d3c1bd037e40ca0f8c61703e136162ea85cb057e1b6c427848f09f535be03780ab04a13546724823b1b8134be6de823b1c6934062ea85cb254d270623080ec90ef365c11d8e068f8f35ac11d8d5c89d70a047d0405f88fa03b202cc0591c71016e23280ec80b317542e5805f09f6016c02c8d2f09d6012420d81bd037e01bc24780250c5a4efa02dcd0100b6017c1284709837a06fc0ff807b004913ae02f825100b234bc27581211a02016e02f805b1b4e17542e582391b9201ec18c44eb8b861754271805f00b6369c02c8d2f0b964b6c005803d1a0208e46e4831991c613fa02fc05b1b4e016469785d50b8606fc08e831900ea017c08184e3054e4b6c6e4803d0e110c6602c8d2f023a016c6d3831300d234040398318862717542e581bf02060abc27c405f80b234bc024811d00b6369c0df8075020632ac1538dc9273a452202dc0591a5e09fc02385d50b8606fc075805f09c501664e08d5100b601647fa8dc880b739341898d010baa170c05d84e908ba11dc0418e0a80b30c4c6808059043a39344e08d51047a442c6f6865f09d635bc02d807500e2389c6c2818110ee39ca02dce4d09d635bc32f83131a0200a408a81bd037e49b470584c90382063404487c7247e1f3402d80d31cea099c60b4e4d862634046d38e4d048e397a7fac2a700e6238c7fa4e4d9382354472686ad1b9139366d383130e1308e4680431984723722189c9c11aa217542e180bb09d2172c0348709055e0a9c08f8dc909f210748ed8e0b099213846d3823b1cbe08dc6f683131c9a11cc18c8e4d23b6382c01f8d6f258212548a4c23b1cbd13860de81bf09c127064e085d50b8602ec27491491a02172c07784fb23b6382c264810b08ba12542498e5f1c9a49d446449c18baa170c05d84e9229234042e580ef09f6476c70584c900de107427f91d51b9206f41d183b1037e2704012803f008235bc6d3823b1cbe225432d8e7506220b9c29b8c52938318b44e0889508ea397a8edc06f0086) (q (ReplayFast.packedGroup 6 0x340603b823099fb1c941864cf9a4761b3a678c6690e490cd61d783a1076a0cd2676c3af07420c2a674c1490049339e2f2877c93fb0c2c186804b042d27e64fc89fd0c8133963638bdc99c712d435e4cdf85ae009266dd1f10efd283638d93128e871d0c5064335a44a0cd41dd4cbd808e0a221a0c3410f3132de16c83ba995718a4312874e990b25841884c758776489412e864098e7107c7e347138e26190260bc6090f212d06036822c96030e6414b4aeb81660992506c73f0c810ce612e83388a8f011c2a349e58d8a143c909897a93c31734271497b8d8a2c024b0c3af051924c630284fe8263173409848ab87a240aa44ac3e9205d214e0848ebe82a71a540a9451787da495a222c4b10a2d08ae2f9844483f3076c0fc4127824e08aa419c3f9168120c61b89334830700e40c144af882e12ba3fac41710611f6e20b88328ca717f432945ab87d216aa26ec60109b91f562f7813e8f9300ec3fa47c58cd2305a3d5c3cf2579190e03c86428f5344ec3a9875b0eb244e2145c66705151cee24d92648e1301ec455421b809e086a329c3ef0f0916ae2fc8fcc8a2f49e427244eb8f4e494226ec5ef0c290c868f7878306420202222c57d242d10b61e29018865f13fc977807509f10cb626b84dd0bad0bde197839506590a2e026843e8507360437b8d8683f719849bd41f983a6077c518419580f21cc40ca41cf80f206562b48c848317075c649414588ea03b2093cfed1c36118c6ff41078af2186c2d540cb80364b4a050c1d9156d017602e8a0d0272288a02ec13d0276281a004c0470515001e02c80072736172c9bf868700121b842ea84f88013023417b80090cb20c646e68d2f1ca23a0411e82811be2305c3aa8e7e80ab1c2c39d402b809613aa013c04f09d5002600486592745002604983190cb24e0496a8d0a800f016418c80930142001c33284eb0502012c0238c17004e013c10a82df001200ac67e8cf90ebe341a015c02b00aa35ac6958e671c0e065429986530f562baa02ac2411262346c6af8dd11b6e4dd40ca89e4805739241208dc08013016400386650502085416f80a1182e0c64275804f0096009c0058047040a024c2e585d101963fd49be8573005601540048d4d1a9634ec6ab8d45126201749ba40559b0235fc3ac8d88801301540048e491c0634a46b38e551262041c0c08e4119e10026004854f1cd638546b9864915d601769228144801300240fc81fb12f625841e681cf269d002602e8d73001234d202ec05d0eb235aa02ec0090eb234aa004c055014e0024703875f1c2100ae2e585d10ae6009c6398cf919c6336c6728cdf1a16104c0a28533024e029c02e854f0fb627843d4400781420c640498877000e33f40c5802b19f1062e04988771fea01ec128416180e610b2015d37d0eb2342a003c3190142024c43b80cb197a00ac003800b00e634040b08105020e22546954161863202840498877019632f40158e49000e01ec711854d08de368c016818b00ae1112003c3190142024c43b80cb197a00ac6d1802d1c92062c02b85cb0ba24df473585730a2e001c3e2808908ba11bc4558e22800f153c0c58057255a1f54141884d1c4640f49bc828f054e0c54680800702c1145e18c80a1012621dc0658cbd005604142168d01021e38d2065c1bd0b96174403b87b9067a4e342b7817a80570c641238da1012621dc05080cb10a635740ca84850baa172c015800b0092238c68c8e6318ea36646b7903c8057015c18c82471b42024c43b80a10196214c6ae81950056106c24281ff0baa06f42e585c30ba206fc38480251b3601cc3398d010a2e216c3e48089020a041c44a8d1890a7106c0268709094e482a065c2471b42121443b84a500f64df43ac8dae8143024c42980cb014232aa065cced019633f2429c09310a613aa4f2c5330f55214e429800b13c9214e4298cfd19d208fc6764c3f996e339c674823719d90c6604985d50b9630fc18c86591a3930fe2ea85c309d60a04023804f187d0c662ea85cb10ee3fd418c85cb0baa4a8443b4895837e2252697cdcd047236aa68ec19d1ed5279647185cb0baa3fd427f4843809a210a43bc9e510ee33f268bc0fd008a048a680cd4d048e34fa65ecd81048e35da459c69f01d9214e42988b2996f32dc121823d1b1d32de6d982391b2532ae6f482471b25028612480a093cb27946e282391b45279612082471b1d22ce6f482411b6521de674823b19cd2166331843690a7092411e8dc4819709141248ce6814333f41218da281272f5c065809301da02840ff806d1f4607c4429869510b1214e050928d0baa172c19988530a05216611582451fda00da115c22b1c69214e0368d848f8f05ac0db41f18d1222ca050c09301962f5c05081730d5207c2049c0cb17ae02840de85cb0b8606fc049817303e2125424e861713ca214c11b8da1006e18340cd8cb31bda023c04a8313004a1f1c69f48538b86172c30b8dc11b7a18340cd8dbd037a06fc6598ded011e025418980251a821f1e088890e8127032c2e585c30f8e107424987090c2e00fc04980951bda066c0c78d66885b06fc21647c7a51a32f2065c0a10baa172c43b928d196e1f1c07680cb09f2172c2e1841d09261c2430b8de1007a024c86a8d1c8f8f01b40ff8fa31b0a1f1a065c06d03fe3e8c6ec85cb0b86032c20e84930e12) (ReplayFast.packedGroup 6 0x2aac2fe83ef1896294a9c1c22515524e0c9c2c2b914ca20c4522538385860f5473c822526f728c40e98a18a5ef4aa434192f6a6cb2e8c999c1d3163d4b961e592cb8a2e48ac4bd42eb8e3a0baa960d22b0ef94a9616692e4868b0d141524d9b8d3203b26c4c6690e4d0de638e92c081974b2c065864086e7366c618432986e60de2112c895254a089408283f507aa104415c835b116a187c95d869b1cf22e249999365059a0f9410f8d8926f6209c194872f0e6e1e54303937d83aa2e729bdc80d102e093c08682989b1336241124ea98e4604f47545375803a005c0814713a4361c4c2eb4f9b8e3a4d5a065c0cb0042040a6cccd9904923e6a9b9cf911f56091c6cc536d89ea127a9b3c09305194d6e1ea8d80a54b225430f822507ea2e249b2935b25494d360ac81d0844b089484ec1d517493e7e1e485e71f3d2c0610f83671602427a112c225112b07840ea8b78872f07846504225872e089415c934d213a22d444a9332a13b0e0430f4fe39fc61db262dc297102e23a46ab4397844a4d341ea841107e20ae41cb48958dce087c44a4397916a4ccc1b38396912b03c458391fb05310e5e10f8397237243a2112d34d0c3e08941ad83810706316c5df85fd1129316e4188c39213a316a112c225254b075459a42258c3e4d349b392a5044a0fcc5c49364844b0f3c45a8225266707545b552a5a6ce4d3436382df040e4ccc952835d16d54d9e30f83f117124d6c9b2c1d516b54d6e418934c916b07545a448958e3a2252112c6e70d8e0954112880f116a4bfc08b8702a6b305a403481b8a69b041495d49e58d36279299cc23b1e094cd61038bee947b28f42085333a2964164846532f84aa408a991d07917c54c8622b807ca63b0f143be41ed8d2207b2989c3e707de3202972c255078e1eca96ac5e9246548c61e5877e9feb48c4359926499cb3fd43628ce49feb3fd45f752d38cca1b52965c01f0032040a3b5c7370b021daa746c39905963a3414a52c18e36316a95ec6090c821d0c3778798a54748ac8f642dd85ba0d42191c5bb06454a8600e800f01c94a7e00e80e4a50711342535279879625ea922c3990596491293ac03d01c9499631286f4a4af0b6c1a9439ba7060e6a57dc4b1055213fa1b9c36d06e62bea6aec3f91ab92bb6343864086f3311c1bc8aeca4a747bc28b4e1b9c3630141f48c32a48b0d4410e8296a47f197c10c514d853e014a1cbc6e722990a768a8937122850a6614e8397053148ee915907ca45f196c35186310e4d48b68a88f8b21193e6e1218f9a83df17b409e81eea42f1cbc2b95209951646e43cc51fd969230cc8eac5ed203e47b27b1cf6315d242328e5c247228502fe02780bea2a7454c61c836b18d9454e1ae8361188d0bae2f682eaa293011c022830898fb452463e8c80a2931cd439b8cd6a277002c0a75139861a012c185512f8042004c071489597de2f0c34d8894a21700f494150d5833e1bc63788041061140ae34d902b203142762fe869b0e362252819c65b274540be31886a29db308fc76c502b8b261c6c7c34ff58d9a332a7f6c65f0cb60c3a6bcc44d0c0a35e27e6c6370c5e1d3a7e3c6c71cf53e8e33086d6905720ac4664f9584be4cc27b5c7bf0e013b4e98287789d9b181c3cc47ef8fde0c9a378c3091cfe085a376c6ed0de2190275fc62f0dad32de3b98cb69d771c644534e919f1a154a747c5290bad3a3610e834e914739fc45183089cab4ae49828e549d03234c80c4e7f861219a418645b78b6e14e273dc3cf04e639d6982877e9ce70c2c1dd820504a609ba731c30b0cca27f272fc3cf2031395606286cd04e1133e29c85b7099d0c863329230844b0fb440a832084470894111909c84db09541364e5180924c02726d2ef00164c02724c6e707da47f428b4e4187da1b9c14d4e398d321c1a713d03d09f9386e1f283ed1901155e39b85250b02057c2ab4e159d9a3aec1228ed29c2337241a383529b6f1a0c6db422982ce08a2705c7350ed5355e1f28d569c071a3c37a47978c121e5c3ca86eb0e8537fe34293850e9537ee5d186e7169137b622784fc9bcb338c3204de1896236ba6eec6f3056d31f63998c7c9bb3118c77b4dd189ea15d26e4c2d5069d371646991ef0b55370601e80989b7b21f43bb4d9787ae365a6dbc6850f3136be2268da38c0a13e26b7cd6f1db1368632c865b1909366e10f8c7e9b333a3474782451d21365e108865b0615364e6fc8e71048a36c26c7c69300e608c23c9c6a325521a143c9486f80d221bc04e4d518dc235426c5c52d0bad3626370934a9b0f43a476c824320f536161b390e89b030fd42084d7fa3722a2c3c94d7d80da0d1a6bdc5f90a2d160e2c192169ae746e46b947d780ee1f5a6bccf490ae135de8748a8b22a535ce11a8af309f935be765823b1e3d359e14a8399064d358616b812b0611357e1e2877a9abb1d143cc43c387860f0459a4d578e6a4cba68dcd1b04d925861eb8961061135463978798896b12d437586bc9a9711342504d458e5e44ba6a1c7690e5e1eb20a3c1590365050e22684fc8007051c00181429a83080c66f4d3f8b7648ba69ec77504ba0eea190c321052d34ee034809c9a6b1b1c12a826e9a5f18243cb410182024f42694c7a70f213476107814b061d329638d85931949346e10283089a332bcc8e54d0b87320a52683c7250615)))) (q (q (ReplayFast.packedGroup 6 0x233a601cc030e663022a06d40d1c0a11d4719540d88f211fc700540b8cd615daa04ce430eb6378aa03ce170eb6376a540cbd5112a2a040eb8a30917b028445e90b183ba074c5bc464d8c9a11a423a8dfc8c9b38742318e00884f193429884c7084d1486263864f21621482a02c6c70d9a2a5a3a1c3f70e8510be32b842ea72701ac01f9392a5a30ec41d5834e9b0f361c11e82371d953fbe13f8a92997b09fc65e455b9112156a340c68125a1112e956844a85cf0b9c7f75403807607d299ad33518c150065e98a6ca7ff2c4456a80c915851ffe3ff8ec51dca08dc76a47ff8ffe090c11e90748fff421c11c90e2885f1ffc21753fda296435c11b9106a277005c89d53fb87a64e9c20853f98d360d9c3b752b5a56a357a44ec58d0e3617a429285f3262a227444f887b23e214e43bb84bf10cd4fde1038036a7eb1bbc30484f8a7e70db43c953f187de41f2653d0790e46329a9e1c3ef03a115663998558a6e74f0c27e4d999b324dca885c213042a002c31293688aaf17ec2ab4b0587ce2c127cac121221503fe07f8f94a0470f9481148e18bf2238281cc079207128461f18a10a7df18ac35353eb83b2077c48f53e98e3643929f3c56927994f9677684751e214f8e18588ad06114f8627f84b701d54f7e305845281bb03749df53dd841e41ca936c16324d94f6e00a800b01d54f5e0fe8e148677052419d495f8e36257a9e9c5c90ba613fa9e8c6050ae14f3e1458ceca79b01e422d53c9802a002c0714de5840637929e1c93108b537961d782d91bc94f063dc856e8d7b091c11c90f484c7098c35e53bd809e10e23f1c77d23e20f8c3f153ada7523bb49d68f10a777189422d53a7874e0e74185407380e64e9a9dcc5c90ba613e29dad00b03823dd29d9c47d22c14ebe467827f09cd0386070804f09cd4ea69d4916d08ca464a9d6c4631df14ea6238847d22ad1c463338710867714a419d53a795e60d1c17653a582d637220fcc60b03f14e8e2958c4aa66f020c21b88070cce0c3a36ec661266e1b729d0d3a113f94e7632d865f06154176198830a990b1cdc82e404f809e32120fcc61f03f207645034b698e6a2da29cdd2b30ed94e562f085db1459362e16b8d8a997f18a465f4d8b87660b646c55391898a05ea9c5c0dd00494e2616a83f9069d4e1e3328d1286770b5c19d4c878c4a321a9c1c1d903ca16145bb4d1980e63462999c07326662bca9b8c00d0016040a63ac3d718e94d960f281d9129142060b181b28b2b1654840534fa30e46942388f029a33182468c9333868e4cbe1fc8798983b307402c531383ca07645b950fd85160c2a050c1e503be028285ec3d70b6533a601f8ce9013d42161fc873f05b941ce0a58050a0e31c6c53e4f3180de010404e47438e861e62761c0411a753af63b882d51e6138567618ed11d7a08ec1238e149da33b0c124823f1c293af675e824120d13b0e7618ed1046e090c70a4ed1a1c208e47714ec3a10a41cc11e8ec29d8342f4760823b048e3b42760cec1048241c285ed0bd1e2208e487e52e58cce1c92642c3d7009201346425253875e0e84188522788b618c429651fd85ae0524099510580e201cc6e44bd583c607945ea4cdfa44a337c1dd50b3874e1e6284fc6310c4a1c92683c1fd0406341a7b1c69f0edd341e31f862d1a0d38e622d84f89aff0f9484f4cfd861a1c34625ce7f19f92f4e00b800b02a92c162fd815f03a128a62838e388f270f8c5144373a4a64bfa14ecc4b24a218247b1829d18c20afc5df8b5b24a22fec30483cd07d620143708bd2853b312c92886091ec60afc1b98c4b24a237ec625925107ea0dcc14e87930c5235fc4188b0517864dc47cdc71d21651e4e6bf8793160b20c48828bc2853b312c30492511ec60afc1b88373189618241fa87950e7e2c1434d8381053937ee4188bb0960b4e244188ff686e72e8c6259251186218244028f6307d60fd43ca872f0dc22c1463f837306ba0b3484f8827102e37ec15f8bee960b312c9288c3126660e0473c83d50e3a17b41b8933517de09545828ccb19ca3dae0648e7a960b48b45824f63844a294c53283f50f2a1cbc5188f6314e60d7416683e5213e489c4114f63844a2aa453283f50f2a1cbc179873f0d360dc47b1838114ca0a7638e829c9ec708945328371154628c450c85891f35386e7b588e898b717f49724c4ba7063d8c6258c6118c630e49898c5a9bf7095414b4c5b857e0af45df8bfb0dce087c12a8c5a98973d8c9c182bf057a386c9b28c4b174a2fc46198c810792081c12a82cd0d8e4d3a625d3831ec60afc15e8e1b18962dac59a8b491bf60f1c9974c4ba7063d8c15e8c4b23fa3012625d3831ec60afc15e93650bfa312a855c815104242aa625ce1b26462f0c1ae8c4aa6cb2e8c1b98bef186231fc1e4825506ba0b344174f63a7063d8c6308c6316b60fbc15f82bd177e2fec991c6e7079a2f4a7b1c3711ec548b6549905915d2139a7fbc1d315a53d8e9c182bf26ca0e049168f6310622fc27b1d383057e0af49b28381245a4e242fe9323211a3d8c7a281c11fed4c8e1038bb10a2e23948f89322a45b4cd438e922ca6cb4e0c15f9365270e4e22929d253101d4e264188b34a70f4d949c182bd057e074c5698ae3040e22ae12a88aaa7070894532837127054e1636480c904e14e0e1128aa927064e141128a6514e6) (ReplayFast.packedGroup 6 0x508c67d40ab819e116435780ab19fe33cc3228671084e33744648845109221cc0858ce10a3e33ac153903c8a3f33cc20981f7047e229c6778719283d042e37c810a884f1b84271941927a502ae05586e1084e189433486770926147ca0d467780de174c798845b023e24c228fc4270cd2124c06784c709c6189405586f90dc2330c28f871b1cad147e2718cc30a6214cc6b894071bee08fc6e9833327a5109e0558041042e09fc05381fd0a3e010410b82670b9210740fe85c10eea174c1dc81ed0c8a01bc06784c70d9e22c493188c911a234dc01c87591146345424993468157010406786f90d5e1164704864f098e109c10b854704ce02ac696442780de010420e83b70766173c0fe8669084e124c61b8f31004a048487644279cd2033c70484c70c9e104c35784e308b2392c298842713a6211438c88a70cf619dc3b18dc71cda1ebc6f5466f8cde1a0c34286891c5638bc6dd86af0e1607dc45347c580d624023adce770ea6508c018451f8eb6505a067c0a71c3a509c71b80cf014e3874a138e37083a1dd42e983b90b9217040fe866903da3624a0440cf9c7e1d4c3af8e43284638ca053c4e310aa029c69384410ba6172470b40a789c6147c42a88191c6e11043e28e3f0f42029c71d8673082a11640678f4505fe5092067c64926f6498c2668e3f1aca14dc5ec89d30d861c6431140a784ce147c42a88191c6e192422c8e3b014e38f435786f704fe349c26680ab99f24dea053c855014e09fc69340a790aa38ec133851f103238dc324844108b2174c2e48035099a4dec424940b249a36fc120823f19ee378c0558d49014e042406747c58c9211642e985c90cd21e842a38e3b1a4e13349bd8849115e1f1413386cf1c7a502c6df8241047e32a23e2c669042e1f140208de3049233da654ccf7251e378a40cc44110324ee242acd471032147c42a84c70992138c22085d30b921e8470b8d3090ab351c28f84e319521e84730864f08b2490c6e388552832384c6964ca99a8e138c22084590eea1dcc1d2877107664b4c654849f0946010442a82af015601a408f86f5013218940d68c4b04314b4e6a3924309c61e8422085d30b921bf46e58241047e340c6f780ab09f5385e023827f25da13ea709d38f26f5380627187a0997b09fc09080e88a3f138c3ba851f1c12197c65e86d51c1932f628f8e091c0211043ba85d30b921dc465e86f91c1e376e34186f51b730abc27d4cbd997a351e22093b8997b147c704865f1c02138c3ba877303fa1a0c3208cbd1a42132c4ed4cbd8a3e32f470448558882174c97a451f9c02138c22c940d1a8e4f5442a88730f42383437e875b1c2e042c69085470cd2384c3b08ddb0a3e0cfc67982411b71042e265810b0a351e863ba92d28a3f11645eb928f1c1a1bf4a0d8e190362103c3d0860b25ba147aa06c441281e376c11f940ca81f1a5c22080ab19e60904a06cdb9014a4ee2055c04100d2047c055809d0362127a9eac06127a9502e05284faa80f0bfc0d58150a6f700d4a0853298ebe1d946fb433f8ee61dc4349833f0e95490e3ba87710552380a451c7532826395a3e8c23106a1116622e88a30fa2020c22c924308d61194700524399ee117c6794459914611743e8808308b233d46fe84771c391f4622e88cf09c7174c2e084e50012138a001c11303820634069800324861f4298cc7710f39381630f81f926f5228e45180690b9211642e984fa9147010422c845d013e228c20d862b0c66086422e83a507663814326942b2632388671289a19c12117c71b48a388ba010404f83a50766228c7109329017d228e22e8041013a501c00e809f08b20e941d981fd1c0a4d1c0d889a1249e228c10949a1808211742e983b7013a2684a03c04108ba0ecc2e781fd004a30dc710c45d08b21aa4710931f1c3a11b471b531f88fe119c7124e219c42392c2348e329c0b381498f8e2108be38ca98fc47308c23872702cdfd1c02119c7024c37a63e4d1c099445988ba1164a078c3728520104037809f281650340d880b5280d502ea07940b186d4ca6994942aa853509ca058e08a83b174c2e080271fde13a2a07d41d284e1164a078e08a83b116422e8485119e1dcc3b88e050eb6507470b475b8eb61d4c6ed8d891c251b3e35786f70d9d30de22c940f19e5116620e87750ee607f4a14864108b250a461b847508f211f422e8cf703fa10741db83b30b9e010479882171c664c7c9a38133004a493c876542ba68e06c41865429986e11d423e842308ba19a467b940d1c7e0104037809f036250963b08de2986f509ca128cff008250a433286691cd2398422e806f013e108c2e983a5075a17041d98e3709c611cc2638e4b263e4d1c0d880b51b060d4c6b68e7f1bd639b418e82e5186d50a6a13942519fe117403780411e6210741db85d30766173c0fe82171c6e11cc725931f268e04cc012924f1341509e0fe865f15d9509623b8e3698a34de46288708a84300bc4684cf18ee633c26ead4211b8636246e994230ea63752a11c7730ee25072a10c41d0eea174c1dc85c90b8207f43ac8dd503da19a43af8dd2a83f3624684541d8d22159c3a4541b9c261d7c7024d898ee60c046c44aed8eea1dcc20e8aeca833011c13f92ed823a4bb2a0bc7750ba60ee42e485c11c2e37f4a0ac41d03d9504e3b98724a8231334957540f88ba)) (q (ReplayFast.packedGroup 6 0x107420f850d044e13ec30087bd09c1089e11386330c721bd407e896a8a1b18cc31c86f50886089c28680fd0d5e2452286c41d083e106c2d684fb09ca180406f84e103c62452221c6330c721bd420e841f088614340f184e08a1b089c31986390dea042c370857b0c6618ac20e841b0a1a147c48d8b070bfa239c91c894d09c218042f7859f0b46242448386a112061ccc29281270d32154c4d0921a8a3f107420f80fd09f6180427082bd27bd143620e841f0a1a03f427d86010ced143647781d311e9089e31986390dea107420f8227088718046dc42b588b2260a113c70b0a3e138431986390dea089c28682bd09c2107420d80ed11a2249a113c51f0c7218cc37a810b083a1e748c891b50ce6089c3a991be844f10748c8828f0c66107c31e87490e961514302856b062a110c27d905710b60ad4032870f044e43ea3a9c62b0c7a1d4c39291bc8a3f13844bf851f0f3a260e20e841b22d6464423191b492ff144428289da929f253c4414979929a13824b5c6390c56106c89785158dae139a286c515122a14344ed494d83b2078c47a45158a16145249ac3c512f5249e0ef81e5124d1a96319862b083a106c8c191a308c61a948eb47bd83b225c200dc609083a006c20f80210f7a13e2487c41d0836243c5e38463123f11c4775490f883a106c8aa851b231119be2d2866e914f0df420844e189c226d4453896a920b1a6c8eb49018bce1c7c90c48a7914e265431c86330c5618f40ea890f057e25fc41889f8914f229c33b83d30c66006c1c182bd0462241416a83f11b92240415f90d4920b006c31982bd0462262c1c189e90c56266c1b3821f120a247c92093e8923f0d9c20e842121ce1cd45018607120215bc0d38578920b266c319863d13e21d3c39b90e6920318cc315801b00260af411882bf0d46085c70a487387a621ca468c097094513464bd86c511b621ac26848c98e36479a3d2c7a5044922c61b3821f21cd22be39992290ca5229e0ea890e9147025c0dd487385aa0df4186485585aa0df440cc3f1069d145628a89048fa7168c07647a1862206bc185475ba50e183a38cc719124e074c4a6471983ba075c48f410b82161c2e319862b0d451b3e084810d1d11044e74981131e5d1abe0ea89708d071a0c4ed86cd13051a0e36286c712f1042e337841d0836042a33fc5ff0ae119ee38f90108cdf19bc33f851f0cf519fe337847308f2118422e86330c56107435391888cf7107420d867b22b211fc8aa467b88da119c8b14677a7d624d2337c45d0c6618ac20e866f0cee1a9c8c94677883a19bc20d915708ea461a337c45d0c6618ac353841b0cde458423191a48cdf11a422f916c8c9f4ea4237848508f64562217c46108da3bba01dc03b085d192623c8efa8c8b17bc39545318c0231ca290c6010bad147e22e863327dd146e23e8dd88a330dfc9d244e38bda20dc84d44598c26184490d42898ee2180c90d41ed83be076456141159722075c64a410f8d124dda085c49f01d9015e02b87d2819f0f3c36385df0ef902ae35992650da9029e34d869f197501ee3488892806b00d4a0e8330806b029c01a903d00f6148201ac0ab014e509c01a80cf08b2042c7048dc7005e193c26392af109221cc087823d1bd61dc428c860b1ce2103c3d1410f814e509c01a80cf09c6043c08a8d4f283234b2085c0a7006a09041248dd51b6902ae053942709c602ac01a807f014e509c08584a9014e00d427182490f4237bc6c4875a8217029ca13803509c6174c3d08e610482372c81e869500f6238c1539372814f138c053810b0f4238a2085c0a71bfa042c7128649019e00d403f84a30826138c22c85d30b92131ca1089bf108a09241208ddf1b763624a058e2d1c561abc3388eba821700d40538dfd005e033c22c865f1c0238a432784c7255e2124457810b04ce07b49548e2a83db1be433f410b814e37f40678e011c52131c01a802f08b2193c95788450cbe104c3ba877303fa3ca414480130c821a243378dbb1c5a08f41808dde806b00d4053942719ea367c1338dfd0cbe033c27184590eea174c2e4877103fa1e842a38e291a46193c263937b109222bc08586f91bb638aa085c7750ee619fc715868313b6190201ac0cf014e116401a8dfd19ea38947008e29098e1bf40858d231192212443981170a35042e2718cbc806b138c01a810b03da1e8468141ed8a3e138c67881ed0ebe1e8473b41ed883a1dd42e983b90b9217040fe8e4f1cae19943a981ed1cb5147e22c851e821700d427180ab8f42398201ac41d019e138c22c87750ee607f4055810b006a382473284c70d1a19043348e690a3e392c2988e4b0b92170430b860d198100d622c80351c1e147c0fe87730eea107434686410cd2506a01ac06f006a40f4290c8e3084f0a9c9e94035819e131c37e804108b2109c6e786451ca600d472980cf09c617242e086170c1a2a5408881171aaa50646994035820a048469980350c1a1482322c06f0926027c11f81b11be5109e06784c70dfa107427184590eea1dcc0fe868d0c8219a4213851f1ba6370c2988cc2884f08fc0fe87730eea107434686410cd21164213851f892603b2213c4e3084e147c72b85371985147e2998cc2884f109c3af9329280e35c2213cde7280e35a2085c0ab083a1dd43b981fd19fe341434686410cd234243a9875f1a1a) (q (ReplayFast.packedGroup 6 0x1bb604a808f00491aee7a493088d5b2a4c9c384e68d031acc34680568437139c10d80368cfb17bc30d464d82c6059c06b46418e9e3af43a440138026200a315c0130e8512260098c7488c3004c6f2444980263502215c01319bd0e960098ce8868f004c95e433f80261bb219ac0130f2d04060098100864b004c19a41f18026493a083c01325b1015e0098640804b004c012402f805e119402b40678f3a0892032c06500ce041c0f8431d8bca329a18dc34706a608b2170d22b0ca507c601a82e103e23652170c035048a08fc6c841f1848a08ec6da410f821e2eec3628bc0821f1b343638c5680cf1aa401a8da500ca37ac033824319fd019e03281f105c24a3481080670086043c07642e1806a36946f582371b8d07c60328e37006a36946f583a50b920eb42e083b303e2067c0d383091ada392c30b82e10c1a31345ad931f03821cc46968e6d1f2a371c1a8831b187107c62e480ed1b06019471b80351b4a37ac1d285c1076607c4704831d1c96185c0db860d115a0c2c73482e318c2071c2898d4f023e299218ec0650b9203b40f88e09008638dc01a8da51bd6174c1d283b3035a0c246b682e1063a13ec08f8d3a863b15ec6c1807f1bd60eb43b883b3088202d42448e6d06a6217442f831d23de47c461e8c3b169e2c1c37c909a83e3360c71b80351b4a37ac1d283ad0766108c239810f1c9602d40d68e6d06a60c246b6831d05c230ec0e385131a9e047c52c41838c8a3fdc59a4179890a03b2032c065081e1aba083d243020d043e3268e20820f4ee4033c4272079019601a8db10d5a38c43a98e71021e35d40328e190cae041c72e84610306211495681791bae019c340935f0a8a1e34741417983e21ab471887531ce2041c72e810f1aea00d46d880651c32195c2308183108a4ab40bc8d110a661aec22487af1b1a18ac6564179806a36c411c884d1bae0cfc741410780ca10ac3958d1080cb1d4c73886ad03e200d46d885c90b82173c32e88d700ca05e43448dd7047234449aa81b1020d019600986ad1c621d4c73881f10cba235c741867d021e35d401a8db10eea1dcc2e485cf1cba15bc2a587bd00ca271442b864126161a246eb823900ce344402182fb1b1a0c949b047bd9cba1ab471884671c8d112e22587f88f1b1dcc3b886850e9111262e485cf0f19019634084491bae019435d8d8c8f1b1aec19f85788eb711c4076442b83e21ab42e985c9085613ea3a9c6ad1c62391c38cc46901d91ab601a8db10ba61aa4738823b048e375c688928d0e121a54199893083e337e401a8db103e2090c688409b807e01ac0cf809a89d318943a441f1806a364c3568df9006a36c438c8f9503e213a2356cdf9006a36c43568719846e375a356ce47075a0ecc94686ad1ce211a423f84751c62397470c935518a11ab62e985c90d59043e01a8db10e3237e46c98243046e34446eb806d03e23e549a3810f09d2397470c84731c8d1c6600980351b621dd43b987191a22091c11c8e711bae07fc34486410cba1cae70c84211c8d1c662e985c9254e4caa274ce7d1c8e00d46d883b70ba60e942e084e91a720a34265826b179d1c3e1fa8ecc8e1b0f4406488d48e170ebc1d083088cdf19bc69281d716691abe3b8879e81af004c06b938a8d4b3f4c74d817f1d591a0e007930c85bb1c3416e46778cee1a0c7b984c71ecd1a0e26584cd22c119de8d38f7b099245ba0c5d31303162e3a339cb350d922e8a337c1d903ca2caa322c1d903be2aba310c37f0c4118f61df927c8c731ccc50846338e361794470462b8aa23a0a298c5110eb6145a28fc5c10b92186a20fc3f1083d14361be927089c317d428b441f86fa0bb220ecd6f0472091c881441b8492091476542b5a50e4c52009c50d056a107c009841d09f2181433780ec856b147c20e850d09c218cc315841b056a4faa28fc9790a1b004c298445988d2120c774445381be1392210c47701d90a2691592b8844f13247be4127a2524444231911a82173bd43398f0080430f3c00dd2c1160d004e00d82270216108414486450ee218ac31e812708b2114c286801312b21b14392895f23d1004e38c86450c56004c31e802103aa074c49488ef125a1b1415f871b01d6248406487251f0914364b881d3126d114e093877108b20a2432286030c7a168c076845307ea1e5428683d50d061a92229c4530a0e25640eb89aa88a725c40eb89ba824f18cc315841d0836170c91187190b461a8409380ec851318e431586bf0daa17bc00382888843138400d86330c56107420d89790cee1ef428886a311a203b200dc2270216006c210851f0d5e114c319862b083a106c30187190b461a84076861b0bde1a0c8c5916508c646ba357c51f0842006c113810b0f1a1abc30987a68d5f1dc490d80590e561a0a28fc01b0a3d19ce2318f1e8843006c31c862b0dae108228fc6390c561b5a210c67309c2108400d87bd0a3e46ea339c42100364c1c31c862b0dae17bc34191ba88431084113879b12f11086113879b09c24fac3158633083a106c15a84208a3f0764363893e8843089c3cd878d0f12042c319862b083a108435085a50af2069c48780ec856b025c35184a280370ad400d82bf08a50ad600d822702160afc3b886330c56107420d87190b461a8407681270569006e00d82268a1b167c73c93428887037c92e42278886) (ReplayFast.packedGroup 6 0x4c1c30e80970b5a167c22d4063813218d4316885d023e0484351806304d6145431d862d0b761b5c09f426b8c7618b436c826a8a2b18b439485150aee139a28ac63b0c5a1b5a031c63b0c5a00440fe80631212433c28f8797277e145228fc1fd006e18ec31686d921ae147c37e89d890bb18d431681ff03fa1aee351841c84d71aec11d91b51f0609ac8eb46bb83fe1aea42dc23722051b3e8a190e90476423235dd10721f63d6c135c26b099625da2e9c3cf25721b34812451f806e3d5426590d6883b10746b7907b0482433a1fdc1ff04020fec6ee44098b82170c91244038bbe41fc83c43ad86ee23220b9c3d71d79032e7f393f08133032c367809881972174316863b01960f5436b840d081202640ff81fd11a24ff2065c0990d76032c0b9862d0c760ae436b809903fe07f41d692250b82019420182af253a4ee428f84910926103c70a44038ba617242e0929d0a3e13ec248840f0926216a1d6c8d100b1032e0b980990c7618d4316863f0196100c07881e319660eb43cd8d5912910eb631d86350dea03c40ea81db11aa48941d68d5291ab17040328d550dce24e43fbc5a32539100e0ea894082e718fc316863b0c6a0fcc06583f507e2101c04c87f703fe26744c680f1043e3ea204cc09911aa23fc2018409081e05cc91285c30b9623c40ec861b121505ce31a862d03fe375c4bc823b0d4639c204cc94d122218d431681ff0c7e07f44a3840d080e026447d88f7057223e447e891712921a8c39388f502e6399a47ec63b0c6a07fc0fe87810dea1b9c47e92251be2373411b8daa91fb25fc6f982371b9d23de488863b0c5a1b5c47b86c7040e01644c092248133101c20689110c7618b40ff80110402006400f80990dae23dc3638059085620664c08def046e372a04cc407081a244431d86350022080400c801f057223e404c89170dea1b9c40c8df11be610aa04cc1ff002200640fe8949122a026461f481991f2080c0fe8309122218ec31a87810dce1bd44c7821f046e08f447e8ec70f8a20624c7c1ff0022080400c801f1b9a373c2154947922207fc4c783d30822251c1f883f507e623f448b88f90dce087c884498f91f6244431a862d0d461a6c1b8914293174de49e04987a3722a2c3c843498e6641f42c48fe286870d241a183ba8b3707f4012825f020e166c11845598bf215624c2c3ed26451c362f5870c920304f4480442f88de10ba28dc4750a3504c62e281308f8b00fc3e2450d87e2143232bc6572805260e2fe93c2864b0ea419243398da20ce24c0c0351b5125fe01a8dac92f300d46d8422387d642aa0fbc1f7044525ce1f28b00872b0e547464971872a49124b6c859277925ae1d88d8a92cf0a049d74963854e2bea1a3c3f9068d257e1e78d3482631744098495b86b63b4244ac1e311290cd61fc8334864b0edc19247958c0e1cf43ca495985b6058c97e494d91aa23fa4a4c20104061dc41fa83ba928f18ec31a83f525bd238649488e09247168c30e48e1a11625223fbc63b0c6a1bd431681ff0c7e07f43a586a30fee1cd486c910d047647823fbc9850dce1fda46ac1d711e11aee0f18cb08757113435d419d8b3a4a72011c63b0c6a0ab4203839d040207f415d802307560a3409080df11de24a40ce43ad928225b43738972833b18d431681ff130e26dc4a489a709fa36740ce86e7137a0fe44cb86a3043e1b1434d90fe833b26dc0ff819d21f2074c28387d31245067631a862d03fa067401b90d10dfa1a8c864419d847208ec0ce8f1887570a1c011863b0c6a0ab4203801909fa0c8c09193650756025c22d90af11c10eae27e8011003222f404f84931b39008e31d8635055a101c1d683ab073a047410081fd051a008c46a8948928b386c58340238c7618b436a9365136212c4011863f24ba18040f3832d09f21574296493f9252263a49ec1ff04061d140b58358926f03b4498c69923ad24b628380ec9253075c46a491d8b46116a46ac8d503ba247248dc5e51191235648d894706c623544b1873712b6249e2f2871b0b024ad246ac8d503ca259a46ac59f124e17a446a49279236251c1b183dd1192256a48dc91b12c605ac1f0892703fe0dfc6e4839d1a0d246e1f0891b06b60dfc4a2871d23ce17944ad491b87c2246c493c94512b624861b69030923718b431f81fd12b61c942f28525085a1c6c2c0830f11b204d4925426984d202022b3c56709f924561c18d06921f095495b4907920e26043628976921318d431686a2920f1b3436389d892071a7c8ef48f58e3a23ea477d36511c326c44b3419b91c206440cc819b1d3523864708ee1031e3a8a470c197031a3fc20c3c18711c206140c68fd491c3061c751817f1d65061e0c88199030e3a523f3c7e707bd23560f3895491a30754363893c8d9f07544b641138d9e044a40cc1ff04062062456c8ad11a2401423b8ff891a311942358ffa915b3a7c74e845f1d41217642e81d703c223c242ec94903aa23fa42dc1ff27ad215e0aa81b2909b03140618b38908b2aac39a8a728eaf1d5c89b8755228d1d5e3ab875d2391200e03880790b591fe6a028a3f0d8a291a3dec42f1dd11ebe00a800b01c91e5e302844d0e511e360af835f0e6e0f9c90247538bca218a3a0c3bf27e5134e2f1842509a51cf63a0873d00ad1d3e22693d08e87180c3cd83f50f291cae37786eb00ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc4ae85ed029a270c27189e3083210542c385fb09bd1bf627189e3029a270c1f788828d771a643b346b38832105420b85f90e664f1a271c6b309c6167c37e86b309c615ec35d46fd83a624aa359c5ff0dae1fb443086b310f21ff48f788d912ae257433e86fd12de179438d87770df22c1a430c7ed029a2544283896e8fdb138c2bd814d12ba2544326887f10c225bc395c413082a2342359c4e30af62574326c41308321aca2b9c4130832105c2f4872a89c7079c36b814d0ae61fb4271864d1295138e0f385730fda1a044ef8975029a138c4e847ed8fda187441bc79b14091fb636b89b88e4f163c35d457383ce1c9c2b9464d9346138c4d445738bfa193447287ed07de17f42ff929d0b7a1e14583872f0dc215cc5e88d9c8e571b144484555883210542aa453f8e3e14fa36bc72b106e23bc4ea858f0dad1cae395857b03cd23860249200906f20dc4f5814d11ea2382441c5871105231e39188c691ef163c07648f58b1e273a26fc64d09bd23ce2fe886691e310e421b800b2775238636b89ea906f238441b48ef829a03b241bc413082e20da470c14d125923561bb876e91a31a6424344e38d8a104c20b850709c522ee2ce88938f3e187241bc3c50bd220da441c419082a1ccc83e85f91d2120de362883712f521a616a837f1065218e2de874e8aab193444385548eff231c3bf46d990f614ea35dc5ed082610647f485538e36231a0a6c14d0db1134622693b11b5d05362688553029a17f40e98974829b134435d81d3029a257235dc1d303221abe2dc895c8aa713440e985528be3106420b85fb0b12218c44386ae8aa71e0426881dd0df9134635d855303ce13420a6c4130832105c2f2871b0299134630084d10be221a42a98419082e185c2ec886710c6224c46988e51176220c1e8896f12ea0af428b89429107220c4bd89ea917726e4389894a90d3154c30e87810f3626b444183d10df917c62a9861d0be217ec30b85bd0b7e22ec2a985f10c2e16fc2de85fb0bfa187449d89f5089a4c246d7855f0ae203f40b590b889a3154c94e861d0b7a16fc2ec88690bfa17ec37e88bb09a2277a45dc79b103226ba268c3d10826281448c850f09a121a62098419082e219c43488d3112622ec479896f0a1e2a1a45dc3d103aa25ec489489393aa255c1e888828d77154c35d861c89a3030c26848838832105c2f2885d90ce3a0235dc6bb07fe1e7a35dc6bb0aa64a742df85bd1032075c4b248199b5e1e2498446bb8aa64a742ec8419082e17ec43388d31abe1c6c35d47958e8a15d239ec09702451cae36b86ba8e4f17b42f489568e271b1484d47058ffa23643ec86fd92961e6c4ba46ed935e278c3cd85b90bfa27d236cc5530c391b5e20984190e361794463842c8d77075c4ae46818f3618722d7c79b0c31154e2bd859d0b4616bc2a945b98bca16e22d7c59d0b5e21ec35d857b0bf61abc0ee923911ce1b5c2ec8681135a488c9f889ec8daf17ec32646bb8af6104c20c89e30d671c6c2f285388b5f16742bd88870d6616bc35789e30bce2592359c59d0af6104c20c86b30bf6278c38d85390ffa23647f489648d67221c2bd86af13c616e62098419082e1c6c7ef85b88d5f106420a815d0aa9154e20c8415082e24bc49585fb0d02221c2a9872f0e6624ec3a18925085a179490146818832105c3a945b187a64b3229fc53f0b62150a238d1431e3e08f4881446588e245fc232919e88e311f4238915e8c9b105c20c88628c8f1c1445d8b06893701d4452414f8086126c9344045808a4a7c0a7463f8782100231dc25f017118d6025923e8c5b1794195c35d065518ae30093ec8a3f046c6e0401180221e5228ac0110dd913de008864c89130044340440b80221caa204c0110e79035e00880d680f7004403d40138022004a1fdc0110c550e960088aec868f00441d2433f8022505219ac011068d080e008833e8403004419a4101802204020f8c01103e107fe008889280af004402b4025802200920fec0110d661a2c27b8712813329ec049c1d71455018e205806321fe08e478b4063848e08ec76a402387fa10aa00fc2551c810066441894f236a11f47874011813218ec31681ff00c600440908019003e0afc20684070dae102409f890700b22064912401f81320044090811f003e172c128809303fa14548ed8c1d12aa075c4d3401f80c6006400f80990022047c16083fb0f3e018a00fc79f0132008c10186350c5a18fc3b88489127e24a43518727210626da00cc0990022048408f80630c6a18b431f8203081e007c3b883fb0d5e0b040fe84890132047c1fd86af081e18d400c87a70c8e0e1c04b81b1127a116c2af41fd840207f41d19366803f4e64031401180c6004400f80990c6a18b431f82030a3e03f435786bb0ee2489420682c109120a1449f862d0c7e242439388ef12521f544db89a70d8a1a6c38e91d28d7718d431681ff03fa1a8c9cc8e148d5f026420386ba8a3f018c008851e855b0e3470a401f83fe07f44848876802302640ff8011040607f400f811d121221dc70a840f11de238430082ad0db203ac35793528db3180431a801903ce1ca42cf891c855b026408e863b0c6a004400f8023055a200407546bb80460b0228fc123013109ae6c390e9211a08e4773406383fa18d431681ff0d76026403182bf023e18d400c88ef11c2) (ReplayFast.packedGroup 6 0x1f5a35cc6b90de9223e01a83d504ee223a3a7c5a10e9d11e624284791dd524be6358c69084a319a495c49f0086129a494c3d72429249648c8100923f16f44f0491d996e015a2f0c4370cce25b22edc5e10bb62dd248cc1bd1d1d245e021804d0369245625884f9088a102a489c1b91fc206da02ec05d145a285409b8a609223233c905828c8def3c1478486f71e0d14fe303853e82db05bc0b68024921b1c6c629490b8e3a1c6c62145a78b7a169a3bdc77b08e114f638d853c921334f436a4465978e146c48f91548217119408548ff909615e2310c16b0c4122460b4889091eb323c83c8c4091df078c3058e051502099c0ec88ff07ea181c519869b1212288c15c838311de288447a8a24921307640f1837114661a6c9ca92330e3a2364959876f120f163451648ff8c162a0415c81d903c6288451a860b15020f547028a330f3a2fd43738e7911ce23a45128825102e23f639a897291f70d9c6bf48f981da144494b432786ba0b3410f832691eb0d9c10f803b11e746e4545870e91df1d14468c16b083d23061c982968a0b141494b489182ca0092446c1df1435220e1b8906490ff00dc87a823722510ad615a84e090c30dc4835485f9ca24aaa00bc01708b51fd616d93528d5f4acc6a146478c5222322d9c6670b6519062d1926e8aab15540ea84188aab155432087f50832191c3578b9f0bde1fdc5c18b950a261a642f2871b216a1b1c15c8b328d5f10643fa8647171a2e7c15c8b330c9b0f3c4f246478aaa19043fa84190c9a1acc5a38ba10bde1fdc5c18647173d19362aa87f5083219345a38ba1171a03c43578b9e8c8f1b9c34c85130c8d193626a86e1168e2e34078864d173d1fd642f87f50831217e0f08418906f0d8c1ef47f583aa2dda2aac4190aaa4df23f6d305112d188e3fa86228ddb1bb431147b596d22e823c3c69b06e21dba3bdc2491db11d5613b827d07751cae617873518051c9e36286c717b51c160518e148e071dcc93944df826600920fbc4df277d05360a681f68c47053431146fd829a2302376c14d0f691906320841903aa2afa375c7d52416497236cc5e50e4648c236bc06510951ace3cd933a8d5f1b9c326c6c50a1e47d43818393071e47e2320c1db083117c665b86408aab078c20c403ba1c236dc35186590cb6197432f90e321ca436c83486c50e3a1c6c01d44278e3a47da20cc555084e106455385f107aa0ae43268aa303b228ba326ca5117fe13543a1879b14c61a2c73c8a71045e49847cd4427884e155653f81d7145d109e5218419154e17c451781d90bda2a8c5ff84d50f36298c370923311b61efc55286c70e021a6430e85a3151110665178555154a28bc0eb8a7f084e290c15c8a5108322fd2213ca2f03ae29fc2f8838107e22a9490786c711a647bc5fa8653160e294439786e1229a20c40038a630b62109c28645f1942e074c517455ba41e481c31f455594e247b420cc41911c9138e80c922b0231137e007852c883347c47f48a9a882f1e6c9284415904220541ee821f1acd07363338436829b138c0ec814c80231bac008414d829a279c27185e7029a07345008fe90c9a234a14ac3f90e7e1e620e6c14d039a26cc0eb84e2839b053427185ed039a27bc14a85f112650a560a681cd13de1054486855b133217ec1c084e30bda053420c841710ce234c14a81590aaa1cbc26f857b0b0e06e404b89ca8aab138c2f6814d083e48cc4c9429589c617b420b841910ce234c1e882950aaa1d543bd455b8e6e17ec0af8294882b0754271429589c617b420c8415082e156a0e6c4e3029a07340ea890c839b05344fd860709c60f442f68419082e0af415f898912fa0fac90786c704aa234c992881510ce1b840e68d5d052a087c4cc44e389c605344b4464d8832105c47944e389c616344ae45b990fa1502268c7850f0e1cbc37084d08aff1684076453f8e8a14fc6ae457382d60bb229fc4ed0af1138e0a689690bee1aba243c06f1f2d0bde10f82f6882704ec29f414d89c6104c4b285b908261bf40a686ed0afe2542209c6fd09c6053435989c70b1e1acc2b984e313ea193437e85e70826106436c84868c9b218437e84e3027204f44978bff1321121e35984e3029a271c3268413082a217c243869d13e51ace2b985fb0d661c1439386d702ba24ea36bc8610ae61acc38285fb0e4e057c4cf83f102b21bf42f386d7070239e41cf889106a51c9e37e85e70aa91c162fd86fd0bce218444887428d67160437e4573829a03b42b986ed0dfa179c2bf86b28ae71b5c99d89570dda17e4326857312dd1bb627189650dfa138c0a68727138d1b5e37e84e3029a1b5c46889c68daf193436b86fd029a1bb44a8857f0bca1aca376c64d0dae1bf42f388828daf21843cd86fd09c605344fa89d112ea20dc2bf8fe90fda1caa326c6fd0bca218437e84e30dae053443f879b0dda27d44e8857f0c9a1c6c38246ed8dfa138c36b814d11de271c2c786ec91df1bf4441c5810d6521fe271814d0c3a15ec43f89c711061acc4e8488389c6053443f89c70c3a15ec441487f90fe4c1a468c72712c9224639784de90ff17bc43f861d0af616e62dc86fc910721843a1872f0bf6137a43fc4e313ae141c4f948618dfa138c36b89af029a268c2bf85b98bf616e23f6d1f110bd1bf636b86fd1359137e20c841509bd1bf637e89ed0e86)) (q (ReplayFast.packedGroup 6 0x1b6c2698d3111fe03b24dcc15706e61354370877b0bd21b1438d8777136f2ae446d4905920a266650981d5157525fe1f7863292ef1c741e580ca92df281c4b78a0a920b055c2aa8977120a4c1c2ec855506e61dec26a83f50e861c6c36286e10e5e1ddc46c87fd2566486494d835b08220ef41e9909300b924162aa8157120a25de3bd85e30b021ccc362871b0eee236495989a4920b1e6c50e8ac50a1e1b14862909a91fb1b9c47e477b942a075455e415782ae286a1b9ca1d03aa2b12008c1290c9a0dcc0088905057e2c5c38d83ef0bfa2c442f18ad50ef61b3446988d911b647bc3fe886b09a203b49ff84d2920b0044094890512ee2c2c2f286c7079e006c37382bd15b9241609482bf120924c622692e70339241600881290c9a0dcc15e86c50bd2214c4bd88d311b2236c8f787fd10d62fd45638ab115be17f41f780c90e36134426980ec90a70f441e78aae80230dcc094864d057e00445888b230f36494430e93ff0af625fa008c6db10a62c4c5668b0b0f36206400886c70e3647a4076865b1261214e36d82bd0d8a214c3cd8819125a46ea429c5e916322b5c5738ac50e3609547b547278d52475a1b9c129057e214c1b98b0d159a0f3c9f8899911c90dce4298129120a2c745688727157e03241e785fd06e60af4570490587de4fc414488e5159e29e4557485382520afc326812907fe24145888b0d16262b3455d84d507ea1d0c3cd9251241e17b4370872f0c3a2b7446988d9161615ec1f588150ffa26dc29e8853260524164828b23158a2b5c36280c907a2483c46d881325fe0af457349058f3618742d4879b0c3a15ec928890512ff25fc58b8abd159e2b7c362871307a24c5a4bfc7430e5e1e6c1fa871b12fe26de38d86db26ae3fa41ad88dd08221f041e98f9f0dbe043c8f4497f956217a45618aaf0d8a25fa482c6db27fe1b148dd84c92306125c482453d8a4a14f242ec52510b916de1f7828889a710942c785b709a50a26144907c93530c8c7cb85ac8acf371495c41298c9a159c09448658b3a127a2b2c5650a59159e2b38a0e8d774fc4399858711ce4acc35d4567936a159c57a8ab707a2219457f85fd25960aec56c48658ace2adc57a86c52136236c3df897d156e2bd4362909b11b61efc46c87fd11ba17a457b871b10322be43d690c0903306742ce85bd0b7e206430e47ad8bf6160429288648acf159c1e2897b11be210415d89b703ae2ac2094ca0f02522bd42b3c1d7157514fe373801a825304a456a8afd07c20f1495c88df1082499c57e41298c9a26e40948ad915922adc1e786c50bd2483c469888501fa14fc19186e10de6006c57f453f81fa4a74983879f0af6159c3d686f315f21cbc27e85fb088226a2094c5e90a7e237c42081d707c204a455749b9936a1b144dc8ac9079e2adc06492ff1026236c90749b98bd214fc46f83c5108226de1bb83de8fcf2fd41df836d0fcd26d657e81d7158526ce1b3821f05ee23ec0e38d0a936321f490c464d961e193458f8a190bd21b14287869b216a1c6c58a48fd91d2205c473882511f9193632689af857e22f2326cb0f163e2b4c4d7864d143126be4d782bd117926be5698b1f15c62c3c3648ac1079a032497f881311b6483c58f40218dce17a401049ad8bfa4b2a4d5c733157d13462ce84d093533f4457b49a7928e36ba4d1c701099648824d0c59d1a95267e8b191a508f63c123ded3ad0c9e1ef24cec4a90d0e12824cdc99b018a030c557499b940e03245044999a3e2406458545678de61eb494e80fd0acd265e3978970932b48ac067499386fa1312432d21110c909de13b870a913b22745ba499184be26324c7c6e1064526361fb92cc8e5b0dbc39649898a1626220a1c0fd0285262636490c09303142c18b497992f2077c0ec8aba92f325e40fc497583be25d24bfc2551cf525e64bc80a092fb28a407649798c1607b428586c5057e060c86280ce863f0f9418f4977857e2b324bac1d91561223630592eb111925be1e892ca92db076455944038b16100a47fc605089a36bc0a192e711fd25a615f88ee91ff1734077934d11fd25961f692a492671c6c598484d8dc2050a3cac3d11265042e041810a8d1f1a3c680477ba5722b52377c3f50e8a25243ca837d05da1bbc68046b9909a28d40648a488b9f2e442888b7e882b0d6c3bd436186c21052244c56509110046008934a8827164c20945b187e216c228fc48f216d04c6034851e8053173c09840038052000a1d5c1430d721a2c1d5495d8e362dd229fc6c5263912e622682510a7d098e25c826289134be424449578f52470a4aac56f02d637fa453c3f1114d254630382f3130d1ae62268251089a18140a1893b1e921ae24a5c44d1295253e78790570302403a3a7c8910e9d253620d8f1e929716844a3401187ea0042173c3f10e050b8e17182e68f2b1d1428643af82d61e52099c3af0266041a4a4c6071ab9251e25384a10cba4aa2293c5271229250e19893ce9283029468c46ab8c521aaa49fd28d1c4d24f63028d5d0e8a37422bcc25b017114fe302893b09fa13ec7a485790a7e1d1c35c493b889a16b242dc04325c51b3e367885b047e091483d447188e21dec773824121d124e601b8939048a08dc87a4939a25208ec86e485b90b6433a499c3cb16b91f5e31293c48deb06f492f4235846a2bcc8dc822d1516) (q (ReplayFast.packedGroup 6 0xa04369805705f21e9c20e40578c1211342278c9d00ae0a541b7414184960dd401080df188e32841bc86bf0962096c09184291a7e13ec64c851f00860504037848f049a1c8c04f8c8911221a7483081c71f910de6125837500422de415d8c1101be328484d88d311b647bc3df8bf51946182440086e10e021a7445e873d19110dd61258c47179620c4650436f87d6311c8a98c6d059a087c0af87ef16090dae0b1925684970ddc12583e1078a100441d91f116b60de43ec4361a1da0f0c0914329984a0d8463d424b877e092c1f0832905760dac4b7883923de0dbc34781d717ea2d22194c3e106de19bc1b5855b20622e5a125c3e10042092c19487a701be0804044844486df24846684329877e454c12582bb03ae2d245b587a7070e087c41390e912a22e72125c02104431f2c160421384420a5c338824a805f3b4c137402d84263b24865824120ed00860178021005a0afc15e8bbf17ba2ec45f78c5b17e100b6017802d06de0ca462a8c4718c60f142f489cf0fc50ca6016836f004200bc19482bb19ca2f745f88bcb0796261a194c02d005e0b04194828113a600b41b787a306ea452a194c02d005e274c016836f0f460dd48a583750651008601782670db633941c282bd0e76272c62a8bfb18c2008463149cb84ce339436d82070f3a435a39dc89b1e460a74794840f13a10e161338ce50db600b43d1817d06de452c1c2873b21ae081c62a8c4718c62edc4c3c5e90fc51cee7a28f291136406c8eb8f2503020904833833d220d1a2623c89ca845f003c005817a842b3b940c68ff28427084c11d82471dad084e88082391e3500be4ea82bf057a1b6c6728987005e226c090821300aa1cec1178689266a08dc7ac90ef042a43da344cce50db63d3c01b909709922f7462a8831199508be67286db210e3d7c8959117266a08562648bdd10623152109d28d0d9d015602a8213048a08dc87f4213a18e08fc83a4055a27a421c11d90e2805f275415f82131e52261c36d8ce500b20af43b88781020a1ffc93d8689207a08bc6808015062a0a7420686a926de1174313865b0cba09941a58031005e08541218f211dfa015475b4215a28e448402a903a805f421c76290a5205a425c0cb802e8427261c4ea82bf19ca1b6c15e89d7042a084c312800b046227464e8823d847a08fc1248ed4847b43fc11e8f1693af275c4ec8243048a3c5a4eccee5048e44f24ebd087218e09247624987930e2756858802c88f3275423c899e93ab11cc23f84811ddd274e4e986c503ba324a4e9c1dd1941274689e8ee50482438a4e7c6c518c111b6782934f08da3bda4e5d3e51e051b3e81e894109f90dd6016817d07190ca601687d702fa0ca21b7c36f06ea311a194c7a706524dfc84691430d9e091c118806d1dcd271e0918d8f1c29271609592c2938740f470a49bf86360d3a444c5251112155a4dec8e9102e239c412897291fb23f46ab46ed91d2205c473882507ce26ca07ad1fb063d03ce07a80f30dd926ee0eb8b5a8d1f1a3c65149b986fa0b549ce86a326de1a142864147828e260a43ac3cd10e9266637881b2932f47bc40a8081132e1e0a4c3c40f053925be20083df07c630ca47fc3f9102a221414b821d2712351493846218e5e1882413c83718161e323e5c60901fa209a066c7cb0199209e37988008f27155c9488b048d8306cc2b581ba8ce731c40af8cb4828703e4326402d805a062a044c5d9084d00b601680891942050c2fe92cb18220aec044802d194217f40a192cb18221e0436285e9003603f44bd86e111b6204c3d18bcb0db63f3c0e3906702523e2413881211e4a13f4121823922964e34883414387a22de2044c02d0286022415d8ce511fe2fba044c2bb0111050e01686c10bfa075c0a143c381f600920a1cb49078a4b2a044c37707860f8c2008839107e47bc3df8b070dc2075c33983770f2628a45ce81431709004e00981b8805b25bc65086c50022209c1338ca3057626646508c1118da087c30487a701121a6c4c38387220e440c16f8659270200b24ccc3f919421b143d3869b1a5e1b8438088b723e2426c5bc42f78e6e0bda269c11d06450bde1b3815f0aae48dc17b408998da0d9c650869b1822087c4dc8625045e26648708cab0d521974269402d86ce328434d81050d5202240168c9c937331b41b38ca10d36304410f89b9133208d49b78c9d0e6e45024ccc36719421a6c87390e10e6e266435449b995164e0487049a79f3e453c48044b584ba12d2413c8271945268e4b8808093371ff44808c989333022464e496f92de1b14360496f87c20ddc482c3c50bd2478a47fc3e10bd20f04935931c904f13ac16047fb811600923bdc60905d91a3e0eb8ba48cab03ec9904089812e168422693b1134d00b610f815f0e6e0bdc4138829104220343f888c30496093c582876d0ed200b407a85870caa07d43fd808885db0fe493882ed0d1e1e62360c1d7174518fe1b6863e8d630db41ef4147828e19360a4814b0049096e12d90ec89a7168404b8d4a895b1a6c4d14257895a1b8c36082570d6104a65e580c916f100463268129002226643bd85e31372055c482871b0d8a1ddc46d87bf2636178c0ab86c50e361ddc46991ef0bfa0fbc583865312de1b8439784d3057203a2269c2b902ae1b1400385e30e361ddc46d886b11b21ff446987eb1336) (ReplayFast.packedGroup 6 0x173e23591928b2b01dc9b44543809a0c42293d04f0aa2461a282c2d507a60a9442a44e3a2e61544821439180e61a540ef839103b202841e9860b15861e7445381d9158a1b9c9f88733137a2ad225cc15f19090eae472854311d50e4605083f507a607641f581df0be615141c882d506fa07e415f8ac30c8a214c2c2860913021b1c067932505da2aec370873f0d9e20046258855220a4bea1c8c1df03b22b0c15a8ab485df490482d42b58bbe1a6c2c285f30e6e0d9c3b688c3118a232c40a882123e222044b98d7f0c1e1be41c8877c85370f4c453407380260b1434a81e308320afc0ec8b9f03be07640f18419157e0e0c1f583d31666177c03982550d8e0f3c3f680cf0ee20fd405d88d311b6182404088130f7e0b2c4af90c1264a001c10285110dc239cc0768799012e4e5c4e340738e222e8200fc7011aa21d9a009c2c50d2a004c4b481d9003e0bbc25d897907060fac2fb829b174e2e6408c8b6d02d6107c42a872f0f0a23ac440850507e201cc25c80ec8233046439a86ec853707642fb850b05362ce415a8b308537142c0ec83eb0bee0a6c3648b9b21864c52177c4bb12f20e0c1fa860710d2482415f86db07562cdc1778b6c8757181c90488a30d8a142c12a87bb0ba61a5c102805485df1b34377401f83c6076447785f71466287c483898080270b1434a801f03c607642fb852700262e445c98a2b17ea23ac440838317164c541d585ce80270bbc0ec838307a6182c3ce8e79057e004c5948235043e3612009c3d305de182c3ce82bf1cf207642fb801301da16541e787fb0ce22e642718ba685df078c0ec88ef05dd149e0f181d907060fd430388690a4e28ac15f8b91165e2d9490486db0d8e1bbe10f836721c5149e1fa83d307061044434860703c607642fb852724121bba451cb2910e3087c415c367104f1a6c01d46ef857e0e0c43481d90bee004c07686a90ff61a7c94c452791de28cc50f8527145a1a3c07642ef85de28d200fc2c50d2a07e40ef81d9157a077c0ec86ef158a07b45fa88eb110223a440b85f711f225e40f681df03b22b143cb80ef003e0afc32246ef83b2077c0f685df07d617dc55e82950e361bbc55a93f9043e230c46288cb102a47c444090190eee183c1c986f9052d1fee5b38b2916da1a3c5b143ab8b2e168404b87fb07551eee3dd80ce8a4f181c2d08de1089a149c9a0856e8ff70a2c6a545d181221fea293c7710b7a174429347ed84aa1fb406747ef84aa4cfa219c5a108651f8e81e8354875711341d58097094203ec07c83310c9a0c3a39dc6e712891c4636383cf0a7d0b1616281e50e2207645bd47118e2207645bb47118e22182c3d385f70bbe1cec0c5850b0d8a1d1e861860e8e77028437e80ed0a221a6439cc6a923691c460ec836e89f703e427d4433889a025c3cb84a101f603e421946fd812e252c6f042c58aaa23bc16245278c0e12c43cb844d0bae393429346958ab6076459d468f8b1619c2219c433004916d616a89988ab725d42ad851d057e16d2338c5df019e144483f45b583b22c9428e81d90bee0e0c1e985df079e2d145a5858d0e36406446988d911ba22143fe88810c1e144428580ed1686004c5a380cb0aae48645a68b3d026a182416a8cfd05d9004e04b83830b2e1e5c2d0814b01f2004a2cbc5a11145156e0f281d9167d150e43d87ac8a3b07640f18a2089bf0dfc0b5874706aa1a542ba4429863621521cdc71b16ad0e16187871120e50de629e8b9886eb1cdc53b436f8b1a2dd217cc3691c150bbe5198a1f132a1382175ca33019e287a167c87d203109be1b1826e853717d437386c925110a562cb92f285231ca406b88010e7a3e5a137c737124d093601e930084571ce42d58f8d0455092e3c6882b0ed5084e04881ab09bd015e73a826e8043015c010879d0539018e83c8723027a0bba010c06300ae318415e8bfb057e2efc0108b5b241e236c409895f040a234c363800704aa0f3c1fa877107d64c9404086e105960a7425886090d9e103420784ff0776050608f86b70ffd018e031805707ea0af415f8141023e0a744a0840f0425086e2fd81d0842718246fd8831166a060c38e921f0d360dc446c803b2566087c3b78769178615ec397835103760b2c09a82ea8283015c14e8609004212c427f87890dc20af427d903d0282018c15f840f07ea0f2c4188b3504260fac90f869b06e2234c01d8815043e0a444d18bc28427103c38e869b06e23ebc7d5881d1f5905060318057057a0afc6fd406380ae00845d185ed057a30c415f8bef04aa0f1c99a89f7097604141f58141023a018c28e88710e3a0dc4919802f0736234c46c86c30d960b3c40a880b04261bf20a0c057057a30c41f58021174617b415f8bef04aa0f1c99a83f5053a12c4304840f09fe1b843c4871d06e248cc811839b11a631fc40a897080c700dc82c821a80af092c6238ca100420dd415d8c1107d60504077811f16f217b402b86bf0852108c64c90790e4604f446988d9117a1fac8f787fd17ea15042a18ca30b6a14942bd81d1193a05640dc893d070d015e1258ca1188e0dd415d8c11028203bc5bc83eb2136234c46d88150f7e326402b86e105360a643808399047e07ba02bc24b00420dd40a0811f19420aec60880ef16f2426c46991ef17ea328c3048941096213e402b8429017e4e7c03140578672)))) (q (q (ReplayFast.packedGroup 6 0x212401c9249255d0a4615d8124828f04942ef82bb03ca2cfc5bd8b7d09c223948f883fb024a2df45bd80df05762cfc5a882c516ea138447587f1024a034c115857d16c20a441bf80970e7a03bc07d814689d7160431c43c986fe13aa031c3c900c518361e989b88a7b179429e4317862e4aea2f9c3e50fdd17762fc88ec88f315ec23c458d806a1d522c5c3bf0d61004e2a28012872303ec4e4425b84ce049206ac2df0721034e06a825a81a3182448a400181a60004068457f8a2a47fc012454d8eae00c229dc42f01d914c635184a8824b049429881d9166114c609285310a76076409286ef0e3e218483c453b83b22cda298c07303b22c9a1cfc3711ec50496092807305d220c418b431b80e60ba218bc1e303b228ca174c1e303b2288a110c22f03650496110812503b217ca092c58d0249088609280730b1a0c5a092c22106360494039839f14ba236440d81d90e3a0f3c1038371106215341748b6d05960e04419439f862e17dc1e7901911b607643df8b5d0afe262437e8b54869f0f3c95c901918a50b865ab8b5f05c2406218dc125044201cc30586df0f3a0c6c29d86db069e1c742fb91d123d207642d086cd0b162e421a7c6db0bee182c3ce80730dbe043c2988981121a47a218dc38102d60fc473c839f057a0d3c18d808b0b672f4c0d9453b80e6049429d81d90c161e7403986df0e3a16cc2d091d08a7717dc29886710dfa03b2195c13d065514c60ec8b5c862f07645ab42918bea14c4076424b8e361eb2092c24b09761b6c03982910bee07643668317024a142c36f871f236d0c5e4c08b98824b177418b81250a4a2e7a092d2b911a6049429d42918bee07644c08b5c8497076411080730522092c2f9c8311731092e11080730522092c4188b9e8497088403982910dbe092c2f983810e3e01cc347860d17211a3e38f807306e2081c34d90891e5244fa306c371040e48b484445f390622db2148c1d90bee177c5aa8b5716b20f3c80c871b0afe234c46c80cb012e1fac44287fd16be155c29e8b4f026a0e043e5860903661a540ac816702c60fac0e880ef0521176e09e87c3120116ce2fb87fb0b662e643388b808b6741e439188d9103615322c5c67101d915fe5ab8b5d0d1e2d4a2adc71d0dbe47a2125c71f06be092a1aec25506b915361e38207264d14ee46392b8844308845ea44f7a35e458c2668f7487f741e45ba435d859a0d745264221951a08845ea437982c600921b7d39b117108860ec836f03ca0fbc5bd8b750bea01cc1fd860b0cde176c11093130d92142c27b858b0afa03b4426837889ef2dec28586c90c1e227c45088110f7e273438380bb0d3a1cf4076422180e60884306853a844307945bd8b7506de01cc1fd860b0cde08842a68511245a03b4103873d0f2e3e641bc81c7045640a427b8b6086df0b040f281d916f617dc305866f0bb60dbc42981d903ca1f2c5be422183ca08842ef860b0cde4c4c2fb81d916f615ec3a342218442156a1acc3f906b1156e0f2807307f607645be8b750e3e0dc42bf857b11ca23149f8855a8aff47c483c455b8ede0de434f857e8a9b01cc29dc3fb0c1619bc91693f6895f210431e43fb83ca07645a8437983b207945bb42eb8d722a62173d055235615348c742cf8e661cdc5b740738bbe01ca08cc22f27b6496407540cf829602540dd40cd8be639ca054d22b1fd101ce05481190c1619bc0ec81e505be182c3d38b7b0d8e033c46d87bf0d361c0437083fb1a5e156c03983f9056a2d82054c2df11460b9c08c81d90bee02a406683d313720b7c15e80730ab60e0c5cc858516621b1c3f68671000e02ec0768ebd0e7a025c35b894113a1033616f82bd00e6156c0ec8b99056a2d9a054c2df05ce0af42ad83eb00e604641fa838303b217dc2be80cd05d604d42d983cf01520b3c1bc40a984aa14942be868f019e1fb44c088d311b2236c43388ff0ffa204c05486e30a76257c25788490f9116ce292857d07d604640ec85f7166e1ef438d887910f61ff444f88d9262a4ac480c86f9072623fa066c57d07d607642fb81e30fa20f3c12a82f70b662db43b6885d0d8e1fb44c093250152015c37187db006603323e8cb29056a2cda175c2d5057a0e0c1e9899910e633f40b3909f0fa10b9e17381d903c628b2173c119070607640f18a3305d61c6c46c87fd2566229c51288690aaa486409a82e70585229e2c693f88c431c6c0654119823207940ec8b7d0c1619bc1e782df0c4201cc4ae80ca8c43182c33781e503b222f431088e523e2033c5bd4621a3da4fc43298b610c422dda08cc2df0232228e1c881f9857a07e208cc2df0c16228c039855b07a607643ce8e79114e07645cd811916cd229e45383eb05ee1db491d8b6e914f2ce41158b2891470e0c1e982bd0f3a28f2440c78f196d214e3a393128457057c115484d909a40d23a3c6c90a161d1a3dec53d16611eee0af8a248edb033c5b646ed81fa1bb2377c58d16611bb637983228c9f0c2c01a84ea8b671c6c5b345758b660c3a20dd3790aea4da2121c243129a3b9a121c24323964232121c2430836433a275c2d504520c1432643fb8c1613aa173c2d507a639fc1fb8cfd189649c48a6863705ce0aa42e583fa860b06fc4c84233860a08ca2bac6930ae9192630284b1124917ce01a830a885f4eb43de864f085e19222a1c3310a85) (ReplayFast.packedGroup 6 0xf5c18e828d24a6199c84f83018d460c0229fc7d10a7e183a180c7d10f4e11c420e871b0d360c048ef410f811608c2065cc5d021e317c36f80ca821f2d740eb8c4903a62bbc3de85851771032e5ae81d315de075c62487bd03aa299c38d87950bce15f4065861d18ca168c30182bf189e1aa433e86db021e1a7c8e94013802619ca008c013002104a6009812880cf004c0334845802621123d2c0130f49029e00980a6844b004c11248ef80263392476c0131ac5231e00992469173004c53948b58026294a453c0131761228e0098ae29143004c4ff489f802627da44ec013155122360098a949107004c602487d80262daa43cc01318d9219e0098c8090c3004c657485d80263302429c01318f521360098c249093004c669483d80262fa240dc013196920460098b9c8ff7004c66347f5802632723f7c01319a91fb60098cd68fcf004c64947db802632223e8c01319411f260098bbe8f87004c53247bd802631820f9c01303e51ed60098b208f53004c58f479780262b023c3c01314891db60098bc28eaf004c5ee475580262fba3a7c01317c51d1e0098b348e83004c5bc473f80262e9237ec013171d1bbe0098b5a8db3004c5cb46b1802628c234ac01316911a3e0098c2a8d13004c618467580263042338c013199519160098ba28c7f004c6684639802631fa307c0131945182e0098cd88bef004c66645f580262aaa2efc013186516e60098bf08b0b004c630879b18ca17f42ff81d315de167c8578c5d0b7a3fa446991ef1f4a194c8c08c3a8aff0dac0aa457d802631843cd852318c915962cf81e68a53004c39680108a3b168c0dc451183ba2dea277c0ad023649d2261c59d0bfe49ba25fc5c30b821fd40f8440586fe034c0dc80cf02c615fa1b2c6590809056e009801102ea087c1b2815b206d12f6037845a872f004c1cb44af80264272217c01311690f06277856286db004c0448b79193a004c623921f13362362194c5ed097d0b86009832883b31a7485a4089811212bc2614089803e14440eb801306da10bc5cb401f81120f040ec84bd03ae180c5ab858105c219045a986990d8e1c6c72f826f11b2236c5a792b30f7e0fe400f44eb9aa21c02170cb5704ce2d5436482e10b462d4c51488b723e2397a170cb570db61b7c7a941d981120f0417081d70e820f8431f883d256607645cd42e185c202221e0c1d707c20f041b6851c8783075c5ae42e183ae0f045af873305c1022604484eb095f075c1f0836d20622e52092c0df0fa90226010812509d6022429444a5966209bc59440898c06022425280ec81130f842d180890c2d12961f0871d06da161c34c876f095e2332092c1d7094a14a409284ea8a5313ac0eb85288043004c010452986da0f8428ed031173113ae26180131376075c59383c50dbe2d5c38d85e520320eac46c88dd09561ff429285810a72108c2298b550f5a10948d485a316a5114e2f78452894b1294275874107c614742f684268a3b1e043cf851d11a647bc0098b9d0fce2d1c583930701fa263a28ed0791729144600989ba894b1294275c4c30f021ccc0eb83c505c112fe09e852520f2234c46e88670f8208ac7cf44a5897e17e427584a48987075c5ac4125824a2e6a25fc1d7173d12960eb8b9888130fec07642638f12098c204420d841a255c3d4913f0eba4772106c717041a1ea48e28763228111e61c381b8885f0f8481843fb8d1211e41fd899f08ee45b21fdc48327650f0e78d919d21a646c21a7c34f17790efe47a907924f2326a092c3e106da0efc38f8581024a10021d5c5fb0bca21721bac58110fa14f2197c01315390c760098c98856b1ccc1ba429d802631f2115c5e50e46130426185b90db107e62f2872310f647c43a98541097e1b620f6c2551f8d079636386c51791078e29285810639077e2c0853c83b31c7c2c08786824b220c41e40d58aca0cba050c29d002707940ec801280e7240453e4013802602840fc81df156203540f68073158a17d42ef81248143004c0504125a03e145a009c2b503c6004c516801300e628d409283d511de1554305822b144a0c6e3ce8e7885d341f438d83aa856b004c0f18a26852b10bc2524073852a01cc050429580e6004c5ea407380e60a543e583fa852b0a5415c8072852b0c6c0ef80730572049444681e3024a20c4504407383be01cc15a80d503b20a541e142b583da01ce009851d002601cc477855503c60f54009860b062e07642c282b50d3628941c08e790c120f0c17482ed0e5e1cfc3c4850b026a28b429e871b10f623143b3450b85aa39fc2628277066a0a046714073824a01cc4b68645106207b2167c2cf0f690d761e3835c89c31c8c33a432787d60c9a25dc42501d9100e0b1923c81ab03544b643fb802625e21e1c71d10c229720a3c14708650b163c784510855051e007814685230e1c0dd401383b2049415f801284b7034c1e141478a521d3a009c1e500264c4c5bd850b0522227416240398d5245b2009c1e516ea2dec2fb801320f21c8c46c92b300722dc437e93830f0d00e62888402802704940f285f716f6051c5ba80d30522037c3058b51058a004c1eb87a7007214445b8873d01de03ec3c9864d16c20b541bf8e7f040100e638d857d0a4a177c09280df0976096c082860b0c1e46b47bc889f11421694000887b0f7e1174926853d0a72)) (q (ReplayFast.packedGroup 6 0xd44e8910b053e042c8a5901b05ca47a2085c059081a042c1a181b325ad00ae15e82f10d620af4178889d05721e1c0158a93040a1b1c84d88db102609c49c280bb09ce2232178c205057a0ae417880bb062e07543a386c7079e09c440988db19ce1b62178c02b05722a4c10281d50e8e395427386fc856f07543a3423583aa1bf2015c3f307a6104401582b91f42002c00693870cca1afc01a864704d60c8419282b70c3e06cc00382350c0a1b043cc879c856f0ae413586650c8e0c9415e86bf0056002419086db1f42002c9c38a93006a1ac4003909b056e16c446980ef11721fac58284191c0a06cc0dd856901cd0ade1f9864704d60c9415b85b126d100be34a82f10d120afc45386c7241e236c3df928b05e21a2434a82bf114e0c7490788db1026236495987fd080e0c042f686c7000e0f3c01083d30f3a0d1c44182d512923af4066868f04a61c5c01782050e1604d490c884c868f1a6c1b3935d0e5e1da438d884c863b0c0417886950d120afc453802107a60a6c208888307ea177c951920e86031a5417880210706074c45142fba426426a178c42f11690a762588601117e122427f42778bde217c3ea426fa7923e5c45f426b8c4a3afa12dc5ef255509461288bb30d9a3082128c6c70d8a2eaa121c6b901822e4a120c6c7165d08e659b86cd172108d64c6822f085508562548408834320c444e41979f0e1dda085c40f00fb08540cb818f1d4d008e44e86c51119004e15f80d30046004c03e802102161e9c1eb82bb034208d432681b3037608e412083311ac24e42120c4a3207a11c211cc64d07ae125c7f6820f0d46112484f830c846b0afc009807d0042042c3d383d7057603ec228873d09fa094413f8279048609ac97b8d7324860d2c3bd410b857e1e9c085420f81b64f72085c2bb00fa004c01186a9014e450c0768415048640f408541f18c8a07660eb87d08317141c36281d880fb008c04b808b01a60afc0d0836d068e0f5c009809108920c24041830d1cfe17442d2909f036e116c353816303e2062c459807d00f6458c233915883e3206c3ed90a704de21820d0c0d304ee004c0d081b9057e00843d383008343004c01180d31122036c010814b1a3a083c0fd896082cb19d410f887880fb1094027c6d903ae0c72009c02105760dfc6b982bf0042004c0d481b10f4e05941b0841d0922013c0918f4900fa47f40f8404f857e00843d38013036205941b0804f06fe107424b81af0046034c07d811d046a4f74224416580460aec15f802106fe004c0d7804f035206c43d3828104fe083c10882f10246096c0de91fd047216342de85c50b9a14ac2d2843f07fa102c25184b5067e1e42009c2bf00421e9c1bf82bb009e008c0698013034a06849a2822f02ca03ec08e825b089206f411c841d05020bec1c2824121f6441c14e8f5a870b3a2c787829d1e490bee8da91d71f060a76265818a84731e9c9d582350b1a08441fe92a9182d08d69d583d706220bec40e86a30fae0a341d48d2f053a436488682391e4d059615f87a700420f5c069812304fe0d8420e83850cba196c250831100f21122009c02101a6004c07d811f02c9004e15f87a70026025c35480a702d3418c0e38fca802700841bf82bf0f4e013c0698013046a0e1432e816909410e1635192a91bd90bee1eb8da0846b004c253816988a2059632681b480271aa405391b5238e418c78f84810025013e06982fb112205940b481f1035206940b586050046008415d82bf041e4f7411a87a706c2113421a892b128e47ac36a86a3213e013a1b0c6a908390bee06982fb00420aec15f837f046a1e9c18081b50caa1932180c0230b421784354801901d90bee06982778afa1742109c47301d9051e0d2821281c34e8c8fe407ba34a464c646916c8047037c06980210046052c0a485d104b6048a011c07b057e0aec01084b106c235cc0118675028e1d0435f86d30bda0f4429f860927ea1ca408f83010639008e011835b01c21afc15882fa8047008403d836107ae0afc15d80df01a609dc1c2812304a21ca404580910b921824011438580420f5c06f80d301f6047c1d3828106120e1422443a780f606ec010827705760d846b983d7057e037c27389291222125c3d3847086c30f5c06f82d506fe0c24140820f027e16b408f908104b50bee1f082e1878a478a158c5ed0bca1b62070c2bb00420dfc15f835b00f6037c09f81470b7a17642d683e101de479c38b80e104b647f40ac82b080f7008415f82bb01be034c2c2807b05020844107813f09ce051c2de85d9064615dc9df80ef01f6096c245864d23fa06ec0ac816306b60ac61f083c523ce100441c871b05c101ee2c2802107ae0afc15d80df0962034c17d812300f603ec27984e709ca213c839864d04f616f42e08361089210ac8fe83090622058c1588d2907f90bee04b808b0122047c2e8834708920a4c8fe82fb061101ee9cf80df05760afc2c28339207a00841eb80d3024603ec279864d0ce61e9c6978791074e01ec18846738f4610722c2c02101be034c27a8123012e022c2e8833b1f2d051e2c280fd028e19d22c2c0df01a6139c69f87290246174428f857d867600820a3c0fb01be139c0698021023e19340a3837f036649b44b0414781f6034c010864d023e0a3c18e80df09ce21e4579857d12ce051c17b87f48afb) (q (ReplayFast.packedGroup 6 0x17b415b8249083217ec44e811312ee2ab430186190af62a7c09e8525134e1384115933b152d0ade12484190c96044c44e879b115e2ab2124c15d1436227432581130bfe167c15b86190f362ab48ea921f14ea234c1f8838102d61f1c8f781b90492194a15bc89d0c96057450d859f02260c043cd921f155a234c8ea91ef14ea194c0b582b68603044c44e864b02ba286c54f85ef152e1fa452383d5027a39e43168a7482df180c2d7416d8f360bca089c4db14662a0c180816d11ca47c4089416d860a2ab406583d307de41f48f68653083229d439782d506fa21cc20f850d22720c2c095816f02da00d40df859b0b610c065418305155a032c1a283210ca61cbc39a8a75083e05ac180432191ca47c438b8320868b1c5c1828aad08324fc447291f106431f6451943058196136c541889d17fe0c0650d815d83a628ca089cfe9153d042e40b88c080cf0f44815401f8e8e007c0858a1f00ce2ce43cd832080cf042c50f815d155e1d1c5988b370e3617940898b2923da239447391f124721ddc2ab80670aca2cca089cb310e8e0c0459585e502ba2abc1f8838102262c9c83c897711a62ccc8f7859f02d6194c3e381b904931cbc01f836b24fd044e0ae8aaf06022cac1c08b371662042c50f83d304522c94124860d0225092616a864f246908a62fe80f10a2e39244728393151d044e454830116560574557874707a60e041f88b370216287c08985c10fee0192089c2d504520c14124829f004a19a4020854702261f5403343018692042e0858b36856f1cbc2d3410b82ba2abc00f810b071e0ef415b8b390bfa0c0459583cb164e0af41c18b250a2e239c91c834516662cc431985dd0aae04d40ac85b516510d1600f874706022cac08582b7167217f40ae8aaf057a2c9428b88e523e217fc2cf926f165e1b142f489330eed0c061e2810a856f1d1c3cd83c51655042e0ae8aaf0e8e007c0858b390c061e6c59582b7165a168c32080970c2e2cbc598893511b2237c3fe884106021bb45924301803e1d1c3cd8b2b02ba2abc41b83df0b162ca41ad8b2710d206ec599813503bd0ade00f87470f362cac34c8b310b1e10b438d88d925662352085c301165a0adc598810b16661c6c35d410b965a1d1c0ae8aaf1662163c2cf810a86030c0459785fd0f021d1c598834511764b2c15e8b24868b0fbc5998b8720f90c061f787470bde057455790af166641f447291f120322cc200fc301165605745578747068a0d1c599801f0693078450f4345868a0d1e3a3815d155e167c30e8746868b0c04595815d155e2ccc252874712462cb430e837f05aa0ddc34f913322860d1477381a7035a26647f6839d11ae0d4a1a2c46b08ee44949cf911886430784595430182ba2abc18086db166e2cbc362832107060a6c8a5836716510c862ad8b2686034cec3a3415d83ba2cac1808b3902ba2cdc59686990e8e1e6c301867d165e1b6c362872682bb0774595874706022ce43cd861d03ba2cac3a3830116721d0c397857b0b3a2ccc59885fb02ba160c443888510f6230c29e818f25350c063a38301064216745998b31068705749f883259f1a1772190c747060217f41f78321166605742c493f111ce23ac91c87f10ab2074422080ef0abd0c863a38b370bfe06749378b310bb22cbc38d86c50eee234c8f784d086032cdc1f78b2d0d320c04599837b06910c0659881dd16562cdc59682b70d3201942fe8fe50e3617945948321165e0c0435f877711a647bc28b81db164a0af450f43218bca0c7638d818a86032cc40be87470bde12c43ea92ab12324b0c0249201277e21cc32e8b270276405215bc6010e8d042e59b8b2d0e8e49bc36d8b2f0d8a141c8d3406783aa1b14597402f805e0ae408582b7005700ac0ea8300805700ac15e831680570894206806300560af498c83cf0d8e3814124826100ce0d9c18e871b03aa1b6218ec69b0ef21abc46c43018c8a20c437742f1822200da172c0250a2a059c42b429f837a25641a2836a84e30754377426983aa1d1c10386ee84c3075443e41a186ce1db2085c02f02160af415c8787113a018c01580a1081a068498c883106f61f0c12492d683430d9c45c40a180c60fcc58480a082170af415c8787021606843e1410b80c60f4c1f98411057a0ae43c383cf0056018c085830f0e2e09c41e984c5117222743bc88d911b64acc3df879d0d361da4380825f8e5e1cdc119c6e105c9042e15e810b25ae0ae4015806304e20f4c1788787113a04d41e486b1065e22e41e685e704660c2c165920f11a623743e081c50e360f9c134908884670af408592d707a60ae4015806304e20bc400383f30466097c14f82610c9a3e8c3ff8055011e1aa2178c3b30eea37bc7d1830a85cb1c3c20c410b857a0ae43c3810b113909c615e82b904e109261e484c480c70af415c806282170f3c085402b857a0ae40158063881e089444e878706b60f3c031838325ae042e815832e80c71e1c41887c280570ae40158ae91e523d1444d810b05ca018c3aa864501960304178813d0c7d018e7c5889b1e8a3ca410286c70e8e1f243a780630e463aa409e824920290bc679a8f3304923a12172c10b057200ac44d8f2915d24164089c11313a10a9e14f834282270a9c089410b85720af408582718f0e1b1c44e410b80560af43e182b91f16226c7a28f2920b2) (ReplayFast.packedGroup 6 0x224c00181e70316113c0f9845107ae034c00080d1000a0a34026937f0951000e06d800281a318040f3929d0316113c0f982bb207a0afc4498819000200442ec827901a2048a0c5c94725cd03461d4844f09ea1e6439780d106b60c0c0c581e903a62dd20f4cca50e3628342c983d1118a232c8d48b7316ee21ec125418b87c20f148f181e903f21b148158b8a81a34e249308cec800b170c2e083d702e610ac1c5878f25ce113c0fb40038b8617041eb80d304f2047426982c50b5900060008013253a004c2f780d104220f5c0018001000a034c0c5824909422674107845103e649dc224864d0621092632e939f25524b9a0c5c4a9094e0cc4228864d037606d41bf822f08924b8c18840d18002004c001800505760afc0f382850dbe0d2c06884a9094e0cc481e802c81a30afc00280010006004c142818b0c0209241fc929d069602240f380d10d2e36dc35186590cba128422884bf024613d43cc872f063a0a445ba8c430602323a18ecb77188a3244180cba90e250a4614883bf03c6236409a92b303760d6c3b442919882160433b4285903209220c5c001000a0afc23c8001057e004c94e80d3000a08bc401802502560a42068c2bb057e03445a581d7182503460008003000a0afc0c5821101a2327c64d82f7080a31ba068c2bf01a108460098003057e206445d41f783e60a340fd93a683e70cc4108853083170afc00080030026032c0f382490602206404481f9193e326c2fd8328803317941d640038002001415f80030026079c08780191916326c21286a90d3e163c8b688cf0872201c21b8ec10016245c0dd8625250100660eb8003057e07e2001c0130002001415f80ed03ce4a742ec801900062dd418e8b728007079c0018c8f0d3a1aa41fd858f0e36178436f91c28033000494e80ed000a075c1f085d903ce006435483fb084e17845aa4019878a141c362897b23c6236c1ad87bf03761c1c403869707f5000e34e836080030afc00183490026167c2bd800103f2326c64f83d10bda14947f4871b0756236425587fd0a72108c2128453021d000615f80030692004c00c879f0b461aa42cf817d0576099c082869d03ee2dd40f98b77167e17943f982f70e361f345b0818b00020fe45b980df06da34ac7c0827b050a1b4c381872483ef0d2400980190c26168c354859f000a0aec1a980df02460db435f81f686db049400941f78bda0f4434e80650efa236c3df870124ba1b840fb862a86a70d2415f80030d3a0d841a98c8e86c3141c36282fa86a70afc00185ed06921a7400980190c221e7c2d186a90af6001415d8fe90e3623640c592b3073e1dbc9fc876706b61cbc1b080df12ce048c4ad80a506a50d8663482ed1881000e15f800301a3075c0fc400386921a6400982bf0b3e02241eb85a3069200643cf80650c2618443548005057603441a2903d06c2000c13c827f050e21dc0b9838512b60db21c2c0650f1e0eec276896a86db167c2bd836d070a1c5c930876f0f3223341ed8841078a10021c2c66d08c21e821b6d09f0d2242cc3d04003868a0b7c133812309ea01d422d80d3213e1f5c326836d00063c1478b86f91e31000e23b91b120163dd427b853700050db68b191790df245da1b0c0df109e114c09185cd1095034600985a3057e00643cf859f0112019430986110d52001415d85e101be048c0fb80d1014a4cca1a9d32f15e503462d185e1119e184c43b83d70faa0344315827b110107de467903d00ea21dc22d884b088a18c40fb401980320d263e980128033004c99d80130b460afc00280190d52167c2f086df0696240a00cc5a30d5200621a2c465068a11dc22f8efa868b3bbc235915881c30a1448440058026047c090809701220afc00286a90f3e18742cf81b1035a069c1a2843906a615e41a483d701c10d2636f834b06910d4e2df90ba869702244854349a37a477c0a29184868b17bc33e8d3f0b8e4832193c5bf25250c962d390ae800b004c04b812101221bac15f811f068a025c076869f00260c9490e81a7035a06c42bd90af0d520484048808b0576099c0828439000a323c5b98c0d19223fa438d83d105ee0eac46c8c6909564acc1fc85790ece1744397836a800b03b41a487d703f60c9c22d890b236246748bd8f810a0e00121a4ccb909ee0d1e26584c71ed10d1615f8013064a48740d381ad036242bc04483d701a60382193cbd703f60c3a070c0910116174422480e0864b025c08f8013064a024404586130b5a367406987891f2e22442d343258c06025c045861d0c36167c4d441f983f22dea190c71b17310c1631293a0821f2e4408782b783a6004208ac1dd0021043e08a830101962e4408782b686030c041ff811486032e443388c950602167c2ff8681215e333c2de921f23aa0fbc2fe88d318ee47bc0b592170f090c065c88c95199222bc66788c719860c0463b8e7907aa2f7c38e85db19910c06664878d1052222c2ab8cc2856f19c45ff8ccf18ee330c089d2a31fd1043e16f8b910ce20dfc08a81d502262ffc15e83f1199e330c2918cc90b3e05ac26f8519021e06e20fcc1d703f109262d1889284570c9483e41f986ee0f8448d8b988277032c09d8b9882bb28cc0ae8a1b113a192c0898249083217ec15b822b0bde2a5c54f813d0a4a1fa40fc8a4710460f5415c8e7914aa29d484883268457))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc14b422391a609ca0f6c21f06ce2084111825f1afd008e5408023051e00ba011ca811c0a1ac4011815d116a1e1c1c082910f8609541e683eb0bda1c44907871d03da17d446988d9038202043fe82cb10660a0a148c2910e360cba148c29b0bda483c3ce81ed11b221a40e087fd0507106490c832e80472a0470286b10522008c14182cb05aa1f0c1b881ef065d0a0e3588e0515020e042f683f107aa20cc20c858d05061f0c0f8830b026a1c5c19789b10fb10a0e358921f11b21ff4480832e80470e0405e869b000e008c14187c306e21c746f4922f1be90a0e35f83b5037a172c0df83d507020fc420882ed0c1a24a43c48025220a059c6a681c705050a461ea831a84e73fa419741f187a6264a0ecc21f104d053610587210d96015a094c71d0195049e2cf81b481eb04a43f340df90fa087c34a40c7878a0f3c69240b7816e0eea05ec0bd05221ea205ec0c702ba089405e840f024e031e010863f01be18e405e83830fa20f7432285ed06b6232205ec64503b2031c0ae80bd01be18e401782bd029a23cc07a414d81be18e401780c702ba087c010836700021d5412a83e507a60f3c41782cb029a18fc182871b1cbe43944699277102a208487089b3014e1d642d090de829b037c31c802f01eb1fbc17b863e818f041418b40bd862e07c405e82bd0d1102f615d80df0c72182c07a87ef0b5623a440b88e523e21f940f885f907d2227c12a83cf0ace19142f6909b0fb21ecc4b286cb0d861c5c16582d305a2032c1e9830d026a071431f80bd018e14940a68753052e1ba431140f583e200bc15680f501e2057207ac2ad01de182c0098755079e095407a86e10f6e043c47792b911b6204c13980c90c8903d6009875501be18e407a8b068577004c3aa42ad81be18e4305879d044a057400987550be6205c47491ec850b4d2401740df862e008432281d30f5207c415e86890bda037c000875504aa0f3c16a828507a61e7443487ef0c7e3fa438d88d911b61ff44099219026a070468d429183a61912142c29b03e1049e1cb815c81bf037c0ae81270f52051e1bf8020824f049c0ee87d081bf037c09387a481bf037c3e8812787020df4975802102b9037e06f815d07fe0e5a06fc3ff01be07743d487a705e6022206fc37f03ba1ea204fc08b028d019e03380df013e049c77c4275830a3a9a12ec62909d1092613a936a84871a6c1b88768847715ec0cb420fa3e241e436c41ff8bde12c429041f384ce090c175413b831a06147ed41379d5605fc75c40c5819604dc09d40c38186031400f41338d462674354412da0c63c7c0c09016824f037c2348f10824b00dc35e93391d9d037e033809f08fe119c77d409f890612042e7406788da4d3c242846f23110146145812d20b900160288ec0800706749df40018002001409280030022037c2f784448007049410782bf00020e34002860100ce000c15d813303e6048408f893f013e16b427e81270c364be43c4935506a907ce099820f000a0afc00081510e5a0494312838d000615ec15d86a51a02385413f866b24ba07fa099c20f000a0afc000872d000615ec3548497088607fa092c2bf000a18040338003024a1aa435192a9092218c431792e7066a1e7c30d4125841e0afc000800500ce000c15d8133024a07cc108c4a3042107ce15f8001041e0014092844300220aec0018067026640f4396838d02a21a9470a85690d060862092c2bf057600040018067000a083c099838d04764cec09281f30f3e1b4481e9085066908ee1c68011086e1cb42ce8151087e1a0c35241f38c5622fc05280bf055904ce1c68121023e24fc04f88bf024e010c24c843a813f124c05a806f06aa027c2b48682824f4974008872d071a04140f981272252438488f91151eba117409941f3802204540f9412780221cb41c69115071a03b4294812708be447a108c0ed068a119428d8458841f000415f80030af6083c008837b03fd083e15f800507ae019c00180df26761f543cf827b06323af20ffc011022a083c0f981d316ea2dcc4ae85e30d8a065a0f9c69b041d06666cb938082b73a7475084751d4904ce26488ec80cf019c00240d1823e16b4243832280cf00040cc8115057e0aec0018001033200441bd8d7301a20e2c03381330b3a1aa40ff827f0502020c0f986c5041d04ce008815b0265019e6098b3f00ce303a107c1d316f507fe49c80ed0a0e074c28841f7a67a1b520f9d117225613247af41e98ac6489a0ccc2bb1ae6037c0018001057e001492e87d50716198c14081910f6238520c8c4970d5104ce0e98b6081b7077409940d1800204540008011057e04ca001c005253a0afc068800103ce0044001811f1b3a036c099c1d316e5036e00082bf0bb200440e986e116ea2dec36289b716f61b1483640d1800a079c00081148007000415f80030022079c45e40038006034400281e70bc2034e07686a907f5034600082bf01a1000e00082bf000600840f3801101a305441c6819a80a306440cc8e991d4a08ec74b400380020afc00188bc800b00044d7400380020afc300929d03ce187444980111032062c2288003024613d4002817525f60fe41a0819a800b4a7430e82bf1126000c0f3818b089e07cc15d903d08a2000400885c30b7a0f5c002819b07160b5475e83590622097409981ff00a1001694e861d057e) (ReplayFast.packedGroup 6 0xb041bf811304650b0605381d703aa296c38f813d03561b7c3cf901c855730542b84165835606c40b280a7013e023c0d281d503ae16042aa82c1027a070429a8a5b1a423cec68f8f6d06fe0bf419d81c705ea08cc20d85151e563d5c059821f07760aac52542c1814e06ac0d88165034a027c2c0855503aa075c04782c106fe0cec119841b0a2a3fac10f80ff14950b0605381ab14b61c7c36f9000813f029c06381b10356027c037809d008600f416380a7013e031c0d882c105ca0a4c037809d0086078411282bf09764582172c29300de027401e8043013212ec459916d0d0e4dfc33b42c783d608d425d82c711ee3ff2163c1c111ee3d9a11ac1d5046907ae04c81eb04490b160f08224858323dc149c23503c22dd20b2cf4b1ecd027e06380f70362069400980c7014e305433f814704d2155484f86df06fe498414c84b9013e24bc0f08232828f051c0ea81d720e1051e0a381e112b9051e38d823480f722cc03d40df9216078472c40a7818e004c0d281b10356025c04580df028e305405385d102ca0d2c07b86df04d309a41499167138246a2149c283191a45c2134d19722ba084c8c642618e3209fc8b341698c0213ea0b2cf9702c9051e06f8013034a051c1c3874504e5037e00981a50362051c06f833b0ba21874139878902cb03e46ce4147802606c444940df8116025c00981a503624a7460a91fd0ba203e44d440c7802606c40f340a7a3fa48f41c3409f89c6455a031c44d075d004e00983811502051c009c0630046004c1c180208027018c011801300c6008c04b809f01fa069405386a90f4e05a204fc0630046025c1ad807f01be21e4692867502ca031c12a88b3049e202440a85f3063e1b8407791ef07ca47b4040860f0596182414984ff096e027a06fc0630046025c1ad807f07c209a41e280df043e0982134c01910990986200883f101a22cc12740df8032214a031c895020a0e0c00a889b04d209840d58063005e2d0410f8fdd05823d0408481c101bd0b06082803d26020bc47c7426987060054134426184c2008a076c47b01d9021604280ec857f142407642bb8b3203b2156c51301d90a662c380ec852311bc076428388ce03b213fc46301d909de23f80ec849721b412542238bf622220f9c6b903e504ee1be8222826f04ec09b42738b3e0c92115c3e3045502261ff8088849b046c12641a383462712138c3ed132d09be2f187ac849717a41254057879e015a136c3d1121e483a12fc2c100020b1a12cc59101d908d651681d714f908ce53581d7144908c651a81d7150908b60ea8b7a844b07545b9421d844a008a10dc69b09d61da2107c6c72199000e970800283e707cc5f041ed8d0e0f0422d419ba5ba07740ccc1d3144d056e0dd819b002104ce0998214821b14dc5ab40ad81da02b445288ac81e3198c3d840e5856a1062071ca9327c5021e04380ec80cf129c03380ec81bf005444d8023003e1bbc10380df081e00dc1b881171f2209347a140df802a007c3778207078e00bc12a889b0046037c1f8838107d600dc08b826d101e1fac40a8081072a05640b581d10bf6155206fc6ef040e226c1478b4101be41ea023c035008e09fc07181bf015e16c2061c37b2055030613b813f04de2b6a056c15b015a3fec2418ffe815b11f423b900a8143030c5c580c117b100ee2c98a7c802b02843ce8013004600541388371017a1a6c01d838105720f5401780e501e20fc438e8199021a02b20cccfaf245e3eaa086c6090e3a1b843cc872f0486083c462403b8026008c05e826100760ae421740e5802603660ea8022815b008c34d827106e24dd49b880ad2252144c287811701da08d47ae80d905c902b6354923f05ca02cc056828d011a3d8408b912c80770a3c00980230d36087c1b388fd095e02841fa831504ce1824904840f0c120fd401d40158026008c1338383057200542178261043e02f407284af07ea1824904882a81cb0ae40098023085e005447e8260802b0664009802302ce00bc42a841f017a08743978015095e0fac373878311d2205c3df82990222488200ac013004602f415c819902ce107c050838310aa01b434d860d207a0fc488282d5001600543c587890e52140c07285d5111e366408681091d0d0666009802305720e0c05083d5033207b4111802f02d6058c05e85551af612bc30682310a1a42143c4850b0296193408381bf02e507b60098023057208b41c183d5085e098410f821b03da12bc1fa8233017a155434d83670e6e43848738fa71b663f343428cab04b2247210dc01300460ae4078842e833323ac3f8801300460ae41c18199005e088c0ac816b0aaa03c41f5821a8463008c34d8231069a238c31886250c5e0cd425787330dce4762111c2d507e210a20ccc01305720e0c1168223005e08cc2aa80bd045a239c41288e523e2097c34d819884bf21f47f488528333087c1b3873721c222c447d82cb033108ce009802307ea00bc05e838304ce181c4388260844707b400984af004507b60098023057210bc13088fd0179028611280130047008c45c8e0515021ac411180a107061f0c01791d50bea0b3490f81ed11a5028645c8367005e028410f82330f862e241fa88451aed08ce01791d506ba17d49ad878684472a043ce86b1004622e401783e7043e088c40a882103da26cc1cc872f0e6e)) (q (ReplayFast.packedGroup 6 0x25c0ad414d8002053400f80190bde0af400081d3158e42bc5d68523175d053615e814d0bda17945a2414d81ea000411286c700361b8400c840f0293079c31593630287006415e800115b6047c31584b1207a02f470a40f580324cec07a81490286006415e80010db609440a68177176a1a6c41891d717fa1aa424e829b0b463c940ba8011030a419a0bbc14d057a000412886db01ea05240bb80310e662ebc395883105362fe20bbc2bd029203d400086db04a21cbc3a6825d0ca60a6c472875123e247a438d871d069d053615e800101ea05245d98c2d186a16dc08740f582860af400080190bfe167433e86a90db6094407a4149857a000400c86b304a21b6c0a1814d0022168c0a486a9126e2eca0a6c0010032089426a86e1057a1acc128814d03a62d0c34d91f312f505360e98b4a82932ffc2d186a9126e309c08780cb0fd22d2a0a1c61d0031042e7fa813e81eb22cc8eb40f38bca1882066cf930ecd02f65498b030012207a048c44d10c9013e3cf867c805f0f3441a40218b464a7437688928033006401080f305aa02440278001017a23bc36d80cd1a4a1d5c15e83d3005e0df42f280f50c121c6c176869b0eee1d1485a88dd049620f207ac3eb017a16e43738bf5135a1cec47288e9072647c440b8777052e1c5c11f89fd25f24512066c001012223bc36d8059017a008407982d5009e17941e7877d11b2236c46e87fd1026050c1bf810b12be4bfc10280f507a60fc40f880cd0e2204d438b814910d205340ef87fa829b179443a881104de083a0a4c5f710ea1cfa085c001012223bc02786db005e042a0a1c091009e0f3c05e80c3002103ce04880010db623bc079804f021702f43d3871b0d3647a481991d680330f8400c40f38122013c000802f017a23bc1f580f302861d5c3b685b9043e1b9c5fa89ad021623a20a1c1430bca1c442fb4143879e09541f585e302861c4495c85d3112e2284433814d11a64c94019881504ae020437280e68287204c46d92b881e7000404882bd11de1b6c1fa802f01e61db410f86092412441c20781a121c503ce027800101220af447786db004200bc12a80bd0bca0f3c3be88db1026257c10283eb11a6020416583f500b20f4c99286e10c1234bc9048799081e01549cb80cc81cf17cc16882d301e5024604880bc8033006402740bb86ea4062048c04f0002088c05d86c7003e02442dc80a981522fd2048c001047602ec3638d25009e088c01080e707061afc147822507ea1c6c80c88d90ffa4acc048813503be20f4434860703421db490481d881230a3c000869b0042182404881bb0af64fe43b3876d0e5e0bb2048c021000204843568097012205dc27340e78d8e060a05dc23b04460004112804f0bca1df446988d911b647bc95987bf017634945fa85b903060fd4027802107061c6c34d87010dc218244008799023e03ec07c872f0c9a4cb43b340bb84460fac111804f0bca0004112877d264a008400082250446013c2f2877d11a6236c3df881312be081413683d304aa020416580bb01ce1dc41fa800707761b8446c92b3051e1c6c9a586090d9e103c400879904360c2c08f86b7272e08f2073d3250dce1cfc0e987b481770f4c2f2877d11b6204c97f80bb12be081446c87fd051e0e0c184830b02960ac499287170292052c09a86e10dce039c21192010a8210cc29287ec81cf12c427280e7064601d40a142b187a61dc41fa88a900b20eec27392010cce1cf4392863715d509b6147825e8477088c14783ff04bd088e11183e1005e000402785e50cde1b1c1bb82e0844700bc0008225009e179469286750e821b1c90788d323de03f43e5860f07de006c37087b7056105060d981b506b608ea027c02100021d3c1e780bd0d8e001c02782bd07a600bc1f5822304aa0fd40a0885d0db625ec2e988d311b64c94102808110261b84304934b05961e6420780cd0d9e4e5c02a4141809e000405e802f04460fd43b883eb00420f4c15e874f0d8e001c1e786d9241e22ac1369325040a0b2c37083bb0c124d2c40086cf081e0502158c7f520fa183a155c1d7003d08961e883cf003d088e3a7884905621c420f5cb75097615ec5ba85e30a4a07ac3628b7a83d72dd44ae8dbd0a7106961ea8e78813f154c21640138362004c04f840f0c39044e82881c71f8104466cd815c814f06fc0de8514813f004c0d281b1013e029c063c8632539029e0538113018e06940f582230aaa0784112811116c20dfc5a892d511b61efc5bd850f12a504460af81110f260a4a088c11102123cf2111c113014e088a0f5c0a7022607ac111c293144e0f8400c41eb818e13bc05385550226027c00981a5036207842af8495052616047a8869b16f5044e0ea8112839724ec94e411383ae031c08984ef0176029c04f8095034a06c40d582351af215542c089a714b60dfc11981cb02be12e48218fd5195614dc17741658bfe123c1554113818e029c04f8095002606940d881ab0226123c60a867f0aaa07540eb816514b60dfc0e5c1d50466155411a843f0b0232ac25c416590b608d42c0813d0cf5044e0538235018e029c0f585eb013e004c0d281b1035605940ea81d70226088c119837f028e296c36f813d20f23cdc7ec901111a613040e5852e844706c42f581a5044620642aa42238b02057c11184c11e7d044e0ea80a70462) (q (ReplayFast.packedGroup 6 0x60c9f0414d8032168c01781b327ce1cc430080fd0d1a4a143cf814c838b10e44038220823300440d081b902b604ac0bd80710002046409141998332061a0d0c011033b00bc12f80190b3e224c37690ae8333075c0c641978372056c10a812b2341063611c801f0d9209020c3c02f000207940c38bcc82ff065c0c6817f1d6d065e13a8fd6830f1b1c366810e8237469c8c593e720a5036e8e390ad2359036606c9175235a108478a40d981b245ac6418ef481b3084c0768f0e800b00ac2f780d900220774002802b0bde0364008808707e20f4c1be93370146104430980d2810f4b740cc4005805617bc06c80110236021c3ef84370cd6201c07b9337030e0cf400240878022000401780db032e12ec12c80871dda048436d8676823700ac309802f0bde036400880db032e12ec0ce811b0ad241240bf818508ae400c9a38ef4833b004419887df100e03dc99b8137067a10720cbc1d303ba2dd208dc01101b616fc8b5915f21a61c6477a917f1b4616b41b2811b2306132c7b740d98056167c43480d90c3a00bc3cf40d98056167c0b585bd0b760dfc2b881b90f8e01bc536402b8056006406c415790aa1cc4286402b8056052600c8a8082870dfc16a8999073a26fa015c02b03b60064011402b8f2e005400f8019004600ac1614105820a0a1208ec1512021039e0178e050022039c99d40f380ea07b2073c79b01ce00bc2aa811d03aa0f440798a14823b00440f3857b0aaa03d44d593f111ce4acc55e871b134903d60ab802f1369039e0738aff03ae2b12073c02f06e5038e17385270a9e152c82540dd820207fc315852b0405035e06b8fb51f7a09fc7e240d781ae3ec470f8fbe81af27040b88fb6819b1aac10640bd807a34ea05ac1e1045902a608281d5052502063008729258a4afa02ac0b500a9015e22384f10c5207f202ac70906a900be066802f00ae02a436383cf01ea095400080bd0db60af400c883101ae103c06e8985241e22ac4ee8c5911a60814104820b07d6205499280810dc61b940738c790c1a01544eb811f127d037602b869b019a00bc05486c7017a03d439d8b9281af1a6c8eb86a925ee248c8f280110dce030c66240cd805e015c05486c7017a006426a86e10d361c0445b91f1241e397c5c5402f80ae02a436383cf01ea095400c897b11b6204c3df92ff005e25f406684d50dc212b2066c3cf12f6236c3df86c710264bfc46e90c1095a1b8437389311742092c5cd40a98002007c05e805701ae03d40668be101522f62066c0190002007c06b80570d3602f43a186810e5e15ec5ec871b019a3fa206bc0570d8a1a6c07a80190002089400f897b05f6236c46e892d0f7e1c0437086e709aa24c45f6824b17cd02f600c80bd2675032e491897c817b00642f7879b081e0af400080cb0216047409084b115b622fc05e92f71385032e0a4801880af035c08780f50032037412a86cd2572236c409802f01962e9c3cd832100ad032e06e80d7021e03d412a85d30d9a4ae446d8813005e00641e7820701960f4c46991ef00021b6c1f68289173e2e642fe91ed010213445b682cb0d5212ec459837d01c645da06ec0d7021e03d4000801901ba103c3cd8bf307da2f9409c8beb028616742cf86a9097622cc008837b010e445407b8ee28287006400080dd0f362fcc07a83ed17ca04e45f580d7182a050c00881d3003d050e2ff8225203217f446991ef1f4a194c8c08bc4827341f447291f1044a406206ec00101ae006407a861d0af603745f983ed17ca1b6c08785e90e3604e45e2829b01961b7c919837123d245448de88d90702131c3fe8413002104e61b387350bfa4d4206ec0190c3a15ec000874307ea1cbc00f8be50e364d5c1ad837108220f4c06540578bd21b3412a87ab1cf6015c46980c9102a20845d382070e861354065872f0dc20a6c4b98b6c81af00642f780d70d660af4000933b0fee12c420786a902863fd408592f901b902ee09c80ba81af07140d0840f00321acc2f782bd000218042588197163a06741c886a900ca050c48c80d70215065e0d081c5081e074c00c85ef253a15ec35982bd173e06741bd8b9906421aa403288b3010e17940cb8de9028607fc77186bf25f21ec448f41c580321acc0e280190d6607640e98ba683b300040e9822501e62e620e2cb231586148c58b41a1a67600620c1c68d09ea116c0bbd3db02450536191930681eb0af4000801901ea103c3cd814d176630d40bb88b3184e1c6c72f818311ee236461692b30ece1dbc397873506f60dc46038ae511a2032a0bbcc3502ee130c6168c270307397c91593f082ef043c95c88d323de309c38d93f1185a2d2c38681350272165c00840dd81ba2c0a0a6c01901ea1e6c15e814d185200640bb85ef057a00043cd8bb50d8e0f3c4188bfd169a426c46c87fd11a622142f680c30e362b9c8578c2f24320eac2ab81350956302405e81f082ef00643cd82bd00022ed41e78b4d0d8e103c0bb8c22829b03d400c82bd000208940a6825107de2b2c37081831686007c95c828911b62d1c3df81a083070af400082510032426c46988db23de1efc9f8818317562ebc0d0c93112f9060e15e800104a2426c46991ef0ca61cbc8f693f1081e101c0bb8c01183e20c40e98bf70ae600420bbd09b11ba1f0446d87bf0bda0064064897d03a6071400881350b46) (ReplayFast.packedGroup 6 0x48ac04d40b78bca008c00f81d314122ffc1958a36814f0f6c1fa83f1149228e42fe87350f0a23948f88a4101373fa400f4091855628ec520809114920fbc09c4091812228dc0118bff003e282411280ba8123007c90f88d90ffa2404520408b8976133a041c543087d01f63cd8d8080a31fe436d803080670f4c0118331006601f416b8051061101f603083d3258615d2030c5a3266d00ce1988023005200cc145804d27f610fc32e879b019900ce187885b02b500a6014833105aa0df41e990fd03e100a6306802300520244019404783964db4498403385aa0f4c03286a900661b6c3fc80b900b2055c152903c8067008c14d86a900ca00a42a2804702ba1e6c16a83f106fa0f4c16f82670572366c03e8083016e0eec69e858d04f633b40a9871700663724286809b0ad614ea019c25302ba1f74701808b212a45e48ac8f691f6e194401981f50cf20182045c08b1efe3d347b88f2d0cf2195c030c0610895022e2668a2b1532293c3ec81c30dce09c44694083a07a055a03ec0230536011c16a837d07a61314140888f01160162014c2d506fa0f4c014808301c100a6014887306fa0f4c011829b05aa0fc4053815b0b46004484f8c4b19fa07ec16e841f00fa340415c87f8814f0df41e984c505aa0104378888f037a029c83786fb10a90386011829b005218341be83d3098a011c0ae82d5016202e4140888f1b36054c045cd6b1c0e34ac2668f3880530b541be83d30052020c04540b98db61fe40a9408b81621aa4045853b14da4e4c03688548117022c10840b79c46381c6468e348107020c9f140b18e12055a014c0230536011c3cd82d507e20df41e980b10052170c30983bb1286183410a849f00de02dc16187c50a0902de15c87c5027500a6011802905721fdc89d92fb027500a61e9837d07e20b54011829b0f36011c05886db0ff201641dd802913fa097405c402985aa0f4c1f883bb05361e6c1be80e10c4e097420f914d0052099430080b681c30b541e983f107760df492080b9a29a0b0a058c55507721dcc1db8035061602c436d87f91a6207cc399803104ba1c92058c28d0cc20382023c79b05aa0fc41be83d30f5e03a49509149008e009408382b925b607c418580b10b62183409d8d3d051617042e480650f8a128c81e850d0ada097419f405b8172016a0b4d177044e46ba0a9c15302d2466c64691ae82d3051413f918a82a745dc8ad871922c9050e15682bf021d048e3fc81d50319042e085812182ba047e362809882170b1436280b481fb23dc07540f999da16c202dc05b22c903ae11a829280b7462c02d8f0681a3414c0c28f06817302e464690d31de102e68ad84211df9025e25d916a811706b42d4404f9d4a1c6474f402f809e00bc21081451dc5013e8888edf00be44a2017cedb215a445200ec07f042215a40c28019a0a21084822400d8976458a000c00d03ba00040178225001a00640fc80c316e900660e9800d801a00bc045802f001a006400e80970c22013a04bc01926760032044c5ef02161f5404486ea81171f2c12f408984d6002c22d862a803b00640f3800d802200340458089003900b629d90270389007605c8001012e048410a804901d60074016816b239d00b605c8019012e04840008ae9042a012406883f701f203ac05781bf00ce187401783d90f3e1c0c3b892e502a600b2068c02f04bd00b6017802c812f00bc12f80fd0246025c0ce80d081f304840cb40b983661aa2044c011011600642d186a90032167c2d188b3011100b61a5802c8117003400c801100020b541bf80f9012e022c05c859f034e06b407b814302ee1b6c35488b3033246bc8bb8c8d233502e60458121023e00640008c15064e02e42e8864d080502e61bf82d5017218ec1d483a10de2067c70840f9802200340c1837f003206e40b3815b0c9a0c9c0b4837f0372056c0a5816b036603e20c1c011001a0dfc00c85a30b3e4cdc16a802f0d52097c108817787ee1c2481c92fc81f31c2400c800102ee116c30081830d2203e41bc835482ef01d40bb411b9f86071c08d4141a35e108478b4119828a017c783400d8022046400680010282061c0d786cd0555027e2f484bb0a4a027a0d7c0010022003408c8141030e0aac1e2835b07c2100441d91f11cbe075c5c54141835e06c400c859f0352168c2bd802f03b205045bb81eb16e5050600081d9044a00bc2f6814103be31a464785570e36336c44341df805e17b400088b303be31ac0af86db0d52417a0efc52509761c6c3bf41418bda00bc0a08c9683b30d6c0eb83e103b224145c541d987c2179417041418e3622cc0a0400d801a004400c802f112642bc376825e838b07140ec81710eb63c4a0eccefd02f24652010c5ff26f2262c33f400d82320044010800c838b3c5c8e08291233500360178013001a10e40694021803200440178020836700bc00c80218042097a006c00d001608bc0da864d070d06660008198816f02dc2eb41a18842320c8b7414d82b6201c10a41198022068408c8097023e05340d380010db61aa445981b3031a32e20d9c0010db632e40eb8186829b025c068c02f0032034490e4089811200bc00086db06961b7c0c391d2823300440d080190232168c0a686a9038a08420a6c02f04be004408c814d1a2e00bc12f80110032068408c85a30002180407e81838246)))) (q (q (ReplayFast.packedGroup 6 0x30a010c1cb03ba024411d80130002008404a80ab092a15bc2b89397033e05ac023830f1bfe089c07580df201214cc8cb4047808e48fa010c1cb00d608e4048803f049608ec0098001000a027401080410d52032443f406b8122004c0e5806b26b201bc047806d019a1aa406b81c72099033606680d31c3e08fc87540d3847e43c2066d10f1c3e4472061c23721d5024602180910cd6000a048c1dd03960004053814f0122428c850820910b61d7c854409183ba072c00080a70846004c061911d0122082442d875f2245030e0a78001014e010c06180d3013a01b406640d38186053c0ee81cb0002029c0b2823b02d6262c066c23721e5030e3b281dd03960004053814f2326082442d8761232d029e021806f091e0272031c0a704ee018a053c0a70506084c8ac40a7a2c627048c4406380f605c470f9154808f1aa422681cb03ba08ec2b780470cba4e02023c1cb00c6011c7f680130942034a023c1dd039608ec2b78199067600fc02382630d521454250404783ba072c11d856f272e1a1403180470e961c5435384a100260c3c18683d71a25018e0e581dd029608ec2b8819f00c6128435440638cba000a023c1cb02d608ec9e8403f83f205dc06681f9014e09540e582150356067c11e93d9007e072c11d81dd014e067c2b8823d0d2207e40bb82270db60ae403186ab1e8e1d2a01fc1cb03f200fc023817701860b1201fc1cb000207e40bb809301d6051c05580fd007d02ae0e58046814f029c33080ab04ae004c0fc817702da42f436e416d97ae095a053c2570026072c0db81f902ee029c066820d093e09a40b6876300f502ae0e5825703f205dc0538001019a096c11386db057202ac023886f03d9096e0fc86df04ae004c0e581b702ee029c000825b093e08362b6820c84b71b7c06f820d0e6209a212bc1cb03f205dc12b88592506095c0fc866302ee21640e5823b03ba12349c0856e84af072c0fc8177042a19643eb8d4b0d41095602687e084a71aa417f837f0706004c0e5825326f2019a129c1cb1d82000407e416d84a60954141816c84ab44444e0911a84a744748938c8d222500ae12d802a80fb01f40154127824e00aa010c02100550186030802a82cb059401540c7818e00aa040c0810055037606e802a84a3248c015416f82de00aa127c4c300550306060802a84972c0c0154243a5d200aa120d2bf005507fe0ff802a847b09cc0154003800600aa11dcc15005508e6193802a846b224c015422d853a00aa113c68100550896498802a844726840154221903200aa10fc41700550876375802a843722ec015420f8c5600aa105c8bf00550826937802a840f1d0c0154205a67600aa101cadb005507f626e802a83f342bc01541f597fe00aa0f7d223005507b66ce802a83d7157c01541e7a68600aa0f2d2e10055078e94e802a83bf497401541dd8bfe00aa0ecc6110055072e2cf802a838b167401541c38c0200aa0d9c5a3005506be301802a833b1e6c01541998c3a00aa0cbc61b0055063630b802a830f185401541838c2600aa0bbc5ef005505b6109910e82b7320c8e0414983ce00aa0a1c14302923c340a28f1c8293017c21091b2828745f477990ad22d104f601586010e520abc3154087810e283a044c02b096217bc300808901824f247fa826b1c7104ee3ea802a820b0df402e4047808e00aa070d041209609fc82840c98286032404940cd8fae4dfa05fc0bf0c6a0852065c8a500164952053c663259d018e06580a700c603343cf80050b4205ac1f8851d0f8e023c04a813b137e0b6c0aa40cd87021e7a031c0050b42018a053c0050b4205ac0668745075e029c3f140cd8f3a032e0008005043a168430e40c9925a050c0ae40c3857e4bc205dcd9b017302d40ae4023897600561628092800b00540118005215d008e00a859f000205ac01181b928021f1a011c0150b3e079c0b58013036a201c06940158002008c0a48015020902de6cd8128814f0e040a44091a23e053c887403f897645c2019c15d01261b1404c80230066024407486db01923e243cd8aa10fd229a4014838314ee0d9c7af403382ba024c38988db0f7e2364959880b0d8a02640538aa10e3600fc534802905720e0c53b8a5700660d9c34d821f27f225f43b5824f0af6106403f8d4a807f1c6c011813d03c610642cf862d14ee00fc3978242814f008c3cd80ca813700440ae80930e26236c3df86c501320f4404d80c31541026e60c80228133057400dc3d1012617ac362801b0dc2024c1e8897b11a647bc3f5865301321ccc20c409983a60044329872f0046167c04c81591836260a04cc02303a609cc008403f87e20e040b5836b0f8e06e401f927e8127026452f809314f628ac011809b15322ffc15b409b8bfa28ac04d8a6f1f4a23948f88fe91521026e04c8a5f012600a453d40998132026c00883cb02ba030c548409b952228ac011809b14de0f2c1c0901911b21ff446991ef07e20b7c480841902da167c0b587c7153206e4329803f0e5e15fa04dc2cd06be07bc5154091803e0aac51d401f812210645208023013628e40b68a4907de17f438d80b711a647bc3c2872f003e029c20f81d302d62822053c01f0046290404d8a3902da29241f785fd0e3602dc46991ef0f0a1cbc05381d31412167c0b5838106d6244a05bc7d9003d026e05b8a4923da) (q (ReplayFast.packedGroup 6 0x12c000841902ba004c0298149005200bc00f82b90d3601b489a837114460264534406d96364bdc121401f8126007c36d80e90ff23dec2db81f280a701040008419033a05bc0fa81a502ee1b7c72c86db0ff2014a017c149005d019e898824925e101360918f7a80970104025814900da078c12885c10b860854033840f08a206ec0dc812b009a05540bd89430b6101b603680410292012c478821480db012c03340638c5240ba025c04b0d52062c0f14053805e4722025c0410d521234113804b04ba04ca025c68726fe010403181b900f206ec095817b0332103403181b900f2078c2e185c1029206ec095860d0dbe2bc40aa804b00da014c146800102461532036c2a724f5018e20781988083010403186a880d703b472c4063808201ac06f82248083038402080e1004211040e5806d00c50106020806d01ed03b60ea80ec81c3038420781cb033103b638e839a81c3072c0a481cb029a072c036928281bf1aa4954865d0445034607d8240818b321c65f8748815b35f4108408f82ee12c419f820e80ef02144598f1080eb34ec1054017842a0d5c898400f8786003c3ad87191e15003e77f90ad2319002e467887702ee005c196920b01a6003c00581e8809f3bd4856917e806f00042aa403381c200dc019903e806f0514646904c806701d4070402f8b021624008803314590076056801d26aa01dc01780010ad2068c02781cb119e00dc068808f0396233c15692dd03e20312068c8cf011e0ab407a40ad803a4d5403b8569005e068c02781cb0002233c042808f80ba07c404840379e0a00dc0928245067a0342027c04f011e401c869900a80ef16a4030c061003a00bc9aa81a902ce233c4718e1480c3007403b820f000216a40d4801d00ee4d5419b8859039a018445983c3015a04a406492c90ded02de0e184f8811f013c05b90ad200901de321885111e20654101882d02ee1b5a017c02f003a023c03b40ad800200749aa88cf015a068c187408f811e072c98740d389ae2162056c6df1cb204441e1408f805e007411780778872482c09d402f800200749aa88cf0966012419b88e109b24efc3128065005e05d40d485951c2900be9df88cf039615841d883a31086369c188807707121c1200ec001258e08442b493cb0422214441685690e121cc40e78079279a01940ff801d019200bc0bd8157213e22cc8d88f05010a3962017c2110ad2214441687090e62073c03281ff003a03242aa8207005e050c03c812b015a063c0088163056a22cc0428f04803b08442b493cd0c4a1c24428801d001e04ac0978e150432085c13e8c4a803b08442b4855510a21cc49e6862f0c4a050c03c817b066a023a00cc01d0032017c8569040812f037c04b80d321a63c7a06fd1b523221d6c78740d38e32025a068cedf1dba1c6477140cd8326452a02dc0d1019a034c02d40d1819a034477e8f070e323c5a068c0d1215a434c8cd40d1a35e1d6c8c540cd81a2033408c814081a3033406f80d101da3c1c1098f1303063c92076c0cd01be03440768421234e060c8dd40df9a06108471d40d183c64c4402c80f301a23adc0e38e9281a301640f180f3019a10842bd86870882046a066c05901a2037c08680cd027600ac024811324d203f2089c02b096205dc2b18016821b3984706865d0749033608680df22ca068406891772622033406f916501a245dc24d8fb903424c440e39046819b072c0668010821b23c406f80d108aa04349f3880701ae1f7c809818120bd04363ef80fd82b646ba06fc0d11de23c5c069c65d086e197421e813a81a3034477880d31e2609dc78340d381a615a406f880702fe035a06fc0d30aba340c02c81fe81a7340c02c801711e1034685680d3021a0344478805901bd034607e90ad0ad20342086d0ad02f2469a07ec17901fa233c12390be81fb42b402c80d71c7603f4084c55d03fd03f602c80d701bf38ec00bc13b03fe01249df86290c4a005c29640d78022072c47840d3a15a4592066d047030a3bc2061c49901ed02f60d981b6809f013c75040b78eb61c6475040ab919e197c1084097a33e42b4780407f80fe025c78082831e1d025e6418291232101fe8d68f1521a6466203dc92d012d00fe03f894f215a04b2006c00d007e07643eb86a927ce000496382110cc607da03ac719208900767588eaf028a3ad2006c85900021b6c006801d0d52032408980751f66366c0ae8109050e3d9203ac27f2096071c7dd401d8192003401f86a9042201a40518a6d1d8602f40d8803703f60c3c00e80b705c6402c8b193b5021900768d88261231900363eb86db0d52007400080c910b2005405d800d01d500760008441003a12f401080a2803b0324354803f00ea072c42c801111660074782407581920674354803f03b21c2422d80750572122427f86b50daa1994092403f80021aa442c821501460854031803f00de1f5c22d406380c601ea048c19b141d023e399804680db01ac04a80210882072c0ee823b044e15c40b581dd031a08ec24f81e50d5615ba035c0210882072c0ee823b044e25542b84047846207840ea8b7c8083072c0a44023804603aa010c0210122010434b80aa808322cc010c1cb0472024401f824b00020084020916301560322020c06b0082011a035c06b092a1aa2035c1cb03ba08ec04880130ade15c4887908f0f72) (ReplayFast.packedGroup 6 0x5a200ec001003a007c051801d803a00140108697012e008c78781451dea00ac0088807026d00ae6878697005a025a011c0050d2e019402f90ad22d639140158005004500b60028065005704242d4402180421aa478f402780060042010c7390d52108400e8005009e0084011c011100e00fa010c01d000a16a4737809700ca042200ec07f01b200740108023236a320c78f402382f209dc787402180fe036400e80db1e29007600e81dd030e05dc3ef401d83fa032a00cc01701cd003e04d8a248013076c0e98a2c8007070c0018009273e05dc007848b0319003e00580650006002400784b1038605dc0c680190b52233c43b85628013000c0e1817724b60024037803d003a124c0c6401d80020272004c001003a003c0048e15005605dc92d8205050e0b2200ec1770056000c0e186870cb206240c64003841e002c001802b011a0072001c00b041608140078149004206440018001027a009c9db8e14800705240c880010416002c0a48021040a003c00180351c2a04f49db400382ee04fc105800b0292008400780031fde3852001c205000605dc09f80490046082c06e93b68047082c0058149004208140078177086202ac2d48e150c924eda010c177026203c409f4003838605dc00180050319000e10581bd037e001c35f802b02ee04fc024802500d201c4080820f040a210c6ad8021033a039c97c8002804305dc00386bf027e12c40de81bf0056012401280d101210076105817724b604c410840198002029a007c00f207a070c4b1400f841602941074009805600240ef400b8292001600281b30d520072002c00103661aa400b80b9000a005c05c8d9b0016005c3cf400b840a03248da4005802e004c002821100161bcc05b820f01a6032402d86f7010a0482005c017028e003c0e6920126e2082a002c1c300460014032801302fa1c2400c800b01ad00660028d9b0026006404282ad1e09006600b8013028e00b400c837f271100662aa80190f76075c010402d8dbe45ec78d84210099008e00285550532004c0dc81b500ee008c3848ec105fe02fa011c013002e0a5448b8149023e00b2002c013002e072c09380050372094c1c3402182be29aa009c0230292000400b80210046005405c869b005e004c28780c70aaa03ac0a381210b02470c0fd91c08027008c00981b7005e004c89892f1060e24e46be869306660aa40f6402f8002008400980950046007c2a4806304764f442aa802f01c6111c121402f80c6005c05c80150a1e090c1b2881d088e04842a64021805e110401080010046052400f806f114a1554006801701760a6408591c0805f1aa400f80230292003400080f702a6005c0854023800206cc0e580310046030c021851f00e9008e00080170366019400f8183039600bc01980bb00460324105925b005601a4189803d25de093436980dc8047155471a91632312008c2a8820b0056083c02b91b2805f01bc0d981cb0e1200040d8809d1e6200f40ef80c91271007e0008205033206cc0618017017203ac03d8014802f00bc00080170366007c0d7819d03ea01f436f806b07aa065c0bb80c90db6048c8db401f800201042aa802f003e005c0d9804b00a6014435488b300c2107c1aa86df00d640f483085512339014e000801f002e06cc02080530112014c00b804104ba06cc354804b005e00040628123086e016c0d3805502a5014e00b804104ba49040d986a9003e2264025802f0002069445981d900c2014c0648437009a02c4056885480a70ce4047820302c24b42028c04b07e200bc000801f002e06cc020836b0d5222cc7368e6b23660324029937100cd012e00b804b036622ca025c041002e1d340008051003e06cc02c937526e2012c7368e6b00ce03248d94067838607fc25880d50439016600b81b30d5201043a6800100a239b473591b300a7000400f801703660324105822d0225014607281d5059d00be1c180170002103c0d988b30dbe01ac35491de803f007c102800102ee012c00b81b300820ae4207813d00c2030413588a9005e12f42d9845a809b01ac8d8404b802e00c60d986a8805f05dc1f9801700820f4c1c18b890572398c0ec84b112d5007e15e8017036603240208555043e0ae436d812300b6069c0d681230db6014c829900d03e607240e08139014228b200bc04100960004009801f0332089c203840d0292078c2e08017019200bc15c86db01d203fc28a829f0e9a045c091804d1ebe1d74018402f8292000400b81e30bb201042aa8227003e00bc08787cf03aa2d2c5d383eb05d100be28781d517262e2c1148b42802f078c2e181490332103420382270082012c0008013002e00f42779275010202bc0f68b1b0d1a016200bc1490332103411380410096004c00b81ed03d62c6c0179130802f078c2e185c10332103420380410096004c03380ff055e0a8412183bb0a3e2c6c028801680cf078c1138041009600049b8886f00da019c121849f25f20792033c04b00d2078c0208001002621bc113806d0332101c20685c3020602cc2278059a26217c403340538db603a40918f7680a3145437a812f017900be01786db0d160104000805107e60a8c3a687490e06048c02c405180822262017c0410572226200fc2270292007c020804b000210640ae874d01ca014401782b900da1a6c8e2401f8082))) (q (ReplayFast.packedGroup 5 0x5c0088343000d0036000800302ba366c00e800d0d52000400180c90126057436291ae803b007c00e856b000205746cd86a90002001c00980170006478401887350052003a00fc0010026000c00b801102ba007c15d86a91b36471a00fc001000e000c0ae801f0043006c516401f8002000c0068013002e0044049815d04b212ec00f87f91b3600e400980030fbe1784018401f8002000c04984bb0026005c008825900b603dc8b740138002004c53e802300421554001801f0022001c3c0809302ba00ec362871b0eee236446d87fd10d6086c01240238002004c00180930bc629f2010c0010026000c00f8011000e0d0c53e401f800a001c3c08234800f00040038021002e000c04d8a34800f070c010819d003e080400188050ee2008c7ce83650cca0004001809302ba1b1434d8007005e00c2011c00102ba000c04986c50042067400f80170022081c3a284190b1247348dd8023230613247c487af008a370480d8f25020a0332011c00301860cc40c88f2521ae091c8eb401f8002008400f821f0585007e0e180010042067440286e1040e1cbc00180170022024c0ae800f06d2007c6cd80c905761b14000802302b9007e0e180010006008400b83d5033a2014103868b07ea024c0ae807d044207bc1c492612756079c65585c30be2426416c827901061a6c00f40218002004c5428001002600840158a7d0b0200d2015c001002623dc53e40218002004c0ae80030126289c38988db10d623643fe802b0002004c0108a5b006a0004009815d0006024c513871311b21ff403940218002004c0ae80030126289c38988d925660004001809302ba004c3628771000e00b453583f905aa0082016c0010026057483893f8805729f438d80258002000c04985e902ba1b14064808a8027004c019402386de1bfa009c3ff000a08d40eb800102ba000c049893511be21041f080130c7a288a009c1c300020ffc1f0815d0006024c49a88d90ffa234c44287eb0bd2047c01e80eb028e00fc11982d506fe0fe44348013083205640b381630bf64a54016921903a21cbc015813501de1e641a880250046211c1599330807f000400180930bd2010201ec00107fe0574001809307c2075c08f85e9007e288c01e823300830d8c170403f800205740018093126a237c42083e10c7900f6000800307fe03a41eb92a10f5e0b541bf80eb2292004c96d810702b205ac0b984190456011a01ac2210aa900ce00181148063000400b805d0002005c72c86df02a24052017c37d01f100b647b809e805700140674023800a06ea009c0050025008600085008027004c0dc40158002005200fc4f7068e) (q (ReplayFast.packedGroup 3 0x400e824f002e0042000c001002e009a000c0131b360024000800b002a1b142f4801a8007002400c8037000200140a480150d8a0034001401b803642d2001c009000200140a48003003616048d481fb234d003e00380f5002e003a00ec221043500060008086800702a4001401b8002051a009c2ad0005003e05a8002801b143c001400983c2000a003c1db000700040018013002e004400385930011001e0008013001a000c00b8011000e024c0ae85e90d8a006c516871b0eee236495982f9001e00a436f805d003a25fc0e28418803b000400980171cb20472006c0010006001c0ae80210002003420c80030026) (ReplayFast.packedGroup 0 0x3800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36208 : (runProg 6 (evenMask 217) (s36208,get4 s36208 0) p36208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7254,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5523,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6540 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u20 Z147 20),Z3713,(R Z7514 u104 104),(R u20 Z147 20)⟩,⟨(R u88 Z1134 88),Z4854,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1836,Z5701,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4008,Z7620,(R u103 Z345 103)⟩,⟨Z1348,Z5012,Z1348,Z1348⟩,⟨(R (R u103 Z2028 103) u104 104),Z6010,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6855 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z567,(R Z4354 u120 120),Z7761,Z567⟩,⟨Z1445,(R (R Z5150 u78 78) u106 106),Z1445,Z1445⟩,⟨(R u60 Z2245 60),Z6270,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7309,(R u65 Z30 65)⟩,⟨(R u20 Z943 20),(R Z4754 u78 78),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5555 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6576,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3761,Z7532,(R Z192 u84 84)⟩,⟨(R u88 Z1177 88),(R Z4888 u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1866 u104 104),(R Z5743 u120 120),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6756 u104 104),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4064,Z7700,(R u88 Z391 88)⟩,⟨Z1375,Z5050,Z1375,Z1375⟩,⟨Z2056,Z6064,Z2056,Z2056⟩,⟨(R u62 Z2963 62),Z6875,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z594,Z4514,Z7789,Z594⟩,⟨(R u93 Z1486 93),(R Z5182 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2277,Z6374,Z2277,Z2277⟩,⟨(R (R Z3313 u124 124) u126 126),Z7092,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R Z7354 u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z999 20),(R Z4806 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6622 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z3856,Z7548,Z261⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z4916 u78 78),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1931,(R Z5797 u106 106),Z1931,Z1931⟩,⟨Z2737,Z6799,Z2737,Z2737⟩⟩,⟨⟨Z481,(R Z4134 u78 78),Z7721,Z481⟩,⟨Z1396,(R Z5105 u78 78),Z1396,Z1396⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨Z3042,Z6946,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z682 16),Z4554,Z7818,(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),(R Z5439 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6422,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R Z7146 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,Z7385,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z4831 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z5643 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3880,Z7582,Z292⟩,⟨Z1321,Z4973,Z1321,Z1321⟩,⟨Z1969,Z5960,Z1969,Z1969⟩,⟨Z2787,Z6832,Z2787,Z2787⟩⟩,⟨⟨Z536,(R Z4165 u78 78),(R Z7741 u104 104),Z536⟩,⟨(R u20 Z1418 20),(R Z5127 u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨(R u60 Z3067 60),Z6988,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4649 u106 106),(R Z7842 u64 64),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5480,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2333 45),(R Z6502 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,Z7205,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3508,Z7262,(R u1 Z18 1)⟩,⟨(R u20 Z895 20),Z4736,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u88 Z1643 88),Z5531,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6548,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z163,Z3719,Z7519,Z163⟩,⟨Z1138,Z4862,Z1138,Z1138⟩,⟨Z1842,Z5712,Z1842,Z1842⟩,⟨(R u113 Z2605 113),Z6726,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4028,(R Z7629 u64 64),(R u16 Z355 16)⟩,⟨Z1354,Z5020,Z1354,Z1354⟩,⟨Z2043,Z6020,Z2043,Z2043⟩,⟨Z2893,(R Z6859 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z573,Z4403,(R Z7770 u104 104),Z573⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5156 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z6286,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3242,(R Z7030 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7313,(R u1 Z36 1)⟩,⟨Z979,(R Z4758 u78 78),Z979,Z979⟩,⟨Z1734,(R Z5571 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,Z7536,(R u1 Z201 1)⟩,⟨(R u88 Z1181 88),(R Z4894 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1870 u104 104),(R Z5757 u120 120),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6761,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4088,(R Z7706 u104 104),(R u1 Z420 1)⟩,⟨Z1382,(R Z5090 u78 78),Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z6074,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6887,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4519,(R Z7800 u104 104),Z601⟩,⟨(R u93 Z1490 93),Z5421,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6384,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3317,(R Z7106 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R Z7361 u64 64),(R u65 Z68 65)⟩,⟨(R u20 Z1009 20),Z4812,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1789,(R Z5604 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6630,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3861,Z7553,Z267⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),Z4955,(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z1937,(R Z5803 u120 120),Z1937,Z1937⟩,⟨Z2750,Z6803,Z2750,Z2750⟩⟩,⟨⟨Z488,(R Z4146 u78 78),Z7725,Z488⟩,⟨Z1403,(R Z5110 u78 78),Z1403,Z1403⟩,⟨Z2194,(R Z6140 u104 104),Z2194,Z2194⟩,⟨(R Z3046 u124 124),(R Z6951 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z730 15) 16),Z4570,Z7824,(R u16 (R u15 Z730 15) 16)⟩,⟨(R u29 Z1506 29),Z5455,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z7490,(R u65 Z115 65)⟩,⟨Z1101,Z4837,Z1101,Z1101⟩,⟨Z1824,Z5654,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3884,(R Z7587 u64 64),(R Z297 u78 78)⟩,⟨Z1329,Z4980,Z1329,Z1329⟩,⟨(R Z1974 u104 104),Z5978,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2805,Z6839,Z2805,Z2805⟩⟩,⟨⟨Z547,(R Z4171 u78 78),(R Z7746 u104 104),Z547⟩,⟨(R u60 Z1423 60),(R Z5132 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2224,Z6208,Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),Z6995,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4656 u106 106),(R Z7847 u64 64),(R u16 Z789 16)⟩,⟨(R u29 Z1566 29),Z5494,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6510,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3458,Z7209,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7275,(R u65 Z22 65)⟩,⟨Z927,Z4741,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5537,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2467,Z6558,Z2467,Z2467⟩⟩,⟨⟨Z178,Z3733,(R Z7523 u104 104),Z178⟩,⟨Z1160,(R Z4869 u106 106),Z1160,Z1160⟩,⟨Z1852,Z5719,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6742,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4034 u120 120),(R Z7689 u104 104),(R u16 Z362 16)⟩,⟨Z1358,(R Z5025 u120 120),Z1358,Z1358⟩,⟨Z2047,(R Z6028 u64 64),Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4447,(R (R Z7775 u64 64) u104 104),(R u16 Z578 16)⟩,⟨(R u29 Z1469 29),(R (R Z5161 u78 78) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,Z6352,Z2257,Z2257⟩,⟨Z3258,Z7084,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z7317,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),(R Z4763 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1750,(R Z5577 u120 120),Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R Z6600 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R Z7540 u104 104),(R u65 Z227 65)⟩,⟨Z1186,(R Z4907 u78 78),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5770 u106 106) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2705 u61 61),(R Z6771 u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z447 65),Z4102,(R Z7710 u104 104),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z5095 u78 78) u106 106),Z1388,Z1388⟩,⟨Z2150,Z6084,Z2150,Z2150⟩,⟨(R u60 Z3002 60),Z6903,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z611,Z4534,(R Z7805 u104 104),Z611⟩,⟨(R u93 Z1494 93),Z5426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),(R Z6400 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3322,Z7128,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R Z7371 u104 104),Z87⟩,⟨(R (R u20 Z1015 20) u24 24),Z4820,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R u103 Z1798 103),Z5616,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z6638,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z271,Z3868,Z7557,Z271⟩,⟨(R u29 Z1266 29),Z4960,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1947,(R (R Z5843 u106 106) u120 120),Z1947,Z1947⟩,⟨Z2770,Z6811,Z2770,Z2770⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4151 u78 78),(R Z7731 u64 64),(R (R Z508 u78 78) u106 106)⟩,⟨Z1408,(R Z5116 u78 78),Z1408,Z1408⟩,⟨Z2209,Z6150,Z2209,Z2209⟩,⟨(R Z3050 u124 124),Z6955,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4587,(R Z7831 u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5466 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2324 109),Z6438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3376,Z7174,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,Z7494,(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z4843,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z6672 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3978 u78 78),Z7598,(R u15 Z308 15)⟩,⟨Z1335,(R Z4998 u120 120),Z1335,Z1335⟩,⟨(R u103 Z2019 103),Z5990,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),Z6843,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4176 u78 78) u120 120),Z7751,(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5138 u78 78),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7003,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),Z4676,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1580 93),Z5502,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z6518,Z2382,Z2382⟩,⟨Z3465,Z7241,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z7285,(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4746,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),(R Z6568 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z188 u84 84),Z3739,Z7527,(R Z188 u84 84)⟩,⟨(R Z1171 u24 24),Z4875,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1859,(R Z5733 u106 106),Z1859,Z1859⟩,⟨(R u60 Z2645 60),Z6751,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u16 Z371 16),Z4047,(R Z7696 u64 64),(R u16 Z371 16)⟩,⟨Z1368,(R Z5041 u106 106),Z1368,Z1368⟩,⟨(R Z2052 u39 39),Z6046,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6870,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u16 Z583 16),Z4495,(R Z7781 u64 64),(R u16 Z583 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z5174 u78 78) u106 106) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2262 60),Z6366,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3263,Z7088,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7347,(R u1 Z44 1)⟩,⟨(R u20 Z992 20),Z4801,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1760 u106 106),Z5593,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2516 113),(R Z6610 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3828,(R Z7544 u104 104),Z244⟩,⟨(R u88 Z1229 88),(R Z4911 u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1917 109),Z5778,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R Z6778 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4118,Z7715,Z472⟩,⟨Z1392,(R Z5101 u78 78),Z1392,Z1392⟩,⟨Z2157,(R Z6100 u64 64),Z2157,Z2157⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R Z616 u80 80),(R Z4539 u120 120),(R Z7810 u104 104),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),Z5433,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6412,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3328,Z7132,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7377,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4826,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),Z5624,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),Z6646,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3876,(R Z7566 u64 64),Z283⟩,⟨(R u93 Z1287 93),Z4968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,(R Z5865 u120 120),Z1957,Z1957⟩,⟨(R Z2783 u120 120),(R Z6817 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,(R Z4156 u78 78),Z7735,Z512⟩,⟨Z1412,(R Z5121 u78 78),Z1412,Z1412⟩,⟨Z2214,(R Z6166 u64 64),Z2214,Z2214⟩,⟨(R u60 Z3060 60),Z6966,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4606 u120 120),Z7838,(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z5474 u106 106),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2329,Z6494,Z2329,Z2329⟩,⟨Z3386,Z7185,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,Z7499,(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),Z4849,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1832,Z5679,Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6682,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3994,(R Z7608 u104 104),(R u103 Z330 103)⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨(R (R u103 Z2024 103) u104 104),Z6002,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2843,Z6849,Z2843,Z2843⟩⟩,⟨⟨(R Z563 u79 79),Z4336,Z7755,(R Z563 u79 79)⟩,⟨(R u60 Z1432 60),(R Z5143 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7015 u64 64) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4694 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5515,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R Z6532 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R Z7256 u64 64),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1637 88),Z5526,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2411 109),Z6542,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u20 Z153 20),Z3715,Z7515,(R u20 Z153 20)⟩,⟨(R u88 Z1135 88),(R Z4855 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1837,Z5708,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6712 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4012,(R Z7622 u64 64),(R Z347 u79 79)⟩,⟨Z1349,Z5015,Z1349,Z1349⟩,⟨(R u103 Z2029 103),Z6012,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6856 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z569,(R Z4356 u120 120),(R Z7762 u64 64),Z569⟩,⟨Z1451,(R Z5151 u78 78),Z1451,Z1451⟩,⟨Z2246,Z6272,Z2246,Z2246⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7026 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7310,(R u65 Z31 65)⟩,⟨Z953,(R Z4755 u78 78),Z953,Z953⟩,⟨Z1712,Z5558,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3762,Z7533,(R Z193 u84 84)⟩,⟨(R u88 Z1178 88),Z4889,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1867 u104 104),Z5746,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6757,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4078,Z7702,(R (R Z401 u80 80) u104 104)⟩,⟨Z1377,(R Z5053 u120 120),Z1377,Z1377⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u62 Z2965 62),Z6876,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z595,Z4515,(R Z7790 u64 64),Z595⟩,⟨(R u93 Z1487 93),(R (R Z5183 u78 78) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2286,Z6378,Z2286,Z2286⟩,⟨(R (R Z3314 u120 120) u126 126),Z7093,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7355,(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),Z4807,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1786 u39 39),(R Z5601 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,(R Z6624 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z262,Z3858,Z7549,Z262⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z4917 u78 78) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1934,(R (R Z5798 u106 106) u120 120),Z1934,Z1934⟩,⟨(R u62 Z2743 62),Z6800,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z482,(R Z4135 u78 78),(R Z7722 u64 64),Z482⟩,⟨Z1400,(R Z5106 u78 78),Z1400,Z1400⟩,⟨Z2162,Z6126,Z2162,Z2162⟩,⟨Z3043,Z6948,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z685 16),(R Z4563 u106 106),Z7820,(R u16 Z685 16)⟩,⟨(R u29 Z1503 29),Z5449,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6424,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R Z7147 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3661,(R Z7387 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4832,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z5646,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6658,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3881,Z7583,(R Z294 u78 78)⟩,⟨Z1322,Z4974,Z1322,Z1322⟩,⟨(R Z1971 u104 104),Z5962,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2791,Z6833,Z2791,Z2791⟩⟩,⟨⟨Z541,(R Z4166 u78 78),(R Z7742 u104 104),Z541⟩,⟨(R u60 Z1420 60),(R Z5128 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2220,(R Z6202 u104 104),Z2220,Z2220⟩,⟨(R u60 Z3068 60),(R Z6991 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z4651 u106 106),Z7844,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1557 29),(R Z5489 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),(R Z6504 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,Z7206,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R Z7266 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z896 20),Z4737,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1645,Z5532,Z1645,Z1645⟩,⟨Z2435,Z6550,Z2435,Z2435⟩⟩,⟨⟨Z172,Z3722,Z7520,Z172⟩,⟨Z1140,Z4863,Z1140,Z1140⟩,⟨Z1846,(R Z5713 u120 120),Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R Z6730 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z4030,(R Z7631 u64 64),Z357⟩,⟨Z1355,(R Z5022 u106 106),Z1355,Z1355⟩,⟨Z2044,Z6022,Z2044,Z2044⟩,⟨(R u49 Z2895 49),(R Z6860 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z574,Z4404,(R Z7771 u104 104),Z574⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5158 u78 78) u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2253,(R Z6290 u64 64),Z2253,Z2253⟩,⟨Z3243,Z7039,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,Z7314,(R u1 Z37 1)⟩,⟨Z980,(R Z4759 u78 78),Z980,Z980⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,Z7537,(R u1 Z206 1)⟩,⟨(R u88 Z1182 88),Z4897,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1871,Z5760,Z1871,Z1871⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6763 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4095 u106 106),(R Z7707 u104 104),(R u65 Z434 65)⟩,⟨Z1383,(R Z5091 u78 78),Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z6078,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6891,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z605,Z4520,(R Z7801 u104 104),Z605⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),Z6386,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R Z7362 u104 104),(R u65 Z69 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4815,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R Z1791 u39 39),(R Z5610 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z3863,Z7554,Z268⟩,⟨Z1254,Z4956,Z1254,Z1254⟩,⟨Z1940,(R Z5807 u120 120),Z1940,Z1940⟩,⟨(R u62 Z2752 62),(R Z6805 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z499,(R Z4147 u78 78),(R Z7726 u64 64),Z499⟩,⟨Z1404,(R (R Z5111 u78 78) u120 120),Z1404,Z1404⟩,⟨Z2197,Z6142,Z2197,Z2197⟩,⟨(R Z3047 u124 124),Z6952,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z731 15) 16),Z4571,Z7825,(R u16 (R u15 Z731 15) 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5459,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R Z7162 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,Z7491,(R u65 Z116 65)⟩,⟨Z1114,Z4838,Z1114,Z1114⟩,⟨Z1825,(R Z5656 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6666,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3885,Z7588,(R Z298 u78 78)⟩,⟨Z1330,Z4985,Z1330,Z1330⟩,⟨(R Z1976 u104 104),Z5980,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2827 103),(R Z6840 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z548,(R Z4172 u78 78),(R (R Z7747 u64 64) u104 104),Z548⟩,⟨(R u20 Z1424 20),(R Z5133 u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),Z6996,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4659 u106 106) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5495 u120 120),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2338 45),Z6512,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,Z7217,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7278,(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z4742,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,Z6560,Z2473,Z2473⟩⟩,⟨⟨Z180,Z3735,Z7524,Z180⟩,⟨Z1167,Z4870,Z1167,Z1167⟩,⟨Z1853,Z5720,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6743,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4035 u120 120),Z7690,(R u16 Z364 16)⟩,⟨Z1359,Z5028,Z1359,Z1359⟩,⟨Z2049,Z6034,Z2049,Z2049⟩,⟨(R u113 Z2933 113),Z6864,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,Z4451,Z7776,Z579⟩,⟨(R u29 Z1470 29),(R Z5164 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2258 60),Z6358,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3259,Z7085,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z7318,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R (R Z4764 u78 78) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1751,Z5580,Z1751,Z1751⟩,⟨(R u113 Z2513 113),(R Z6604 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7541 u104 104),(R u65 Z232 65)⟩,⟨Z1187,(R Z4908 u78 78),Z1187,Z1187⟩,⟨(R u109 Z1905 109),(R Z5773 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6772,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4103,(R (R Z7711 u64 64) u104 104),Z455⟩,⟨Z1389,(R Z5096 u78 78),Z1389,Z1389⟩,⟨Z2151,Z6088,Z2151,Z2151⟩,⟨(R u60 Z3005 60),Z6906,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4535,(R Z7806 u104 104),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5427 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z6406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,(R Z7129 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7372 u104 104),Z88⟩,⟨Z1042,Z4821,Z1042,Z1042⟩,⟨Z1799,(R Z5618 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6640,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z273,Z3873,Z7558,Z273⟩,⟨(R u29 Z1267 29),Z4961,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1949,(R Z5846 u106 106),Z1949,Z1949⟩,⟨Z2779,Z6812,Z2779,Z2779⟩⟩,⟨⟨(R Z509 u106 106),(R Z4152 u78 78),(R Z7732 u64 64),(R Z509 u106 106)⟩,⟨Z1409,(R Z5117 u78 78),Z1409,Z1409⟩,⟨Z2210,Z6154,Z2210,Z2210⟩,⟨(R u60 Z3054 60),Z6957,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4593 u106 106),Z7834,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1527 93),Z5468,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3380,Z7177,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7495,(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z4844,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,(R Z5668 u120 120),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6674,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3979 u78 78),Z7599,(R u15 Z314 15)⟩,⟨Z1336,Z5002,Z1336,Z1336⟩,⟨(R u103 Z2021 103),Z5992,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2833 103),Z6846,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4186 u78 78),Z7752,(R Z560 u79 79)⟩,⟨(R u60 Z1429 60),(R Z5139 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2238,Z6226,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7009 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z803 16),(R Z4679 u120 120),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1581 93),(R Z5505 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3470,Z7243,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7286 u64 64),(R u65 Z27 65)⟩,⟨Z934,(R Z4747 u120 120),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5547 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z189,Z3756,Z7528,Z189⟩,⟨(R Z1172 u24 24),(R Z4883 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1860,(R (R Z5734 u106 106) u120 120),Z1860,Z1860⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6753,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z380,Z4048,(R Z7697 u104 104),Z380⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨(R Z2053 u39 39),Z6050,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6871,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u16 Z584 16),Z4496,Z7782,(R u16 Z584 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5177 u78 78) u106 106),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2264,Z6368,Z2264,Z2264⟩,⟨Z3300,Z7089,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7348,(R u1 Z45 1)⟩,⟨(R u20 Z993 20),Z4802,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1761,(R Z5594 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2517 113),(R Z6612 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3829,(R (R Z7545 u64 64) u104 104),Z247⟩,⟨(R u88 Z1230 88),(R Z4912 u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1924,(R Z5779 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6793,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4119,Z7716,Z475⟩,⟨Z1393,(R Z5102 u78 78),Z1393,Z1393⟩,⟨Z2158,Z6102,Z2158,Z2158⟩,⟨Z3025,Z6922,Z3025,Z3025⟩⟩,⟨⟨(R Z617 u80 80),(R Z4540 u120 120),(R (R Z7811 u64 64) u104 104),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),Z5434,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R Z7137 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7380,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4827,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R Z5633 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6648,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3877,Z7578,Z285⟩,⟨(R u93 Z1292 93),Z4969,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,Z5954,Z1960,Z1960⟩,⟨(R (R Z2784 u120 120) u126 126),Z6829,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4162 u78 78) u106 106),Z7736,(R u15 Z518 15)⟩,⟨Z1413,(R Z5122 u78 78),Z1413,Z1413⟩,⟨Z2215,Z6170,Z2215,Z2215⟩,⟨(R u60 Z3061 60),(R Z6970 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4608 u120 120),(R Z7839 u64 64),(R u16 (R u15 Z782 15) 16)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3412,(R Z7187 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7500 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1125 88),Z4850,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1833,(R Z5688 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6684,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3998,(R (R Z7611 u64 64) u104 104),(R u103 Z333 103)⟩,⟨Z1345,Z5007,Z1345,Z1345⟩,⟨(R (R u103 Z2025 103) u104 104),Z6004,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2846,Z6850,Z2846,Z2846⟩⟩,⟨⟨(R Z564 u79 79),Z4345,Z7756,(R Z564 u79 79)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5144 u78 78) u120 120),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7017,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4695 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6534,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3489,(R Z7249 u104 104),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7257 u104 104),(R u1 Z8 1)⟩,⟨Z883,(R Z4719 u120 120),Z883,Z883⟩,⟨Z1639,Z5527,Z1639,Z1639⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6544,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3716,Z7516,(R u20 Z160 20)⟩,⟨(R u88 Z1136 88),Z4858,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1838,(R Z5710 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6714,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z4016,Z7625,Z353⟩,⟨Z1352,Z5016,Z1352,Z1352⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6857 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4374,(R Z7767 u64 64),(R u16 Z570 16)⟩,⟨(R Z1460 u84 84),(R Z5152 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2248 60),Z6274,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7028,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7311,(R u65 Z34 65)⟩,⟨Z954,(R Z4756 u78 78),Z954,Z954⟩,⟨Z1723,(R Z5567 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3763,Z7534,Z194⟩,⟨(R u88 Z1179 88),(R Z4890 u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1868,(R Z5754 u106 106),Z1868,Z1868⟩,⟨(R (R Z2677 u84 84) u120 120),Z6758,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z406,Z4079,(R Z7704 u64 64),Z406⟩,⟨Z1380,(R Z5088 u78 78),Z1380,Z1380⟩,⟨(R u45 Z2084 45),(R Z6070 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6877 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z599,Z4516,(R Z7797 u104 104),Z599⟩,⟨(R u93 Z1488 93),(R Z5186 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6380,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7094 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7356,(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),Z4808,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1787 u39 39),Z5602,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,Z3859,Z7550,Z263⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4920 u78 78),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1935,(R Z5801 u106 106),Z1935,Z1935⟩,⟨(R u62 Z2748 62),Z6801,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z483,(R Z4138 u78 78),Z7723,Z483⟩,⟨Z1401,(R (R Z5108 u78 78) u106 106),Z1401,Z1401⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3044,Z6949,Z3044,Z3044⟩⟩,⟨⟨(R Z696 u13 13),Z4566,Z7821,(R Z696 u13 13)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5450 u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,Z7152,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,Z7390,(R u1 Z103 1)⟩,⟨Z1091,Z4833,Z1091,Z1091⟩,⟨Z1822,(R Z5649 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6660,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3882,Z7585,(R Z295 u78 78)⟩,⟨Z1323,(R Z4975 u120 120),Z1323,Z1323⟩,⟨(R Z1972 u104 104),Z5966,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2794,Z6834,Z2794,Z2794⟩⟩,⟨⟨Z542,(R Z4167 u78 78),(R Z7743 u104 104),Z542⟩,⟨(R u20 Z1421 20),(R Z5129 u78 78),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2222,(R Z6204 u104 104),Z2222,Z2222⟩,⟨(R u60 Z3072 60),(R Z6993 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4654 u106 106),(R Z7845 u64 64),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5490 u106 106) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6506,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,(R Z7207 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R Z7267 u104 104),(R u65 Z20 65)⟩,⟨Z908,Z4738,Z908,Z908⟩,⟨(R u88 Z1647 88),Z5533,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u16 Z2453 16),Z6552,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z174,Z3725,(R Z7521 u64 64),Z174⟩,⟨Z1146,(R Z4864 u120 120),Z1146,Z1146⟩,⟨Z1847,Z5716,Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6734,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4031,(R Z7632 u64 64),(R u16 Z358 16)⟩,⟨Z1356,Z5023,Z1356,Z1356⟩,⟨Z2045,Z6024,Z2045,Z2045⟩,⟨(R u113 Z2921 113),(R Z6861 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4418,(R Z7773 u104 104),(R u16 Z576 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5159 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R Z6292 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3245,Z7054,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7315,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),(R (R Z4761 u78 78) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,(R Z5573 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6592,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3801,(R Z7538 u64 64),(R u65 Z221 65)⟩,⟨(R u88 Z1183 88),(R Z4900 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1879 45),(R Z5768 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2681,Z6768,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),(R Z4096 u106 106),(R Z7708 u104 104),(R u65 Z440 65)⟩,⟨Z1384,(R Z5092 u78 78),Z1384,Z1384⟩,⟨(R Z2133 u106 106),Z6080,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6895,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z606,(R Z4527 u106 106),(R (R Z7802 u64 64) u104 104),Z606⟩,⟨(R u93 Z1492 93),(R Z5424 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6388,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7364,(R u65 Z70 65)⟩,⟨(R u20 Z1013 20),Z4816,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u103 Z1796 103),Z5612,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z6634,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z269,Z3864,Z7555,Z269⟩,⟨(R u29 Z1255 29),Z4957,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R u62 Z2754 62),Z6807,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4148 u78 78),(R Z7729 u64 64),(R Z506 u78 78)⟩,⟨Z1406,(R Z5114 u78 78),Z1406,Z1406⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R Z3048 u124 124),Z6953,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4572,(R Z7826 u64 64),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u29 Z1508 29),(R Z5460 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,Z7165,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,Z7492,(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4839,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨Z2574,Z6668,Z2574,Z2574⟩⟩,⟨⟨(R Z299 u78 78),Z3886,Z7591,(R Z299 u78 78)⟩,⟨Z1331,Z4986,Z1331,Z1331⟩,⟨(R u103 Z2015 103),Z5986,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),Z6841,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z554,(R (R Z4174 u78 78) u120 120),Z7748,Z554⟩,⟨(R u60 Z1426 60),(R (R Z5134 u78 78) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6212,Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),Z6998,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4671 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1568 29),Z5498,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6514,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3462,Z7221,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7280,(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R Z4744 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5544 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u104 104),Z6562,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z182,Z3737,Z7525,Z182⟩,⟨(R Z1169 u24 24),Z4871,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,(R Z5721 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6748,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,(R Z4036 u120 120),Z7691,Z366⟩,⟨Z1360,(R Z5037 u106 106),Z1360,Z1360⟩,⟨Z2050,Z6036,Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R Z6868 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4452,Z7777,Z580⟩,⟨(R u29 Z1473 29),(R (R Z5172 u78 78) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2259 60),Z6360,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3260,Z7086,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z7319 u64 64),(R u1 Z42 1)⟩,⟨Z988,(R Z4767 u78 78),Z988,Z988⟩,⟨Z1754,(R Z5583 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z6606 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R Z7542 u104 104),(R u65 Z233 65)⟩,⟨Z1193,(R Z4909 u78 78),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5774,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6773,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4104,Z7712,Z459⟩,⟨Z1390,(R Z5097 u78 78),Z1390,Z1390⟩,⟨Z2152,Z6094,Z2152,Z2152⟩,⟨(R u60 Z3006 60),Z6911,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4536,(R (R Z7807 u64 64) u104 104),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),Z5430,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),Z6408,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z7130,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R Z7375 u104 104),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4822 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),Z5620,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6642,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3874,Z7559,Z276⟩,⟨(R u93 Z1281 93),(R Z4962 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,(R Z5853 u120 120),Z1950,Z1950⟩,⟨(R (R Z2781 u120 120) u126 126),Z6813,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4154 u78 78),(R Z7733 u104 104),(R (R Z510 u78 78) u106 106)⟩,⟨Z1410,(R Z5118 u78 78),Z1410,Z1410⟩,⟨Z2211,Z6156,Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z6958 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4595 u106 106),Z7835,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1528 93),(R Z5469 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,Z7496,(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R Z4845 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6678,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3980 u78 78),(R Z7606 u104 104),(R u15 Z317 15)⟩,⟨Z1337,Z5003,Z1337,Z1337⟩,⟨(R u103 Z2022 103),Z5996,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2835 u120 120),(R Z6847 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4187 u78 78),(R Z7753 u64 64),(R Z561 u79 79)⟩,⟨(R u20 Z1430 20),(R (R Z5141 u78 78) u106 106),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2239,(R Z6232 u64 64),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7010 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4691,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5511,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6522,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3471,Z7245,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3568,(R Z7291 u64 64),(R u65 Z28 65)⟩,⟨Z936,Z4750,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,Z7529,(R Z190 u84 84)⟩,⟨(R Z1173 u24 24),(R Z4884 u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R u20 Z2647 20),Z6754,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4050 u78 78),Z7698,(R u88 Z382 88)⟩,⟨Z1370,(R Z5043 u120 120),Z1370,Z1370⟩,⟨(R Z2054 u39 39),Z6058,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6872,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z585,Z4510,Z7784,Z585⟩,⟨(R u93 Z1484 93),(R Z5178 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,(R Z6370 u104 104),Z2273,Z2273⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7090,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7352 u64 64),(R u65 Z62 65)⟩,⟨(R u20 Z997 20),Z4803,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1762 u106 106),Z5597,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2518 113),(R Z6616 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,Z3830,Z7546,Z255⟩,⟨(R u88 Z1235 88),(R (R Z4914 u78 78) u106 106),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1925,Z5782,Z1925,Z1925⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨Z478,(R Z4130 u78 78),Z7718,Z478⟩,⟨Z1394,(R Z5103 u78 78),Z1394,Z1394⟩,⟨Z2159,Z6106,Z2159,Z2159⟩,⟨Z3037,(R Z6924 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4550,(R (R Z7816 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5436 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z6418 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7138,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,Z7381,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4828,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R Z5634 u106 106) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z6652 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3878,(R Z7580 u104 104),Z286⟩,⟨(R u93 Z1293 93),Z4970,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨(R Z2785 u126 126),Z6830,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4163 u78 78) u106 106),Z7738,(R u15 Z519 15)⟩,⟨(R u20 Z1415 20),(R (R Z5123 u78 78) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2217,Z6178,Z2217,Z2217⟩,⟨(R u60 Z3062 60),Z6986,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4617,Z7840,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1554 29),Z5476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6498,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z7202,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7512,Z139⟩,⟨(R u88 Z1132 88),(R Z4852 u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4002,Z7612,(R u103 Z336 103)⟩,⟨Z1346,(R Z5008 u120 120),Z1346,Z1346⟩,⟨(R (R u103 Z2026 103) u104 104),Z6006,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2852,Z6851,Z2852,Z2852⟩⟩,⟨⟨Z565,Z4351,Z7757,Z565⟩,⟨Z1440,(R Z5147 u78 78),Z1440,Z1440⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7022,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4696 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u79 79),Z5520,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6536,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3491,Z7250,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7259,(R u1 Z12 1)⟩,⟨(R u20 Z894 20),(R Z4733 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u88 Z1641 88),(R Z5528 u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2420 109),Z6546,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3718,Z7517,(R u20 Z161 20)⟩,⟨(R u88 Z1137 88),(R Z4861 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1839,Z5711,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z6725,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,(R Z4024 u106 106),(R Z7626 u64 64),Z354⟩,⟨Z1353,(R Z5017 u120 120),Z1353,Z1353⟩,⟨Z2042,Z6018,Z2042,Z2042⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6858 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4378,(R Z7769 u104 104),(R u16 Z572 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5153 u78 78) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),Z6278,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7029,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3577,(R Z7312 u104 104),Z35⟩,⟨Z962,(R Z4757 u78 78),Z962,Z962⟩,⟨Z1733,(R (R Z5568 u106 106) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7535,(R u1 Z195 1)⟩,⟨(R u88 Z1180 88),Z4893,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1869 u104 104),Z5756,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6759,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R Z7705 u104 104),(R u1 Z408 1)⟩,⟨Z1381,(R Z5089 u78 78),Z1381,Z1381⟩,⟨(R u109 Z2121 109),(R Z6072 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6883 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z600,Z4518,(R Z7798 u104 104),Z600⟩,⟨(R u93 Z1489 93),(R (R Z5189 u78 78) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6382,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7096,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,Z7357,(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),(R Z4809 u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1788 u39 39),Z5603,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z264,Z3860,Z7552,Z264⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),Z4952,(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨Z1936,Z5802,Z1936,Z1936⟩,⟨(R u62 Z2749 62),Z6802,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z485,(R Z4142 u78 78),Z7724,Z485⟩,⟨Z1402,(R Z5109 u78 78),Z1402,Z1402⟩,⟨Z2191,Z6132,Z2191,Z2191⟩,⟨Z3045,Z6950,Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4567,(R Z7822 u64 64),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1505 29),Z5454,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R Z7391 u64 64),(R u1 Z104 1)⟩,⟨Z1095,(R Z4834 u120 120),Z1095,Z1095⟩,⟨Z1823,Z5653,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6662,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,Z3883,Z7586,Z296⟩,⟨Z1327,Z4978,Z1327,Z1327⟩,⟨(R Z1973 u104 104),Z5974,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2796,(R Z6838 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z546,(R Z4170 u78 78),(R Z7745 u104 104),Z546⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5131 u78 78) u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2223,Z6206,Z2223,Z2223⟩,⟨(R (R u60 Z3073 60) u64 64),Z6994,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z788 16),(R Z4655 u106 106),Z7846,(R u16 Z788 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5493 u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2336 45),Z6508,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z7208,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R (R Z7271 u64 64) u104 104),(R u65 Z21 65)⟩,⟨Z926,Z4740,Z926,Z926⟩,⟨(R u88 Z1650 88),(R Z5535 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2456 u64 64),Z6556,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z176,Z3729,Z7522,Z176⟩,⟨Z1148,Z4867,Z1148,Z1148⟩,⟨Z1848,(R Z5718 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6737,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z4032,Z7688,Z360⟩,⟨Z1357,Z5024,Z1357,Z1357⟩,⟨Z2046,(R Z6026 u64 64),Z2046,Z2046⟩,⟨(R u113 Z2927 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4426,(R Z7774 u104 104),(R u16 Z577 16)⟩,⟨(R u29 Z1468 29),(R Z5160 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2256 60),Z6350,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3246,Z7082,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7316,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R Z4762 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,Z5576,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7539 u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1184 88),(R Z4906 u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1894 u39 39),(R Z5769 u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),Z6769,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4099,(R Z7709 u104 104),(R u65 Z446 65)⟩,⟨Z1385,(R Z5093 u78 78),Z1385,Z1385⟩,⟨Z2138,Z6082,Z2138,Z2138⟩,⟨Z2999,Z6896,Z2999,Z2999⟩⟩,⟨⟨Z607,Z4531,(R Z7803 u104 104),Z607⟩,⟨(R u93 Z1493 93),Z5425,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6394,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z7125,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R Z7370 u104 104),(R u65 Z71 65)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4817,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R u103 Z1797 103),(R Z5613 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),Z6636,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3866,(R Z7556 u64 64),Z270⟩,⟨(R u29 Z1261 29),(R Z4959 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,(R Z5813 u120 120),Z1945,Z1945⟩,⟨Z2757,(R Z6810 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4150 u78 78),Z7730,(R (R Z507 u78 78) u106 106)⟩,⟨Z1407,(R Z5115 u78 78),Z1407,Z1407⟩,⟨Z2199,Z6148,Z2199,Z2199⟩,⟨(R Z3049 u124 124),Z6954,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4575 u120 120),Z7830,(R u15 Z741 15)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5464,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R Z7166 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R Z7493 u104 104),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z4840,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,(R Z5659 u120 120),Z1827,Z1827⟩,⟨Z2575,(R Z6670 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3976,Z7592,Z300⟩,⟨Z1333,(R Z4987 u120 120),Z1333,Z1333⟩,⟨(R u103 Z2016 103),Z5988,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2830 103),Z6842,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z558,(R (R Z4175 u78 78) u120 120),Z7749,Z558⟩,⟨(R u20 Z1427 20),(R Z5137 u78 78),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2236,Z6214,Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7000 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4675,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5499 u120 120),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,(R Z7240 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7282 u64 64),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4745,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5545,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6564,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z185,Z3738,Z7526,Z185⟩,⟨(R Z1170 u24 24),(R Z4872 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1858,(R Z5732 u106 106),Z1858,Z1858⟩,⟨Z2628,Z6750,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z368 16),Z4046,Z7692,(R u16 Z368 16)⟩,⟨Z1362,(R (R Z5038 u106 106) u120 120),Z1362,Z1362⟩,⟨(R Z2051 u39 39),Z6038,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),Z4470,Z7779,(R u16 Z582 16)⟩,⟨(R u29 Z1474 29),(R (R Z5173 u78 78) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2261 60),Z6362,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3261,(R Z7087 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7321,(R u1 Z43 1)⟩,⟨(R u20 Z991 20),Z4800,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1759 u106 106),Z5589,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2515 113),(R Z6608 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R Z7543 u104 104),(R u65 Z239 65)⟩,⟨Z1200,(R Z4910 u78 78),Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5775 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z471,(R Z4108 u120 120),Z7713,Z471⟩,⟨Z1391,(R (R Z5098 u78 78) u120 120),Z1391,Z1391⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R u60 Z3009 60),Z6914,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4538 u120 120),(R Z7809 u104 104),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),Z5432,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6410,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R (R Z7376 u64 64) u104 104),(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z4825,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),(R Z5621 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z6644,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3875,(R Z7560 u64 64),Z277⟩,⟨(R u93 Z1286 93),Z4965,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z5856,Z1956,Z1956⟩,⟨(R (R Z2782 u120 120) u126 126),Z6815,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4155 u78 78),Z7734,(R (R Z511 u78 78) u106 106)⟩,⟨Z1411,(R (R Z5120 u78 78) u106 106),Z1411,Z1411⟩,⟨Z2212,Z6158,Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z6961,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4599,(R Z7836 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1531 93),Z5472,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),(R Z6448 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,Z7183,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,Z7498,(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),Z4848,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,(R Z5676 u120 120),Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3990,(R Z7607 u104 104),(R Z323 u39 39)⟩,⟨Z1343,(R Z5005 u106 106),Z1343,Z1343⟩,⟨(R u103 Z2023 103),(R Z6000 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R Z6848 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z562,Z4334,Z7754,Z562⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5142 u78 78),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7011 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4693 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6524,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3472,(R Z7247 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,Z7307,(R u65 Z29 65)⟩,⟨(R u20 Z941 20),(R Z4753 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6574,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z7531 u104 104),(R Z191 u84 84)⟩,⟨(R u88 Z1175 88),(R (R Z4885 u106 106) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1865 u104 104),(R Z5739 u120 120),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6755,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4052 u78 78),Z7699,(R u88 Z385 88)⟩,⟨Z1374,(R Z5047 u120 120),Z1374,Z1374⟩,⟨(R Z2055 u39 39),Z6062,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u60 Z2962 60),(R Z6873 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z593,Z4511,(R Z7786 u64 64),Z593⟩,⟨(R u93 Z1485 93),(R (R Z5179 u78 78) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R Z6372 u104 104),Z2275,Z2275⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7091,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7353,(R u65 Z63 65)⟩,⟨(R u20 Z998 20),Z4804,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1763 u106 106),Z5598,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2519 113),(R Z6620 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z256,Z3854,Z7547,Z256⟩,⟨(R u88 Z1241 88),(R Z4915 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1930,(R Z5785 u120 120),Z1930,Z1930⟩,⟨Z2734,(R Z6798 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z480,(R Z4132 u78 78),Z7720,Z480⟩,⟨Z1395,(R Z5104 u78 78),Z1395,Z1395⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,⟨Z3038,Z6925,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4553,(R (R Z7817 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R Z6420 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7139,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,Z7383,(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4829,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R Z5639 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3879,Z7581,Z289⟩,⟨Z1307,(R Z4972 u106 106),Z1307,Z1307⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6831 u104 104),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4164 u78 78) u106 106),(R Z7740 u64 64),(R u15 Z531 15)⟩,⟨(R u60 Z1417 60),(R Z5126 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2218,Z6182,Z2218,Z2218⟩,⟨(R u60 Z3066 60),Z6987,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4619,(R Z7841 u64 64),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1555 29),(R Z5477 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6500,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3417,Z7204,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7513,Z141⟩,⟨(R u88 Z1133 88),Z4853,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1835,(R Z5698 u120 120),Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6690,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4006,Z7618,(R u103 Z342 103)⟩,⟨Z1347,Z5011,Z1347,Z1347⟩,⟨(R (R u103 Z2027 103) u104 104),Z6008,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2861 u64 64),Z6853,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4352,(R Z7758 u64 64),(R u16 Z566 16)⟩,⟨Z1442,(R Z5148 u78 78),Z1442,Z1442⟩,⟨Z2244,Z6266,Z2244,Z2244⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7023,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4705,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R Z6538 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z7251,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36208 ok36208)
