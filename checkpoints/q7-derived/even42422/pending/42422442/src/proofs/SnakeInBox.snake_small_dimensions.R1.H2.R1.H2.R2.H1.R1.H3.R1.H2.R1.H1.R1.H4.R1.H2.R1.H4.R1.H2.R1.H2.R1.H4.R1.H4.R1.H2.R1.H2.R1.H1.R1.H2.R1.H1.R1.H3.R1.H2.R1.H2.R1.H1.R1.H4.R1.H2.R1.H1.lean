import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s23025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963869282075574307) (lf 155653) (lf 155653)) (node (lf 3154468875) (lf 9298023803242437673012) (lf 3154468875) (lf 3154468875)) (lf 130306960629957) (lf 1135041812513849524)) (node (node (lf 13490004101) (lf 6346391609265000529936) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 81372987424776) (lf 1482805) (lf 1482805)) (lf 122610110881943) (lf 3244301)) (node (node (lf 79724123619464) (lf 7084324430306089467934) (lf 79724123619464) (lf 79724123619464)) (node (lf 499763) (lf 130851816718356) (lf 499763) (lf 499763)) (lf 15101321433) (lf 3539279)) (node (node (lf 156134677839884) (lf 7527091331768779194412) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926681115943859833552900) (lf 8707755005684329529380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726091) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 1008913531129298998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 8265006136212335362102) (lf 7315234829) (lf 7315234829)) (lf 1728595) (lf 135805122822326)) (node (node (lf 5167489035) (lf 7895981161854204739600) (lf 5167489035) (lf 5167489035)) (node (lf 134702591025301) (lf 129751499767816) (lf 134702591025301) (lf 134702591025301)) (lf 1777753) (lf 3522847)) (node (node (lf 172037) (lf 7379508364282998194206) (lf 172037) (lf 172037)) (node (lf 4094074925) (lf 129752439291926) (lf 4094074925) (lf 4094074925)) (lf 1925283) (lf 3391835)) (node (node (lf 1351843) (lf 8265060173910305767468) (lf 1351843) (lf 1351843)) (node (lf 127008023044231) (lf 118760544075846) (lf 127008023044231) (lf 127008023044231)) (lf 16980484331) (lf 1008893184392585246))) (node (node (node (lf 11074117765) (lf 1008911876090257472) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 7822320312737077985344) (lf 61026049810471) (lf 61026049810471)) (lf 64327135043605) (lf 16980549869)) (node (node (lf 7527046280383705464964) (lf 7896017190651223769104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104703966975552176150) (lf 129751768203276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 119311441764553) (lf 3375413)) (node (node (lf 5838659591) (lf 7896071241543333707806) (lf 5838659591) (lf 5838659591)) (node (lf 532543) (lf 108863999754296) (lf 532543) (lf 532543)) (lf 15906676901) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 7896026214343152943150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57730333745161) (lf 16040943791) (lf 963864884028997667))) (node (node (node (lf 10134610055) (lf 1008918477656555596) (lf 10134610055) (lf 10134610055)) (node (lf 4362444817) (lf 8265096218100487585864) (lf 4362444817) (lf 4362444817)) (lf 1761367) (lf 3195139)) (node (node (lf 96217938927759) (lf 7822320286348798918672) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 101164599672846) (lf 1515577) (lf 1515577)) (lf 15101305045) (lf 3506497)) (node (node (lf 5972877333) (lf 6715398563727063498796) (lf 5972877333) (lf 5972877333)) (node (lf 12953559225) (lf 134153707094086) (lf 12953559225) (lf 12953559225)) (lf 16040911015) (lf 3416479)) (node (node (lf 11208532105) (lf 7896161322331974303790) (lf 11208532105) (lf 11208532105)) (lf 1044953874296258696) (lf 16309182643) (lf 963865983540641827)))) (node (node (node (node (lf 1204357) (lf 1008905279020490804) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 7896125296833490157620) (lf 11611234443) (lf 11611234443)) (lf 990904631520952460) (lf 974963)) (node (node (lf 1006739467) (lf 7084261372214724771856) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 101164197019656) (lf 64324987297813) (lf 64324987297813)) (lf 135804116164807) (lf 3424537)) (node (node (lf 9731932296) (lf 7895981169550786134046) (lf 9731932296) (lf 9731932296)) (node (lf 1564861) (lf 7969822183543728963604) (lf 1564861) (lf 1564861)) (lf 106994141370981130044981282) (lf 3293523)) (node (node (lf 157234323775502) (lf 7379562415175108132908) (lf 157234323775502) (lf 157234323775502)) (node (lf 125908377247941) (lf 135251071254566) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187) (lf 1008885487811190800))) (node (node (node (lf 1409392645) (lf 900825483422752832) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 7896107283534492270646) (lf 130303739076749) (lf 130303739076749)) (lf 14430150867) (lf 7986815065)) (node (node (lf 5167489029) (lf 6715398548333900709904) (lf 5167489029) (lf 5167489029)) (node (lf 9002857885867424759972) (lf 81373255860236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510288983) (lf 3309861)) (node (node (lf 117110136283283) (lf 8264952079822667284510) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 118757322850326) (lf 8389107757) (lf 8389107757)) (lf 7047258181) (lf 3318163)) (node (node (lf 1351717) (lf 9298122878036193493036) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 127557845188696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484325) (lf 783720904101576748))) (node (node (node (lf 13221798021) (lf 1135014321366990912) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 7822338327135587500096) (lf 105015105872015) (lf 105015105872015)) (lf 119311307530437) (lf 25636552814)) (node (node (lf 1171471) (lf 7379517363785671557136) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 9002749775282748817420) (lf 135802505339063) (lf 135802505339063)) (lf 119311374647496) (lf 3408183)) (node (node (lf 118209782145171) (lf 7896107270340352737310) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 129754720993336) (lf 4228243487) (lf 4228243487)) (lf 7449944167) (lf 3285391)) (node (node (lf 10847144912193109418018) (lf 7527136368864564609070) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 119310502125765) (lf 1958125) (lf 1008900880973979692))) (node (node (node (lf 13355901063) (lf 1135019269370642508) (lf 13355901063) (lf 13355901063)) (node (lf 167130062766096) (lf 9298167929425630068808) (lf 167130062766096) (lf 167130062766096)) (lf 65426781003847) (lf 3326211)) (node (node (lf 711647915559436422) (lf 7822338300747308433424) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362543159) (lf 130851414065166) (lf 4362543159) (lf 4362543159)) (lf 16980353237) (lf 3195205)) (node (node (lf 3825377289) (lf 8264925065921484406828) (lf 3825377289) (lf 3825377289)) (node (lf 581699) (lf 1933420) (lf 581699) (lf 581699)) (lf 9076870068535266164902) (lf 3359103)) (node (node (lf 15637733513) (lf 9298167915131978907694) (lf 15637733513) (lf 15637733513)) (lf 614411) (lf 8389566565) (lf 1008913530592428078)))) (node (node (node (node (lf 1204359) (lf 878307492667850806) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 9298113875234985246772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1062970472097415308) (lf 7986798679)) (node (node (lf 11476770955) (lf 8264852992934283558928) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 118756383326216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804653068439) (lf 3440925)) (node (node (lf 5570224147) (lf 6715398556030482104350) (lf 5570224147) (lf 5570224147)) (node (lf 1564843) (lf 8781623037976501747732) (lf 1564843) (lf 1564843)) (lf 1876163) (lf 3424597)) (node (node (lf 122056462221454) (lf 8265006130714777223212) (lf 122056462221454) (lf 122056462221454)) (node (lf 8412634141899923931268) (lf 9076770962947600744504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792478765) (lf 819741997224189982))) (node (node (node (lf 4630683653) (lf 954868685058244672) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 7896125297933001785398) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14430134419) (lf 7852466233)) (node (node (lf 112709673787531) (lf 7895990169053459496976) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424645268) (lf 90169349013516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510288981) (lf 3244331)) (node (node (lf 116560313360530) (lf 7527091324072197799966) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980123837) (lf 134151425392676) (lf 16980123837) (lf 16980123837)) (lf 7315693605) (lf 3490145)) (node (node (lf 10773348927598900822020) (lf 7527082325669036064814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 130857722298476) (lf 57729259987013) (lf 57729259987013)) (lf 15906480301) (lf 878301994438541356))) (node (node (node (lf 4764803079) (lf 963880284506996808) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 7896161332227578953792) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 134704738771093) (lf 210014640652350)) (node (node (lf 3154255887) (lf 8264961079325340647440) (lf 3154255887) (lf 3154255887)) (node (lf 135802505322663) (lf 8707754992490189996044) (lf 135802505322663) (lf 135802505322663)) (lf 23220338762) (lf 3391803)) (node (node (lf 118209782145159) (lf 8265060166213724373022) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 1605700) (lf 12953575599) (lf 12953575599)) (lf 7986798663) (lf 3408249)) (node (node (lf 11745419399) (lf 9298023799943902789678) (lf 11745419399) (lf 11745419399)) (lf 128106595147913) (lf 7986913395) (lf 810743593928343587))) (node (node (node (lf 1140924421) (lf 1135023662652096579) (lf 1140924421) (lf 1140924421)) (node (lf 92487031301390908245950482) (lf 9298122895628379537484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 12617969311018801217558) (lf 3482023)) (node (node (lf 783713206178758790) (lf 7896161305839299887120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466997) (lf 129751902421006) (lf 466997) (lf 466997)) (lf 15101321375) (lf 3211591)) (node (node (lf 1261056275651919880) (lf 7379508371979579588652) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630403) (lf 127557845188696) (lf 1630403) (lf 1630403)) (lf 15638257865) (lf 3473791)) (node (node (lf 15637880969) (lf 7896026217641687826484) (lf 15637880969) (lf 15637880969)) (lf 1679437) (lf 68727329169461) (lf 864790095440904244)))) (node (node (node (node (lf 1335435) (lf 954863187500105782) (lf 1335435) (lf 1335435)) (node (lf 7315234859) (lf 7379562420672666271798) (lf 7315234859) (lf 7315234859)) (lf 183623408467982) (lf 135805189939383)) (node (node (lf 13624500363) (lf 6715389541134645952528) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447573) (lf 107761266884616) (lf 103916265447573) (lf 103916265447573)) (lf 9076798002144061571222) (lf 3359007)) (node (node (lf 14161207443) (lf 8264925058224903012382) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 101165136543766) (lf 4362575925) (lf 4362575925)) (lf 1892547) (lf 3424599)) (node (node (lf 303139) (lf 8265042159511796252716) (lf 303139) (lf 303139)) (node (lf 5839069255) (lf 129755526299716) (lf 5839069255) (lf 5839069255)) (lf 13429788191944845590572) (lf 878307491057238046))) (node (node (node (lf 10000343173) (lf 963875884313002048) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 8265105215404137693238) (lf 1433647) (lf 1433647)) (lf 64327135158341) (lf 1693418338057388088)) (node (node (lf 112711552868493) (lf 7084360451406527102992) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 108861046964236) (lf 65424633258007) (lf 65424633258007)) (lf 6510288969) (lf 3244337)) (node (node (lf 5838659603) (lf 9297978755151535980574) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 118758396592166) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 3228003)) (node (node (lf 12148056197) (lf 9297969756748374245422) (lf 12148056197) (lf 12148056197)) (lf 57729259986953) (lf 1957999) (lf 900827139401121836))) (node (node (node (lf 9597689991) (lf 1135017070347386952) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 9298122889031309770816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834406036) (lf 1843393)) (node (node (lf 87420906365067) (lf 7822284257551779889168) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651925142) (lf 82472901722126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827027) (lf 3350935)) (node (node (lf 963870385950048390) (lf 8265105202209998159902) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 1622086) (lf 12819226783) (lf 12819226783)) (lf 15638257863) (lf 3187075)) (node (node (lf 100617059360903) (lf 9298059828740921819182) (lf 100617059360903) (lf 100617059360903)) (lf 128107668906121) (lf 16443662547) (lf 864786790262095907))) (node (node (node (lf 110510650499207) (lf 1135024764781297750) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282388627) (lf 9298167936022699835476) (lf 12282388627) (lf 12282388627)) (lf 119311441748167) (lf 3178761)) (node (node (lf 1140973577) (lf 9298167898639304491024) (lf 1140973577) (lf 1140973577)) (node (lf 12953526455) (lf 101165002326036) (lf 12953526455) (lf 12953526455)) (lf 23623114840) (lf 3457357)) (node (node (lf 156134677839884) (lf 8264952087519248678956) (lf 156134677839884) (lf 156134677839884)) (node (lf 46734412161093) (lf 135255768875116) (lf 46734412161093) (lf 46734412161093)) (lf 15638241481) (lf 774708755769425936)) (node (node (lf 127555698213000) (lf 7527136372163099492404) (lf 127555698213000) (lf 127555698213000)) (lf 1495254455082893324) (lf 139104664461493) (lf 918833290969448500))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963869287243235380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 7822320306140008218676) (lf 7181033515) (lf 7181033515)) (lf 121509793800333) (lf 1103514964915290292)) (node (node (lf 13490069641) (lf 6420178585559972954128) (lf 13490069641) (lf 13490069641)) (node (lf 31339638464533) (lf 82472499068936) (lf 31339638464533) (lf 31339638464533)) (lf 135804250415303) (lf 3457297)) (node (node (lf 79724123619464) (lf 7379472335485979164702) (lf 79724123619464) (lf 79724123619464)) (node (lf 516147) (lf 134150351650836) (lf 516147) (lf 516147)) (lf 15101305049) (lf 3195219)) (node (node (lf 1302559) (lf 7896026213243641315372) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 7969876236634862157862) (lf 117111747322053) (lf 117111747322053)) (lf 15906726059) (lf 900827137522073616))) (node (node (node (lf 872488965) (lf 1135007169977434147) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 9298023804341949300790) (lf 59926403915789) (lf 59926403915789)) (lf 5839167571) (lf 7986913385)) (node (node (lf 3020038157) (lf 8264916043329066860560) (lf 3020038157) (lf 3020038157)) (node (lf 134702859460757) (lf 78074720927756) (lf 134702859460757) (lf 134702859460757)) (lf 5973401685) (lf 3178789)) (node (node (lf 434197) (lf 7527082316872943042590) (lf 434197) (lf 434197)) (node (lf 499765) (lf 134150485868566) (lf 499765) (lf 499765)) (lf 1990851) (lf 3440987)) (node (node (lf 1368227) (lf 9298077842039919706156) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 127556637229126) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726061) (lf 1008913529518686238))) (node (node (node (lf 13221601413) (lf 1008913531800387648) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 7896107289032050409536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12544308436063486623812) (lf 16980549853)) (node (node (lf 918828891648401546) (lf 8264952072126085890064) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407757334) (lf 134149814779916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709622509769) (lf 3391797)) (node (node (lf 5838921751) (lf 8265006123018195828766) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 1507384) (lf 4228309039) (lf 4228309039)) (lf 16443547845) (lf 3228009)) (node (node (lf 1368103) (lf 8264961095818015064110) (lf 1368103) (lf 1368103)) (lf 12101460469257547055112) (lf 16040911023) (lf 963864889196724268))) (node (node (node (lf 11208351879) (lf 1008918473160097859) (lf 11208351879) (lf 11208351879)) (node (lf 167130062766124) (lf 9298113886230101524552) (lf 167130062766124) (lf 167130062766124)) (lf 65426915254343) (lf 3219847)) (node (node (lf 96217938911371) (lf 7896107262643771342864) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825655861) (lf 1163278) (lf 3825655861) (lf 3825655861)) (lf 15101305037) (lf 3522881)) (node (node (lf 3825393673) (lf 7084333445201925619756) (lf 3825393673) (lf 3825393673)) (node (lf 106115624304824) (lf 135253218738246) (lf 106115624304824) (lf 106115624304824)) (lf 16577781959) (lf 3441021)) (node (node (lf 15637733541) (lf 8265096203806836424750) (lf 15637733541) (lf 15637733541)) (lf 1044953874296242312) (lf 1108019665060905138) (lf 1008901980485435427)))) (node (node (node (node (lf 1335429) (lf 1008913530995081268) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 8265060178308352278580) (lf 15772000427) (lf 15772000427)) (lf 1062962225558880396) (lf 974951)) (node (node (lf 5033271307) (lf 7379409277394614468624) (lf 5033271307) (lf 5033271307)) (node (lf 93089501971846011145191444) (lf 107761266884616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 118211661586583) (lf 3490073)) (node (node (lf 1204243) (lf 8264916051025648255006) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 8707691946493453205524) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3342675)) (node (node (lf 105014031999119) (lf 7527136367765052981292) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747289221) (lf 9002983976757023670310) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458493610) (lf 774708756708950046))) (node (node (node (lf 2483134469) (lf 900827140743299136) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 8265042165009354391606) (lf 130304812884109) (lf 130304812884109)) (lf 16309199059) (lf 7986683961)) (node (node (lf 5167751181) (lf 7084333429808762830864) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 7231790286609372577804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401673) (lf 3162407)) (node (node (lf 117110136283269) (lf 9297969747952281223198) (lf 117110136283269) (lf 117110136283269)) (node (lf 1024061) (lf 101166076067876) (lf 1024061) (lf 1024061)) (lf 7047258149) (lf 3375457)) (node (node (lf 10773132750418740527108) (lf 9298167914032467279916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 129756868477016) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906676909) (lf 810742501865848876))) (node (node (node (lf 1105927) (lf 918844288233209928) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 7896125303430559924288) (lf 131403384938639) (lf 131403384938639)) (lf 134705007239381) (lf 210014640652350)) (node (node (lf 1140973575) (lf 7527091316375616405520) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 101164465455116) (lf 101717107859607) (lf 101717107859607)) (lf 123159866687688) (lf 3424567)) (node (node (lf 100615985488007) (lf 8265042151815214858270) (lf 100615985488007) (lf 100615985488007)) (node (lf 516143) (lf 130854232637496) (lf 516143) (lf 516143)) (lf 7047274535) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 7822284274044454305838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 110514274869385) (lf 1958121) (lf 1008913530458210348))) (node (node (node (lf 13356032135) (lf 963886874261880899) (lf 13356032135) (lf 13356032135)) (node (lf 167130062749712) (lf 8265096220299510841420) (lf 167130062749712) (lf 167130062749712)) (lf 65426781003799) (lf 3416479)) (node (node (lf 783705509597364358) (lf 7896125277042280857616) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 466999) (lf 101164599672846) (lf 466999) (lf 466999)) (lf 16980353229) (lf 3227973)) (node (node (lf 5972860937) (lf 9297942734051098345516) (lf 5972860937) (lf 5972860937)) (node (lf 614467) (lf 1949806) (lf 614467) (lf 614467)) (lf 1908841) (lf 3383707)) (node (node (lf 12416491657) (lf 7084369478396991160372) (lf 12416491657) (lf 12416491657)) (lf 15772262603) (lf 8389566549) (lf 1135002774548742190)))) (node (node (node (node (lf 1335431) (lf 900827140072210486) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8265105214304626065460) (lf 1417261) (lf 1417261)) (lf 7449698319) (lf 7986667575)) (node (node (lf 13624254603) (lf 9297870661063897497616) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 127552476479496) (lf 101716973740197) (lf 101716973740197)) (lf 135804116066455) (lf 3473693)) (node (node (lf 10134659219) (lf 7084333437505344225310) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 9076770943156391444500) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3539285)) (node (node (lf 122058542669974) (lf 9298023798844391161900) (lf 122058542669974) (lf 122058542669974)) (node (lf 8412670170696942895236) (lf 108864805060676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68726792429645) (lf 819744752982736926))) (node (node (node (lf 4630814725) (lf 954868679756505152) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 8265060179407863906358) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16309182611) (lf 7047159865)) (node (node (lf 112711552835723) (lf 8264925050528321617936) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 91268860657676) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 3457327)) (node (node (lf 116560313360516) (lf 7822239229252087496734) (lf 116560313360516) (lf 116560313360516)) (node (lf 12685058221) (lf 135250937036836) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 3514795)) (node (node (lf 12148121765) (lf 7822230230848925761582) (lf 12148121765) (lf 12148121765)) (lf 40136939708425) (lf 130307497500845) (lf 864785697394393132))) (node (node (node (lf 1543626759) (lf 1008916274136809507) (lf 1543626759) (lf 1543626759)) (node (lf 1071952929991475342) (lf 8265096213702441074752) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 134704470204565) (lf 2072801)) (node (node (lf 2080497675) (lf 9297978747454954586128) (lf 2080497675) (lf 2080497675)) (node (lf 135801968320663) (lf 118756651761676) (lf 135801968320663) (lf 135801968320663)) (lf 1827037) (lf 3440955)) (node (node (lf 819742003734659206) (lf 9298077834343338311710) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 118760409858116) (lf 12953575583) (lf 12953575583)) (lf 6912794663) (lf 3424633)) (node (node (lf 15503581351) (lf 7822320302841473335342) (lf 15503581351) (lf 15503581351)) (lf 128107668906181) (lf 7852679251) (lf 810743601377476654))) (node (node (node (lf 4899086345) (lf 1135023667417153620) (lf 4899086345) (lf 4899086345)) (node (lf 12282405043) (lf 9298167931624653324364) (lf 12282405043) (lf 12282405043)) (lf 12618104419557713788950) (lf 3514795)) (node (node (lf 1187857) (lf 9298113855443775946768) (lf 1187857) (lf 1187857)) (node (lf 532537) (lf 82473304375316) (lf 532537) (lf 532537)) (lf 14967038111) (lf 3375433)) (node (node (lf 1261056277933637652) (lf 7527082324569524437036) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1663171) (lf 134154915053656) (lf 1663171) (lf 1663171)) (lf 1908967) (lf 3506559)) (node (node (lf 101166211170440) (lf 8264961099116549947444) (lf 101166211170440) (lf 101166211170440)) (lf 59928551710733) (lf 139104664576213) (lf 878307492533633076)))) (node (node (node (node (lf 1597579) (lf 963870386754863158) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 7527136373262611120182) (lf 59926403964941) (lf 59926403964941)) (lf 183625824419854) (lf 135805928259798)) (node (node (lf 909820592747806859) (lf 7084324422609508073488) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859493557) (lf 108860778528776) (lf 134702859493557) (lf 134702859493557)) (lf 9076770979996205891734) (lf 3408159)) (node (node (lf 945853788350218387) (lf 9297942726354516951070) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575917) (lf 108861718052886) (lf 4362575917) (lf 4362575917)) (lf 1892515) (lf 3473751)) (node (node (lf 319523) (lf 9298059827641410191404) (lf 319523) (lf 319523)) (node (lf 5839052807) (lf 134153572876356) (lf 5839052807) (lf 5839052807)) (lf 13429720636300764741676) (lf 900806791725080606))) (node (node (node (lf 11074084997) (lf 963875879145463872) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 9298122883533751631926) (lf 3154436111) (lf 3154436111)) (lf 46734814781461) (lf 2072701)) (node (node (lf 112711552835717) (lf 7379508356586416799760) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 1146892) (lf 65424633159703) (lf 65424633159703)) (lf 794713) (lf 3309873)) (node (node (lf 2080563207) (lf 7379562407478526738462) (lf 2080563207) (lf 2080563207)) (node (lf 4362592311) (lf 129753513033766) (lf 4362592311) (lf 4362592311)) (lf 15638241477) (lf 3260771)) (node (node (lf 15369412773) (lf 7084369475098456277038) (lf 15369412773) (lf 15369412773)) (lf 57730333745221) (lf 909419) (lf 918828892922937388))) (node (node (node (lf 10134560903) (lf 954875282128011340) (lf 10134560903) (lf 10134560903)) (node (lf 4362461229) (lf 9298167925027583557696) (lf 4362461229) (lf 4362461229)) (lf 9002984002601856041108) (lf 16913268928)) (node (node (lf 96216999387275) (lf 7896071233846752313360) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 82472901722126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3375425)) (node (node (lf 963870386419851398) (lf 9298122870339612098590) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 118760544075846) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3219847)) (node (node (lf 127005875364007) (lf 7896125293534955274286) (lf 127005875364007) (lf 127005875364007)) (lf 1044953874296258756) (lf 16443662515) (lf 864786796906020910))) (node (node (node (lf 13490004103) (lf 1135024762163740739) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 9298167937122211463254) (lf 16308953267) (lf 16308953267)) (lf 119311441748119) (lf 3211529)) (node (node (lf 1140957193) (lf 6420241643651337650206) (lf 1140957193) (lf 1140957193)) (node (lf 12953526453) (lf 1212436) (lf 12953526453) (lf 12953526453)) (lf 23623114840) (lf 3359055)) (node (node (lf 19059081228) (lf 9297969755648862617644) (lf 19059081228) (lf 19059081228)) (node (lf 97926681115943860034904130) (lf 135255903092846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1908937) (lf 783715955024183312)) (node (node (lf 127555698196616) (lf 7822284277342989189172) (lf 127555698196616) (lf 127555698196616)) (lf 130305886871749) (lf 139104664330421) (lf 918841538447507508))))) (node (node (node (node (node (lf 1106053) (lf 963869282075697204) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 8265042163909842763828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 130305886822541) (lf 1135041811574325428)) (node (node (lf 900799099506311300) (lf 6641539514444890226704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864357) (lf 82472499068936) (lf 64325255864357) (lf 64325255864357)) (lf 119311441649815) (lf 3375385)) (node (node (lf 9731948684) (lf 7527046288075924013086) (lf 9731948684) (lf 9731948684)) (node (lf 417835) (lf 8707601874500905631764) (lf 417835) (lf 417835)) (lf 123709958095064) (lf 3227987)) (node (node (lf 1288063580368977934) (lf 8264961094718503436332) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 112713432342661) (lf 118758396592166) (lf 112713432342661) (lf 112713432342661)) (lf 16040943819) (lf 954870333050617872))) (node (node (node (lf 1409359877) (lf 1135007172595253302) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 7527172402059630149686) (lf 130303739125901) (lf 130303739125901)) (lf 5839151123) (lf 7986913369)) (node (node (lf 5167521805) (lf 9297933711458680799248) (lf 5167521805) (lf 5167521805)) (node (lf 134702322458773) (lf 6789041407241773760524) (lf 134702322458773) (lf 134702322458773)) (lf 5973401685) (lf 3195173)) (node (node (lf 696341) (lf 7822230222052832739358) (lf 696341) (lf 696341)) (node (lf 8389107765) (lf 135249997512726) (lf 8389107765) (lf 8389107765)) (lf 1990819) (lf 3490139)) (node (node (lf 1400995) (lf 8265096202707324796972) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 129755660517446) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104127639757) (lf 1134996726899245086))) (node (node (node (lf 11074183301) (lf 1135012670153392192) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 8265042170506912530496) (lf 96218744414351) (lf 96218744414351)) (lf 12544182333624451366932) (lf 139104664527037)) (node (node (lf 918828891447050372) (lf 9297969740255699828752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 6789140486433576091660) (lf 101717107957927) (lf 101717107957927)) (lf 123709622493385) (lf 3424565)) (node (node (lf 100615985488019) (lf 9298023791147809767454) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 118759604551736) (lf 4228309023) (lf 4228309023)) (lf 16443547813) (lf 3178861)) (node (node (lf 56628540203047) (lf 9297978763947629002798) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527523827993837576) (lf 131407344877742) (lf 1008900880973791267))) (node (node (node (lf 13355835527) (lf 1008918479804039244) (lf 13355835527) (lf 13355835527)) (node (lf 167128854790160) (lf 8265105225299742343240) (lf 167128854790160) (lf 167128854790160)) (lf 48934106488855) (lf 3260675)) (node (node (lf 96217938911367) (lf 8265042144118633463824) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825655861) (lf 118756785979406) (lf 3825655861) (lf 3825655861)) (lf 16980386013) (lf 3547567)) (node (node (lf 5972877321) (lf 7379481350381815316524) (lf 5972877321) (lf 5972877321)) (node (lf 1597507) (lf 1769560) (lf 1597507) (lf 1597507)) (lf 16577781927) (lf 3506557)) (node (node (lf 12416508041) (lf 8265105211006091182126) (lf 12416508041) (lf 12416508041)) (lf 1663051) (lf 2007157) (lf 1008901984982138926)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 9298077846437966217268) (lf 11745452171) (lf 11745452171)) (lf 1062970472097464460) (lf 974935)) (node (node (lf 9814001136676590682123) (lf 7526983229984559317008) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 93091568025198314593337380) (lf 108860778528776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804653068487) (lf 3375389)) (node (node (lf 1543675923) (lf 9297933719155262193694) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 9002839851673342902292) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3375445)) (node (node (lf 122606218043535) (lf 7822284272944942678060) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172896167502018) (lf 7969885253729721565240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1941613) (lf 783715955963707422))) (node (node (node (lf 4630618117) (lf 918839888039215168) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 9298059833138968330294) (lf 846771849111306380) (lf 846771849111306380)) (lf 14295916691) (lf 7852597337)) (node (node (lf 81000834017446539126980612) (lf 7379481334988652527632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 82472767504396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 729175) (lf 3211559)) (node (node (lf 98966046916740) (lf 7084369466302363254814) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559221) (lf 1343524) (lf 12953559221) (lf 12953559221)) (lf 7852630117) (lf 3408225)) (node (node (lf 10773348927599370608674) (lf 6715425586424339398702) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1646665) (lf 135254426697816) (lf 1646665) (lf 1646665)) (lf 16980484301) (lf 878300894926897196))) (node (node (node (lf 1006706695) (lf 954873077803057187) (lf 1006706695) (lf 1006706695)) (node (lf 131404458745999) (lf 8265060184905422045248) (lf 131404458745999) (lf 131404458745999)) (lf 134704738771141) (lf 25636552766)) (node (node (lf 25840603766799) (lf 7822239221555506102288) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669463) (lf 8707691942095406694412) (lf 135802102669463) (lf 135802102669463)) (lf 123159866671304) (lf 3506487)) (node (node (lf 118208171532423) (lf 9298059819944828796958) (lf 118208171532423) (lf 118208171532423)) (node (lf 516127) (lf 134152767569976) (lf 516127) (lf 516127)) (lf 7986864231) (lf 3252619)) (node (node (lf 10847144912192639614982) (lf 7896071250339426730030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 128107668906183) (lf 1941737) (lf 1135001675037114412))) (node (node (node (lf 1122313) (lf 1008922877850550356) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9298113888429124780108) (lf 1466419) (lf 1466419)) (lf 65426780905495) (lf 3424517)) (node (node (lf 783713206245908618) (lf 8265060158517142978576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362543157) (lf 108861181181966) (lf 4362543157) (lf 4362543157)) (lf 1135030266232471756) (lf 3293509)) (node (node (lf 5973155861) (lf 6715425585324827770924) (lf 5973155861) (lf 5973155861)) (node (lf 680003) (lf 1998964) (lf 680003) (lf 680003)) (lf 7047258185) (lf 3408255)) (node (node (lf 15637880997) (lf 7379517383576880857140) (lf 15637880997) (lf 15637880997)) (lf 13758980235) (lf 8389566517) (lf 819754099167117364)))) (node (node (node (node (lf 1597575) (lf 918834384642424867) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 9298122882434240004148) (lf 3020251173) (lf 3020251173)) (lf 7449665551) (lf 7986667575)) (node (node (lf 11476787339) (lf 6420241635954756255760) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 134149546344456) (lf 101716973740181) (lf 101716973740181)) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 12013707411) (lf 7822203200455068467230) (lf 12013707411) (lf 12013707411)) (node (lf 104466222563498) (lf 9003074038853966594068) (lf 104466222563498) (lf 104466222563498)) (lf 1925351) (lf 3359063)) (node (node (lf 122058542669966) (lf 7527172396562072010796) (lf 122058542669966) (lf 122058542669966)) (node (lf 8412670172895966150788) (lf 118760409858116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68726792429613) (lf 864780749256523806))) (node (node (node (lf 78582687194285503361908741) (lf 954870336271843392) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8707709974640019669132) (lf 9298077847537477845046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8929188018558074372242) (lf 1693418338862825528)) (node (node (lf 95117487743109) (lf 9297942718657935556624) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772698647) (lf 101164465455116) (lf 31339772698647) (lf 31339772698647)) (lf 729173) (lf 3178801)) (node (node (lf 1237015) (lf 7896026205547059920926) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 101166210285606) (lf 16980091061) (lf 16980091061)) (lf 7852564517) (lf 3539297)) (node (node (lf 11611185285) (lf 7896017207143898185774) (lf 11611185285) (lf 11611185285)) (lf 57730333745223) (lf 139104127393965) (lf 878307491996762156))) (node (node (node (lf 2617368583) (lf 1008916280780783688) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664260750) (lf 9298113881832055013440) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9003002018649834406084) (lf 2072769)) (node (node (lf 2080497671) (lf 7379562399781945344016) (lf 2080497671) (lf 2080497671)) (node (lf 7010591510958326464662) (lf 129751768203276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810643) (lf 3506491)) (node (node (lf 963857191810515078) (lf 8265096195010743402526) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292335) (lf 127556503011396) (lf 12819292335) (lf 12819292335)) (lf 16040927463) (lf 3449251)) (node (node (lf 12282290311) (lf 7896107279136445759534) (lf 12282290311) (lf 12282290311)) (lf 119310502109321) (lf 7986896979) (lf 819750793317302307))) (node (node (node (lf 9740205138888510980100) (lf 1008923970718318659) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 8265105231896812109908) (lf 12148170899) (lf 12148170899)) (lf 12618104419557713690646) (lf 3547567)) (node (node (lf 9346855575561) (lf 8265105194513416765456) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719541) (lf 90169885884436) (lf 106115288719541) (lf 106115288719541)) (lf 1843297) (lf 3457353)) (node (node (lf 1261056277933637640) (lf 7822230229749414133804) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1728707) (lf 134155988795496) (lf 1728707) (lf 1728707)) (lf 15638257865) (lf 3539327)) (node (node (lf 127555698213028) (lf 9297978767246163886132) (lf 127555698213028) (lf 127555698213028)) (lf 59928551661581) (lf 139104664576181) (lf 900818892459933748)))) (node (node (node (node (lf 1335443) (lf 963870381587324982) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 7822284278442500816950) (lf 3020201997) (lf 3020201997)) (lf 183625824387086) (lf 135805928259766)) (node (node (lf 1155085) (lf 7379472327789397770256) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 118756383326216) (lf 101716973625493) (lf 101716973625493)) (lf 9076798002144061472918) (lf 3440927)) (node (node (lf 1220629) (lf 6715425577628246376478) (lf 1220629) (lf 1220629)) (node (lf 532541) (lf 1228822) (lf 532541) (lf 532541)) (lf 1990891) (lf 3490135)) (node (node (lf 352291) (lf 7822338316140471222316) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 8781623064364780814404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13429788191944845393964) (lf 900827138461597726))) (node (node (node (lf 13221568645) (lf 963877535526600768) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 9298167919530025418806) (lf 7449468967) (lf 7449468967)) (lf 48933972254741) (lf 208915598835772)) (node (node (lf 774698310208405636) (lf 7527082309176361648144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 118756651761676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 729161) (lf 3277107)) (node (node (lf 3691241495) (lf 7527136360068471586846) (lf 3691241495) (lf 3691241495)) (node (lf 4362592303) (lf 130853024677926) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3309923)) (node (node (lf 99517413499013) (lf 7379517380278345973806) (lf 99517413499013) (lf 99517413499013)) (lf 48933166948361) (lf 909415) (lf 918841537910636588))) (node (node (node (lf 11208302727) (lf 954875284275494988) (lf 11208302727) (lf 11208302727)) (node (lf 3154485265) (lf 7822338331533634011208) (lf 3154485265) (lf 3154485265)) (lf 9003002017000365523092) (lf 3162371)) (node (node (lf 87420906365063) (lf 8265006115321614434320) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651826838) (lf 90169483231246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728715) (lf 3408193)) (node (node (lf 1543675913) (lf 9298167906335885885470) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047702584) (lf 127556637229126) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577847527) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 8265060175009817395246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 972888033719779464) (lf 16577880275) (lf 878307492130979886))) (node (node (node (lf 9731907717) (lf 1135030262339436640) (lf 9731907717) (lf 9731907717)) (node (lf 16308920467) (lf 76974940848136) (lf 16308920467) (lf 16308920467)) (lf 122610110881991) (lf 3293449)) (node (node (lf 1224988445433233416) (lf 6641602572536254922782) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105565532897460) (lf 118757188632596) (lf 105565532897460) (lf 105565532897460)) (lf 2883681) (lf 3408207)) (node (node (lf 19059408916) (lf 7084369473998944649260) (lf 19059408916) (lf 19059408916)) (node (lf 97926681079912863791333380) (lf 135256305746036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449976939) (lf 810737552788455440)) (node (node (lf 1400875) (lf 7896071253637961613364) (lf 1400875) (lf 1400875)) (lf 112713566560397) (lf 1135041812513980628) (lf 954862082686615587))))) (node (node (node (node (node (lf 1138821) (lf 1008905283517022260) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 9298059832039456702516) (lf 11745468587) (lf 11745468587)) (lf 1062970472097464516) (lf 2023543)) (node (node (lf 1138699) (lf 6715326490739862650896) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 90169080578056) (lf 64325255864341) (lf 64325255864341)) (lf 135804250415255) (lf 3408153)) (node (node (lf 9731948680) (lf 7822194193255813709854) (lf 9731948680) (lf 9731948680)) (node (lf 1414164371881738282) (lf 7969741118750436147220) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 876645) (lf 3277139)) (node (node (lf 157234323775510) (lf 9297978762848117375020) (lf 157234323775510) (lf 157234323775510)) (node (lf 117111478853765) (lf 129753513033766) (lf 117111478853765) (lf 117111478853765)) (lf 16040943787) (lf 963849490866135056))) (node (node (node (lf 2483101701) (lf 1135014320695902262) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 7822320307239519846454) (lf 103915460010125) (lf 103915460010125)) (lf 102158438002440724053245970) (lf 7986913337)) (node (node (lf 42334217707533) (lf 6641611572038928285712) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 8559928838321111941132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510288983) (lf 3227941)) (node (node (lf 5704687637) (lf 7896017198347805163550) (lf 5704687637) (lf 5704687637)) (node (lf 499757) (lf 101165136543766) (lf 499757) (lf 499757)) (lf 8929278100447367282850) (lf 3539291)) (node (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 8560262136579375169606) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130307900154029) (lf 1135014319085289502))) (node (node (node (lf 13221666949) (lf 1135012667535679552) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 9298059838636526469184) (lf 131403384971407) (lf 131403384971407)) (lf 12544308436063486623764) (lf 1139544861982818492)) (node (node (lf 918828891648401540) (lf 7084369458605781860368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015777091751) (lf 7305649320498383061004) (lf 105015777091751) (lf 105015777091751)) (lf 123159866687700) (lf 3359031)) (node (node (lf 118208171532435) (lf 7822320294045380313118) (lf 118208171532435) (lf 118208171532435)) (node (lf 516151) (lf 127555697705016) (lf 516151) (lf 516151)) (lf 15369543845) (lf 3244397)) (node (node (lf 10846928735012479320070) (lf 7379562416274619760686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12101532535098123534344) (lf 16040960233) (lf 1008900885470511148))) (node (node (node (lf 11208417415) (lf 1135019267223158860) (lf 11208417415) (lf 11208417415)) (node (lf 1369129474180087824) (lf 9298122893429356281928) (lf 1369129474180087824) (lf 1369129474180087824)) (lf 65426915254295) (lf 3293443)) (node (node (lf 6420178585566483398790) (lf 9298059812248247402512) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543159) (lf 129751902421006) (lf 4362543159) (lf 4362543159)) (lf 14832804045) (lf 3178821)) (node (node (lf 5973155863) (lf 7895990184446622285868) (lf 5973155863) (lf 5973155863)) (node (lf 565315) (lf 1900648) (lf 565315) (lf 565315)) (lf 15503777959) (lf 3539325)) (node (node (lf 15637880999) (lf 9298122879135705120814) (lf 15637880999) (lf 15637880999)) (lf 630859) (lf 8389566579) (lf 1008901980485607470)))) (node (node (node (node (lf 1138823) (lf 864791194952532022) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 8265096207105371308084) (lf 15772016811) (lf 15772016811)) (lf 8707854107422429315212) (lf 974903)) (node (node (lf 9597722763) (lf 7822131135164449013776) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1114120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 122609976533143) (lf 3391773)) (node (node (lf 3422724115) (lf 6641611579735509680158) (lf 3422724115) (lf 3422724115)) (node (lf 1564851) (lf 118757188632596) (lf 1564851) (lf 1564851)) (lf 1990885) (lf 3391829)) (node (node (lf 104464276177038) (lf 7896071249239915102252) (lf 104464276177038) (lf 104464276177038)) (node (lf 7822338331541218279556) (lf 118759604551736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68726792478797) (lf 810737553727979550))) (node (node (node (lf 2483200005) (lf 918841539252813888) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 7822338321638029361206) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16309215443) (lf 7852597305)) (node (node (lf 95117487743115) (lf 7527055287578597376016) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857884217955877012) (lf 82472767504396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510288981) (lf 3309863)) (node (node (lf 116558232961156) (lf 7379517371482252951582) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 129753378816036) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 3473761)) (node (node (lf 10773348923200854310916) (lf 7084360467899201519662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 134155988795496) (lf 48933166964805) (lf 48933166964805)) (lf 16980484269) (lf 819749701120606252))) (node (node (node (lf 2617319431) (lf 954873085252239432) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 9298077853035035983936) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311307415701) (lf 25636487230)) (node (node (lf 2080514063) (lf 7896026197850478526480) (lf 2080514063) (lf 2080514063)) (node (lf 135801968418983) (lf 108861046964236) (lf 135801968418983) (lf 135801968418983)) (lf 680011) (lf 3359035)) (node (node (lf 118209782210711) (lf 7896125284738862252062) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 108864805060676) (lf 12953575607) (lf 12953575607)) (lf 7449927719) (lf 3375481)) (node (node (lf 12282355879) (lf 8265006131814288850990) (lf 12282355879) (lf 12282355879)) (lf 119310502125705) (lf 15973843176) (lf 1135014320024813612))) (node (node (node (lf 1140924423) (lf 1135023665269669972) (lf 1140924423) (lf 1140924423)) (node (lf 3691421747) (lf 8265105227498765598796) (lf 3691421747) (lf 3691421747)) (lf 12618104419557713788998) (lf 3449251)) (node (node (lf 783713206245908614) (lf 9298077826646756917264) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362543157) (lf 118756785979406) (lf 4362543157) (lf 4362543157)) (lf 15101321431) (lf 3162439)) (node (node (lf 5973155849) (lf 7084360466799689891884) (lf 5973155849) (lf 5973155849)) (node (lf 1614019) (lf 2015350) (lf 1614019) (lf 1614019)) (lf 1621353597059760200) (lf 3441023)) (node (node (lf 15637717129) (lf 7527091336166825705524) (lf 15637717129) (lf 15637717129)) (lf 1053954476615417994) (lf 7852433461) (lf 864790088797028387)))) (node (node (node (node (lf 1204363) (lf 918841538581725238) (lf 1204363) (lf 1204363)) (node (lf 3020251149) (lf 9298167918430513791028) (lf 3020251149) (lf 3020251149)) (lf 183625824419910) (lf 135805995245751)) (node (node (lf 13624270987) (lf 6641602564839673528336) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447589) (lf 101164197019656) (lf 103916265447589) (lf 103916265447589)) (lf 8191327264458147414166) (lf 3522845)) (node (node (lf 12013723795) (lf 7895990176750040891422) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 90170020102166) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3408215)) (node (node (lf 999903581552427150) (lf 7822320301741961707564) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 127556503011396) (lf 1630279) (lf 1630279)) (lf 68726792233005) (lf 864777994370547742))) (node (node (node (lf 9463472261) (lf 963875879145439267) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 8265096208204882935862) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1744981) (lf 1693418338862694456)) (node (node (lf 112709673787525) (lf 6715425569931664982032) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 107761535320076) (lf 65424767508503) (lf 65424767508503)) (lf 6510288969) (lf 3211569)) (node (node (lf 2080563219) (lf 8264961087021922041886) (lf 2080563219) (lf 2080563219)) (node (lf 16980091053) (lf 1359910) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 3162467)) (node (node (lf 15369347237) (lf 8264952088618760306734) (lf 15369347237) (lf 15369347237)) (lf 48933166964745) (lf 9298226494919463764140) (lf 900814494413422636))) (node (node (node (lf 4765048839) (lf 1135017068199903304) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 8265105220901695832128) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8117540287063797563540) (lf 16980385985)) (node (node (lf 3154370575) (lf 7527136352371890192400) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651925158) (lf 81373390077966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810635) (lf 3522875)) (node (node (lf 963870386419851410) (lf 9298113863140357341214) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292319) (lf 134153572876356) (lf 12819292319) (lf 12819292319)) (lf 16577798375) (lf 3539321)) (node (node (lf 15503646887) (lf 8265042160611307880494) (lf 15503646887) (lf 15503646887)) (lf 128106595131529) (lf 16577896691) (lf 819750800632234030))) (node (node (node (lf 9731907719) (lf 1008923977362178134) (lf 9731907719) (lf 9731907719)) (node (lf 16308936883) (lf 9298122900026426048596) (lf 16308936883) (lf 16308936883)) (lf 12618104419007622332438) (lf 3383707)) (node (node (lf 1140973581) (lf 9298122862643030704144) (lf 1140973581) (lf 1140973581)) (node (lf 12416639157) (lf 91269397528596) (lf 12416639157) (lf 12416639157)) (lf 23623114840) (lf 3391821)) (node (node (lf 1261056277933621256) (lf 7896017206044386557996) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1613893) (lf 134156257230956) (lf 1613893) (lf 1613893)) (lf 1908965) (lf 112163272884259)) (node (node (lf 127554490237064) (lf 7379562419573154644020) (lf 127554490237064) (lf 127554490237064)) (lf 1495237412451287052) (lf 139104664461525) (lf 900827139937992756)))) (node (node (node (node (lf 1597587) (lf 1008906378532118582) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 7896071254737473241142) (lf 7315234853) (lf 7315234853)) (lf 1504262753647902734) (lf 135805928128694)) (node (node (lf 3020005387) (lf 7822194185559232315408) (lf 3020005387) (lf 3020005387)) (node (lf 134702591025317) (lf 127552476479496) (lf 134702591025317) (lf 134702591025317)) (lf 9076798001593970114710) (lf 3490079)) (node (node (lf 172051) (lf 7084360459103108497438) (lf 172051) (lf 172051)) (node (lf 8389140541) (lf 118757322850326) (lf 8389140541) (lf 8389140541)) (lf 1925315) (lf 3359067)) (node (node (lf 417827) (lf 7896125292435443646508) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 9076770969544670511172) (lf 127008023060679) (lf 127008023060679)) (lf 13429788191944442740780) (lf 954852741804097566))) (node (node (node (lf 10000375941) (lf 1008911880586788928) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 7527172407557188288576) (lf 7449468943) (lf 7449468943)) (lf 64327403610133) (lf 208915598770236)) (node (node (lf 918813498284261508) (lf 7822230214356251344912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 127552744914956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622509781) (lf 3326259)) (node (node (lf 5838725143) (lf 7822284265248361283614) (lf 5838725143) (lf 5838725143)) (node (lf 4362592287) (lf 135251071254566) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 3342691)) (node (node (lf 125906229502117) (lf 7527091332868290822190) (lf 125906229502117) (lf 125906229502117)) (lf 57729259970569) (lf 909359) (lf 954857689941966892))) (node (node (node (lf 13355786375) (lf 963882483530252364) (lf 13355786375) (lf 13355786375)) (node (lf 4362461201) (lf 8265060189303468556360) (lf 4362461201) (lf 4362461201)) (lf 9003002018649834291348) (lf 3187075)) (node (node (lf 96216999387271) (lf 9298023783451228373008) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653868811560468630) (lf 91268994875406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122060556353738) (lf 3440961)) (node (node (lf 3825393685) (lf 6641611587432091074604) (lf 3825393685) (lf 3825393685)) (node (lf 12953575609) (lf 129755660517446) (lf 12953575609) (lf 12953575609)) (lf 16040911047) (lf 3391869)) (node (node (lf 12416508069) (lf 9298077843139431333934) (lf 12416508069) (lf 12416508069)) (lf 1044945627757707400) (lf 16577880243) (lf 900827139535339566))) (node (node (node (lf 110510650499205) (lf 1135030264486920288) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 76974940848136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804653084887) (lf 3522827)) (node (node (lf 79724190736521) (lf 6715389548831227346974) (lf 79724190736521) (lf 79724190736521)) (node (lf 516157) (lf 129752305074196) (lf 516157) (lf 516157)) (lf 23623114840) (lf 3457359)) (node (node (lf 19059408908) (lf 7379517379178834346028) (lf 19059408908) (lf 19059408908)) (node (lf 97926681115941660810297348) (lf 8707691955289546227748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960235) (lf 864780748316999696)) (node (node (lf 3154485291) (lf 8265006135112823734324) (lf 3154485291) (lf 3154485291)) (lf 130305886871693) (lf 1135041812513980596) (lf 954862087988478004))))))
set_option maxRecDepth 524288 in
private def p23025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd421a4cf3865618f21c8c36f07210e361b7838c99b7158c66d4c2380d6308a620c36f18812fe62758bf8846f0c4c18882d6846308c4186823699e3017c6134cef825a33b600b80bc99d7157c61c42dd879e0dc424182dc99530c3c1848ca899a314fc6684ce986aa2f7a34ac695060e1ccc36a4ce787da1032672c2c50629338e292851b0c3533862ae84811811337e2ae861a99bb025c075470f8ec21c3a2ecc5d909be046421a4c2580d630921bfc36706fd332619a8314993f019c0d182d3193d32fe0cd8cbe8e33134438c87550e4515260328c268a5314a42a4856e891b0b346644489891a122266dc37100d2124c1d44cd98d560992134c19b04d1331e29d844f198d1b3e3b586cf060d331619982ae8ed3066c662445f8072021222dc45b09aa117a1c9c36f072509a60e582690d571da43554cd78a1e186a66ac34f05aa0c2c1b14cd186de010c668429585320a5418a4cd38afa166a668c4050721330e20183fd09bd122624484de85a3014466142cf859e0b4418a4cc786de331a667c68f0d35333610783149997175c30d4cc7808e331a0e6c19b0aa60732664c4870c3d331e1e98392998b08ec0e54cc386d21544231839c99530d5c65446f18dd21bc2660c4db080d120628e85c488f7120423d84de997f08f40e5449d8a3a17f224dc49b09b2127261ac06b186932f62a1844d18e51cde1b787368cfb1ca433e42dd8ac6017c1d442db85b60c3c16e40c1806e03fc0604cbb801200140a94cb9800a05521d1c37107450e9e03283a6856306e409582ad85620c2c1564cb78c9a2d165e38186952b1384543c4ef0a09056e0ad8af902d62d120adc16902de2bf20abc15b0022055a144ca81152a0a245434cb5996a2bf45a2815f163d32d665a8af902ce2bca65ac16d02c22c62659c1130259181627084c50a091806302850f0c0132c62f685ef14a932be2a381c0995b023c05e4cab8b8a173a654c2af05f907761ab835903b9329e1aa82d4994b044c0aa41af833200ac11181ae9947175c6044ca1811e03aa310c08f01cd030604780c08c3f187c28b862097d32fa426f4c9f8aca077264ec35118591dd61b784e109c60e5236bc775060e1b9436b4c9b857e1dbc365c7550d9532661178237041202fa64bc4f10a09325604780be992710ac2f14c91811e03a2647c1a504120082646cbc10259322e1a883629913004c2934c8784e60c52642c047025d320e0d185610a4d3206077867898ff07ac1164c7d98fa23142f588be98fb17b42f788f298f701d4352c6a50eb619ea35cc74d0d711da63ac86b48ddf01d437787590cf11c363b4876b0e1931e6008801701d131de103824e98eb1d8c388c7550e2131ce1b783d5007a0e4a638c62316d91d7e17582f3143119ae3af866b18df1cb427d47538ec618dc337c66f0ea50df61b3837c955700ac0198aaa98db06640d74c6b80b602122ecc5d909bd31a6103809501cd319e55d80f715c53196089812e818f0f9c1fb40c38186001c0634c6389ce0e0c2044c61868a17de09e818686930d2406b81888be717dc2f9852698bf18343244c5d8652165c31f41338e621ccc3704131826200240994663808e0e3a330c0030cc6198262dc58507dd0eae03483aa98b313f462bc64f18ab2f1439546898eaa1a221d5c3710926158c1d54c538a760e32628c27b0629313e273840c989b09cc16b4c4b802e0552624c36f034201240104c478852137a622c53f08020e52621c207045931062a3804907211bb639486ec987f1d6c3524c3d8ab230e208ac115062930ee04b80e8874b0dc41d24c3986e20e9a61bc55f0ace094261ac371186930be0da80208d3330bc34c4bd98b72095237fcbd90dfd30d62b383a69867068c0ee4117822e054a618c11302a530be3b5872a985b081c12a4c2b89ce115a614c563184f0dc41d54c2586e2159c1d54c238346159c0ee4c218b62102a340c74d0d011bee3b586fa8e8f1d343a34c1f8bae17f260ec5ad0b6226aa60dc4e308111ba63ad86e88e2b1dac38a4c198d1e1cb2338c6710dfd305e5e9872c8e3b1ccc38e4c158cde1c62609c32f17fd304636287550d212eee1a0834b138d1d162848bbb0e89303e10382508b67081c2d981b7045d2dc6285861c8c5b2dc4316862f16892dc65a3863116e118ce5a68b730c662dd2606c6730ec9302e0bf863f013a16345ff4c098aba1872603cbc50eb930165e98bf498070cbc1b14bf586462fd212cc2df06260962600c1a5034e0c525fecbfd06b92ffe103823297fb2ee43274bfb87da137a5fcc3370b6a191a312c6250c462dc25fbc06101d119de33b86c7057d2fd62f6863c97e72f6c1ae4bf18dba1a3e3b0868e97df06cc199822c97db0c7c18d899a97d703940ca4be98232064a361c7610d852f9e1b9837509bd2f96137828e97c7128c211844697c30a4c5ee4bdf84e62f76103833306292f6e5e986dc8e6f150c1c946e38d4603be3ac86aa81db03b400780ee8ceb19d4371465f8cbe1cdc2844bd98e961dc2359c74b0d652f5e089802097ab10a422c4bd38ec21d7a5e8c05901d12f3e0c48bcd8db62f2e3b58698979306245e3c7730d3f1ccc34f4bc58ed61da25e1c36306160b5a5e0c2fb177f0cb41b14bbd866608ba5ddc7590e6d2ee63b4876b0db52ede370817f0ce719cc34a4bb5863a05f25d9c3eb080d) (q (ReplayFast.packedGroup 6 0x387625e84bb095a299270dc06101e13866019853718d9385e2d880be991300546444d078a6e341a70ac0f900e9384e11480c49c2300fc05e4e0f80c603c2706c3491c172f341ae4e099a762f1c63046ef8dc632fa168c0510dde0b422bfc57f1905381e28a85b69c0b30fc35b4e03810615ec1ef4e01867e0d726ffc08303ed37f6055817e9bf7074c2b44de1834a068c127414d828e05340104bb38b5a13ac21484c10706378422a8bb30be5126e24d849f085213326fcc36f06e6101a2d4c5a90b42149a6fbc5f50bf2149a6facd3b1be7315427d4df186ae13cc0a781928c07145c28586029bdf0f8c1ee8559184d1c6e338871a9bdb0d5c0a5818e9bd716b42074de99bb6379e60c84fa9bcb376c6f1cc1909f937862b8839f07b5377e0c48ddd8d3213ea6edc327014605fa6ecc1cf04a5375e0ea82da9bab142c28a85b70b9d374e04e80c9020937462c083ee9b9f01dc08342578a8a0702129c2570622094a6e6c66b18b9372e2d684069b93073c16d4dc78c0e0b5a6e2c3551b87073c11bc23704a137063068db09b7f1c5c5e98d509b7b16e40e1835104a136ee218811a9b730d343274d71823a35c236bc60f04de1b5c3264db7842a0a2a3a9c75319e52f660648bd89b6b301c6a94db3839e09421fcc3e707f136c621184a308e536be0ec8ca69b5b16ac2d185269b5718346d4c3410c99369e3b38d509b4b1c742394da385f20d8a6d0c60f0c6d367e21184a30c1a111c386864c9b3b0d346bf4d9b89c614126cac0b51b2936661bb84549b2f06cc1534d95815e00826c9c1b303e5364613982aa9b1f136c2064d8d8a7e0e4a6c5c607026a0b6a6c4c1d505a917c62f88d7a9a6718dc699863c9b0f13742064d85817204226bdc3251af5360e365869c9b031a5c38947578cea1d5a6bfc60d0c9935f63ae8bf49af70a3c3628d798ec618f26bbc641045d35d60d982a89ae710a424b4d718bca0aaa6b7c60d0c1e28a2399c733081935b6195863e9ad717ac2f68a029ad316c46b3c0b90465359630782be9ac70a843004d3786b234da6b0c34d179219326afc5630745357604e858d0465356e2df864e9ab3048c0be46ff980a1db22c4c64f0dfe106a04cc4df046602642c483ee9aaf0abc189822e9aab02740c04d538bd618f26a8c5eb19e5353e38e86509a9b301c31e4d4b8c6e3526337876e9a8f108c3288d458daa1dca221c7110885350e1a882549a8318543264d3f8c1e050c15f4d3d978a34ee1a3860f0c9934e609381809a6f03843194d3581c20952699c66f0ec51c7638e87729a63181c3264d2f864a2fd409187650ce605f2696c3ef09bd34ae34786869a5304d430382d89a4f0bc455a4d25839e093a691c06907491c9e1e8872697af01845eb41cb8aa6072a664c6030bfa09cc6644c7b9a1203ec63d4d21811e03125f5c06317d5347e27981929a3b152c2b7c52b0add34460328cea8d5f0a7409845478a8e344233ec6af075a19f403a46a58d4a06c268dc4f3032934662ed827e9a2f010c1c74d158a8e01241ca4c5b8126316a689c6dd06b9161e2c382109a2301241c9447d88fa11e426f4663889e198a398c0470e6132fe2a78cbe8b170fac2c54d0f84e60b62686c559074d320603a8c810395342e1a78bc08897112c23d4d09805608746364d0780620a0c0d84d058e221c12681c33317fd340605c840a99ff0d445e04cfd89c2115c67dc4d90a09104621e837e8817102c26b841099f316c42e74beb84961d6e2b08c328c8b10cc2ef811a8b07175c32285fe844b08942c1875a8ed713ec369872c8ec309ec649475b812208422afc55f184d1d6627084568eab04a408d474d8bae337a3a5c30905bd1d2601e873f8a760e4239ec353031d1cee04980be8e73155c66546f184f2046a1cec6f107391cde22b84dd08111cce26d8504832313c40c8473188a61cda394c05f07491c9e02f862c81370fb404d425986aa0962392c09307fa316a391c6ab038d1c8629f83908e3f0d5c319c4f103290ea62b383a88c5b15641d445d997ce17620d6c62d0c6506660cc81ac835706640d541b1833206c21bdc36706f50e061b38380838f066c0e3439d86d20e720e5c19b039507260cd81c88dcb0d645f5408d8dca0232350c6e50d411a5e37286968dab1ccc36a46d98e661cc2345c7330d1509c636c82708cd31b6433446bd8e521af2333c7290ccd1be63a586f88deb1d2c37a46838e961a0a01ac75500691b163aa86c48da71d84369466d8ec219b237bc7610ded1c0e3b587028d8f1dac36346b18e921ac2332c7490cc908163a682048d7f1d6c35f465d8eb21972284c73f0a111c2e39e85088e131cec28447078e721422268c72709a11c1639184d08e071c7c26846d58e4a1342369c72109a1109e38584268da31c1421346bf8e06109a35ec709084d1ac63838426860f1b54183467f8da60c1a336c6d1060d09c635f82708ccb1af413842058d620812046c67f011900d6336803480071994001465d8cba000a333c667000519a6334800299ef12fc54a41cd80ae0732168c3b705a10e9e1b883a683bb068c0ee4caf834232ba0d7c531035d2aae0178aaa98b70dcc62d466386de198a67ac351180531161b78c4498a70dbc6294211834a08421f7c37307dd07060d081c0871f0dbc1c7439586de0e521d4c371075109fe0d3827e886b) (ReplayFast.packedGroup 6 0x3b6441f8843066606cc72585f7045e0c441058ad91cc6075c6fb4a6b99423c0417b8e8505c217dc2fd831d14d62fc65f8835c9e0317dc0798f00994317dc2fd80f31db206cc1998a531dfa293425a86210d221a247678f01045e326417082f7062200140b98a21026a04f465089429e0306cc1998ed11d9e0a9c77fc03f193134ae69581769dfb049452945718ae2173a535c31d1df229aa77dc31d1df304940be4ef780b201741274ef583ea07cc2ba80849de704945f14ed98caa17da73cc34d04e60b5c7758cb78c0e04d465b4621814a05ea2fbc5f71cf218841a8835912860d5476c8a209de30cac1fd4eef8b7e2ba2310c65b05f639e41a98311066603cc0d9822f0b9a07ec3108e7b15c5188602c8620968b0d345a28db89ddb183451c4eab869a3aaa75bc32b1d6d3bae13982d49dd30bec32d4e799cf2196a75dc32b1d753af604e8ebc9cf30bec73c4e179c2e08b2773c19300c20652769c75d178a3502650cca1031d3a6e2fe82a89d07183c6b04e7986660d8c32d4ad98366398c1998363139e2b640fd855b1866018c033818f128603345714ad986660d8c51081b31cc6273c41f884301e6017473c89430c42033409e8ad91da6054a73cce83031e328473c8bee9d073a6c0d983331da63b7c2798e8303293a6e0d98333007200dc74d4e83829a323c7414e6386660d8c41f8843036607d47738a2104e60b5c6ba85570bae14e473185269dcf0ccc1b189cf036607d40f980f305d62cd411d823d15c22d2c2e3857b00b23b3c772c0370109369e195817d0d2e369a21ac43509bd3b8e34f87731c7d3b861a58d7e9dbf016c0ac4d5d8656357276ec03704593aae103824f181e03242dc8eab03113b6e1a983629db3183c0678d609d8b0d4c5e0475b80ba1d6a756c11d055d3aae5e38db89b13052c6c44bdd86b22f720dfc5ab037d3a6e5f78313054d38d603984bd02ed389609a82de8bef17dc674827304be0ccc4f481b305ee0c7c15482a70bca047474d45f786663aac1038e2510fa21fc51e8ec5063a0cec0d983fb045e1a342d585a3179638d41ac85f69c4b3aac10383331c4a0c7c2c685b10c7e1d943b386730cea3ab476bc33b05ce0d72755c25f1d0a27a44e182e7063e06cc199835d0dba1a3c5e98eab1dae16c471345f78bee257276bc17d19e63a3608e8e8c9dab050c30a82c09da709d408982a68b3f0c7c31e459d921639f44b445078b3e141c2ce4ed18b5e389a120c2410c953b3e0d982309d9b06cc765c5b104613b2666783fa9d8f1b6c5e58e6a9d8b0ccc53985b11c493b0e18e83fa9d8334ec4c24d299c7e34a40c34ebf9bb2094410680e89d2f069c74b42b786820ada5eccdb917b2062275ec6731c913aee31f8eb9981a392275bcbd30d1e392431f809d0b1a340a6c7c4d31b1d3ad62d88c949abb2f4c34783331ae2392431f83131ab9398e1058314856f1d743b382b71cc50c166ed896884830c1412082bc9d6709d45ee4eb186563a6e757817c81cb039474d4d338bd612d46994eaf981a33ca756c3fb14653aae1fd89dc9d5306540478e769d4f35c434d4ea58bfa0ab20c2cbcd030939be2738e6e9d470e0c20540a78b2e029a750c03f025d3a7e04e8e489d3b0c4c18682a89d37038c0104e9983262fa40ac47cb947204fc49b427784ee178a370c7c70f96149a345c68b0dc13a5e13a80209d2b0ccc5ee8c0104ee149a749c48707b53a4627383831ca61152747c3291bb6303431f4e8d8bca0aba745c04307c53a2619f833b126d3a1e12f826112d13a1619e8e849b07360c1604c69836607da310cc690c422fba742c33b13853a0e0478bee9d0309dc18a4e7f86de0dc41ed4e7d819a0622535c3fb14d5393e72782ae9ccf0ccc7334e7b81a2033c48c4e79841203aa73bc193032a01840754e7580860e52739c01702b139c62ee852699e30f8c67883da97c32f841164e6f8706101a736c6e30331084604a82109cd7033c0c44e69837a08c2733c22f05270a4c18a40a7814e0fe2732c20b0b15398e33a835c9cc333cc08e85e508b5397e19f81889cbb1a3c1fd4e5b86ae0c5272cc1b31c4e0a9a72bc2f306b9395619981b31aad394e26e84069ca306ec0fd4e4f862608d2726c1a903f506fe19981bf1c97081c1174e218b82170c29342d1876e0b42035c06b1c41373e06f8dce9bd713ac6f54d59864635626bac3331ae9104601884108ed301543b446bd86da1af2368c36d0da11ac61b686b08d7f0db435f442786da109a138c19f04e119960cf8664840b06741024dfd864e37f26a0c3471a813926195817e8397015c0e54ca580b63292114c54104511d261eb8748875301ac1d44caf809232ba723c34d17962f1471f81870c0e04d424c4e4586ba2fc46fe4e43864612ec27d8c191ab139066208cd1045938fe1a6864c9ae30cac3478bd302fa35c46794e3d824a38ee195817c9c73073c6534e37880e102c26e809d08ba04740bc42b797962f140c382b70c9938d6719852704ee2f72719c1d30b86303a718c72b09f538be1888309045d38b609f81869c5713ec62acc550c9934961aa8d249c530f9c2684e2786260c2c712c1b3045d388e18f8d5288d30c4418485b1046510060528a3e87f702940bf430388d21b4a114c04104520702161c3fb0802137a160c2c306060b02710c567184e13cc70fc1dd0325))) (q (ReplayFast.packedGroup 6 0x5c00480be9eaf005c05f4f5597962f145ec4f538b7219227a8c2e305153d3e18c8f389e9b0d3c6d1406f84de01ba7a5cdf114ad3c9e18e8f269e933bfc6ad4f4785da2fc46ac4f45981a3bc27a1c1a1034607d27a0c3e7083511ce09384729e7f06d405d82309e7b00dc05f4c9b8286326a79dc27905b101be307806e9e730d047914f378db62f146bf4f35824605e2799c5e505213cc660881789e5f049c2f7828e851b17941464f2d88461112795c2e913e539ee1ab8e7a8cff1b1433f423786aa073c17c8f2b0d3e1dcc71f8db90c0e16e411b4f2b85f20d347838187019204d4794cd25062638e21e3c3c70d213c9e1a08f25980a1b74791c2ef06b93afe57c8cef807e33ba123c32b1d7d024612380909e431a540bc4bc3839e0d4c5e1417180e605c264dc3470c2a326c6a04307842a0c1a78fc27906293c762dc8c5e9e372f2c5e2830506262f6278cc20718161db434d8bd8851b06a41464f1797ea301c6bf4f058b1a102a77fc6970ece2fd275fc68f17a605f41438cf29ab70c8c093817c8be3049c2f84d298dba333619d835c98170cac3478bd318152f661a68bd8988f09bc3b6876f0d861b2c337828f057e058431b4bc98bda398a3d1c50b0bfd1ce60fe82328c871a3c0be45398d221b1414545078a7217fa239cc11051d063600c800b017d025626d8408806b11cc17b8eff006a11cc1aa8273066a03cc04a81c50b5a17d42fc81cf05ae30040c68df10e721d342e7418d839e0d5413987a31c422f2462340958a0e00d477f84730caa0d541398335012a300466683151c72073c10682d71d7e37c4694814507de063415481b91ab617661798842831b17ec321874d0bb206346ec4ebf85e63c12239cebf1dfa3bfc19a850708e6071478b831d04c226841a08bf107f53c5e4c88a21149a34ec6418dfc88e73afc77e8eff0a0e17942fd84731a953bb63078eec9e2b250c09e8a209e273a245db412982521b6a788c57b03f511ce13089850c1e11cc3a78f0f978a36a2239c9850c1e11ca6a5ca53144212d469d860f1a9539e6002812e8f4739e43d14c9184aa09440318c909e1b006c00680bc9e170d340c34f09866a17ec27486469e0f0d340c44eff9dfe196a207c4e7081e137422e4efd85d63bf275fc2fb1d7d3c1673c89429e0712f425a8a609e0338244a14eff85f63bfa04ac0f30186025455a4eff9d7e196a77ec2f314413bd61ae8ed1979a318275fc0351d0f0cb4645439f873e0f8272dc34106ba2ee469d4bd184a2094c1068bd09bc3050c09e89589b5f16e406482529b1313042148c2b870630aa6adc021041a0c52694c14b1b5d32860d281a304a1311e0e78ebe979307646d7806104a52a9e6dc834d17912a960748de092d3074c12948658c2a19423f2c245194d1f8e21484c109ce0e0c22a47c58296051401042b9868e38fc15c81868e8b139c6234587800a03aa04ac0a3014a2682048c0950b0d00d6283803505f602422fbc4b514e916762eb8b710bf914c6214845d08b2130466845098862137a239c5e50bf618dc25a89a4884b1a741e3c68902e50dee430886500410c161a68bcb178a34a2167c35705ad090636782710a11080e1398e5a81233a1c048405d83ea07ec02e8c32808b0d347354035806a080c2838044838b13ac0e2404584be0112101c0350a0e3b420e2c5ad0c8d04e63b9869f1c5904a65e28e3e806b195401a40cb8af607e201ac0350a0e3a1a01ac507006a02464e7804584ba264201ac0350a0e011412e89aa808b00d412e8035065a1674022827305560cac08e817d0d1a021e5e280718696356a022c507006a0cb42ce898505d60d0c28387c50f920cac307804502fa3bc408e82ab04da01bc3ae8cf30c7e17a42f38d5b0eda1dbc33686cb04060af42cd81c50e8901be1a18bc50d8e09043674045868632843464035865a141c4f48969060a0ca4051868d0d261a4434b8bc50e2a1bd43b3853106a617dc7478d5318ba17a42f3858d0b2234ec4e189e30b3a09cc15581290552011408e81a913ba139c34487e90fca141c0798d8900420fb401a806f195a1032037c0870fce1f8c73d89e5095a183462f85bd0a12024409a817108e601c403784250cd1024613982d91dd60b3c0f18091154a18bc55340358fd21f9401080870d121f9c3f180c901f2032c73d89e5095a317c0bb81710b7a105431781390a121c2c1e386690dda0dec01a4ec189e6065a2cec59d0a0e3b4412e8ec09db7028c76cc2f3176d3b062838ec09da33a1c4e74ec19d0e26425edcbdb19e53abe1a981949d4f139c2034ea1824a369a73dc4f3029e065a5dfc353177d32865e28d5a8b3b19541968edb0b39320e33987728b3b0cb4641834b194209cc12e859c9cc73abc6ed459d8a0e26ac753859c9943320c283834b04ba167434f87731d81320e2f285070bef27a475783048a63141c48c834d12320c143468bcb1cf60622283c5f70b5e03cc28385f717f206cc1998e551dfe3b3a283c5f70b5e0ccc0d98e4b0a0e14c417b8e8505c23b3c04e8bb7863a2b665db835c94d71a3c0bf45318bee0ccc0d98e4b14d603cc2fc85f50bf606cc1998ed11d9e0a9c11780bb1d420694105801f002237dc77a8573190633e2283c3330366392c53583f10bee17ec76c863b04260a0477e8ad905422bfc57a853103321a9c3a3850695b3) (q (ReplayFast.packedGroup 6 0x27c05680890116334c20d46119c76392404e811d1bb6393c3de439b86e20dbc701414186de2d4204fc09f0b22197432f81410736184423a478386820d7221fc68f17a6398471d443d887a21543c18be7109e3a2c21f8fcd8e5a13f25becb7d08a930366068d6c9d171e0c1b78b531d161cb43478bd31bf239246b684e71f993a2e21e84fb10a92f9e21e88550f060dbc5f38b5318de33963478bd31c7611046794be7887a12bc42a443d8f061e7442785eb0f061e74427863b0a22148c1b78cf30eca19cc71d85fd087a2dca3cec36f06ea13843ce8b7d88ae21462f2811d1d611e761b7837520091e0e19584a119ca212c3ce878307f61a3c39684fb10aa1fde281850117cd1e763fb879d109e118431d85190a22148c2fe861b0bd618345be479d90a21fdc2708df90eda04e4770879d1a6e1f7a6fcc36f06ea1a3c5e98e3b19e604742f2845c90a31fdc23084ca8fef1284672884b10a237e442a84fb0e5a1a3c5e98e3b1c9237f46798d6d023a02743dc85e50b1a356472787f69bf312fc750884e99cb0dbc67284e310aa3ffc27d4ce586e60dbc6fc8409172716345b1c09d1d7510fe5e9868f06de33cc71d85e5023a10fc22d884e964b0edc5c9438188820e0258dc0371d150b1e1638ce4805b14bc0164467a0422d92231c4631636119c5b1446388ca118c592443d887e10f45ab50238ac2173a810cb67076a2d6280fc4e10a092fce1958bf31ad940761e58728990312ec2cf437d81f6013c640402d805a0df280dc4231a0a2f8a80cc2290211204e307881286fb0fd41be50178c1a270280ac4851a453866285861a8ed315742e246e38aa61da43718e189c0b38647028262a027087c6364e1f8596387a2aac5550ac207da808c125078e3be22cfc3410b3d403e0678f8ea01b13c41a98192a017015c11e8cbf0d571aac131500980b20212803c76d17a635b2802c4e108a9135e26e84d708a939e60088e78a00712ec27f4345827a0d146ee4bd589c212fc5ea4e4f866606cc727500189ee305c6794fff8e5a1a3c5e98e491ada3c1604e8f04999f38ec66781869ffb09bc64d459f863e13ec715872d0e6a2f4c33a859f0c4e0d727fdc5590745169627f81331e71162e2d2858a9e470c647914ff9894e13ea7fbc60d08e93fd61a58e2a97870be45e14fcf863a3f3a219c27d0865009e0138b2c8daf0d1c36b4387870e09d40104ff3868e26ea62bcc5709f53fc60628fef802e04ba7f6c32702fd3fae19c83149fd31a3c7de4c8399062ed216cc30905b13f3e1938fce9fcf003c00280c49fcb37f44be4ad9863a0d0456c4fc38a763f0a7f1c54307293f866068c5c9fbf0cfc7164fdd91be235c62e889a9fb7003c00280bc9fb3010c1c84e75880a39d207cc0f915c50126024838e9faf137426b845898ab315427e4fd5861e0c241544fd387ea2aea7ddc1a11f753f461a08c589f9f0cac4c94fcd87ea212a7e5cdf5110d09d621682749f930efc5ca4e45864e39127e3c5af1e113f166b8872c84d308f41344fc380860e4a7e0c61d093d3efe04e8fbd863a05fa7ddc1a5045d3ee62a3840a9f6f12c446c4fb59bea232a24ec53d093a16da134c54f04d13ece29d83929f6312c42548a509f5f305c31e4f95869e0d44611404980923e527d6c3351bee191a7d2c1a11f491dee7d5877b04b61de27d5c26104be1ea27d4cdfd12011d5605b802084eb09d43aa4e078a16381a07cc0f9151d3e9e04181069f4b068c0f94fa38d1e37f25d0cba117520ee454e4d578666355a7d0c53f071939d629f8e749f3f00e415740f595c62aec07a8a8e9bbb37740c34297867e2f3a149c29705253e561998043008e393a440c8811f293e7655d80fb151d3e6e189830d055d3e6612e89cc9f2f017c0834b3d847e08ec59e4f959202244c12e88889f27145c28585fc9d3706840d385250a263a6a711ce23063e2fca7c8cbd318b922067c888fb04be22027c8c25b04c2220a7c7c33f1f1b13f434c8188878712e403983c29f170bac4634e73801e39ca5eccbc51796081c1aa8bd89f13108424f4f8782e61a1434386c70d1e0afc1808ef88cff0cac3478bd31c9218fc04e867e88e717bc2394f798852391a7bbc5e51eed37861378f788f9737843e54f7d8a8a17fa7b2cf7d1eca285a7bec5ed1ef909fe17c82fb04fd3e1603081549f070bc417989fe8b0f001c2c34f81800e00140744e7197ce39c426f4f7f8bbe09fa69cc3231a710c961928d7c9a93352431c4f19865e0d4478c4865868e219273ec34b1cf93c6e1aa8f1a9efb17ac5074f7b86320c6c4bc4325864a01ba7bcc1ff064219b2240c51709013dde08e828e82730d3409c8d7e996f0d540e7834d1c7232dc16b4f75867e382c7354f7389d2294a7b8c12305da2be2764cec91cd52a9600c801315493dbe19b83149e4b0c8c7924f6d836e08c239cc09d0e7111ce19184731ab5039e00c801301cd3dae00b801101d53da617182be9ecf139c26f83fd08b93d962f78a788cff1634118428b82460c8c33f828a982330446ac46959ab20d0c13786948a730c8c09185391ab13d8e01f812c8bc31784218827e9e2b3c540918b191ec62be2795cf651e5627fa7b2c2ef05ca28827b1ccbb19653bd61a68ef49ec309ec16b4f5f839e0d547554f5d839e0d546074bfd86822ff2219c4330bc53d6e13e83149eb3) (ReplayFast.packedGroup 6 0x154e58c8a8902ba2be2236cfb108d9150600685410afd148e0048cb88a3f2934505880b14dd12be2eb8f6087eb2eac56983f5172911b652984a514ad0dce0388bc706910dbe18c85a4828311b45ad40c1863a3b5a00fc2730609006e2f58d9e801b00343bb401596d603045ac400d803e003425d84fb0e5a1a3c6ed80150036356425787b51f8e1fca00ac01b097600542578848803f006c0a085110f0100360a084bb001a0c7427d872d0d1e365c00f8ef90f09007e18e817f013a05f41b9836f07f637ac427400d897613d400f800d025e006c0a088350f02049457e84c7003637d427d8e431bd2204439587f30f6a37c46748bcb0f3239f43ee4519869616fc62b443d86b234d21cdc4f30a5d0dd660c8ef882830e6c00d843d06ea05044158511897612be179843f89f61cd433a84408283050421f4441863a1e0a21ec39b088105a65a1816915f510560b18b4286070d3c181437186a2303a00dc371003610261978f4c86e3195432c8375097637d400a882686070bd46874033869a38b200dc033003619641ba837306de0c0c204840b18c613ac2c687e9095e13ec396868f17a635b42a943039e1a0e6c01940c1882a2b8a019c033087a196400d837306de030475384cc81831634019843d094219641ba865501820274181866b1ad90c0e25087cf064e29ac27b40c1806610f4250865906ea006c32a837306de102427384f70e5a1a3c5e98d6d0f9e21cc02bc3271df100ce32a86ee80370dbc3d687b117320dc45d2851f10961464291801b03e20be4550861d0766204c5bc401b86de1eb43d88b990a222cb4019853706e22e9428f800d0036015c0f48aa10766014463d80c515a9015e3d687b106de2e642888b2d0a6e0c0c5d88371174a2e1c02b87b9197e1ab461f8d0915aa030420a8af08f7307cc288c3030f5a1ec45d88371174a0dbc5cc851f1096144400681c103da078c0f7832d170e2a8411e83b319161f7a3d8c5cd0a3d1eb6425865906ea19543dc843d09421fec3e784f70e561cb45e28bd31a762fd43d88d0b0f591fee32c83750caa212c3dc843d0942216443484f70e561cb45e28bd31a762fd440b8d0b0ff52166288884b0b2e195432c83750f7210f425084f70e562f1469d8827001a342c0e0821f1659212e2bd851f8606147c28885cf0caa16da41ec34b0b7e03442c447b990961ee42cb8858905f19ac31f47f7980e3172220c65308821bba3d3c0a50f3b0d0476c430386061dde1ba87f70eed0c0e2dc8fd10b721e7418187a7107a20bc62c84fd05fe369a41ecfd10f011e9e181879d0caa172400d800d017e005472e43038b721e7441e8fd10606147c28c800d003631641a687a70b8a038408281071c06031241ec5b90caa3f44181c79d0b72316427e834d069620f418187990fba038473d483d86820d1c40843038b721cac3968bc50df6193c3248341105e20f41f38303082d20861a38c588f3b1e742dc837306de316427e82ff0e5a1a3c0bf817d013a102427388208a5f03842974e5d86de389c434427f84fe0c52713cb511fa62da2535ca6b0e59380e34081e519e937e609286209b970c9c110817e9b4f39743964d9790422ed25e6cfdf179a380221fc37106de2d4421f8b589a573be40928d2a826704cc1ae4d1b89f230646ac4ce597ea12ec3354c7789ce11723d3c0150f4d210e13785388cbb17bc5f145d9825a11721bac3750cba17621bac3750cba210c610c31d181b05f43478be78dba1e0a3cec4eb0f392df66ad8d81088d2a4e5fa8877810e1d7242ac5af1c95197632a865c90170d0443b437586ea048c4054375823a21541ba865c85570cb4155437586de0dd42fd84e908b921fe1d98a9290ef0c6479b8f3890db389c6ba42ab84e60bd4155485f863e3b5a42ecde71bf92156092886c909f049442e4821802a049443947e9802a21ca3decf410df61a323cec37306de372a3bbc79d0af61dda3cec43d0ca61bba3bbc6531cfe10f4377c01510b11bae2318b1e8dc30d4c68d468186a231da32ec01510fd18465a98b5b07662a422a9c12506e60dbc77c817b064e027461087ce8a5f0d640ca444186e60dd421e85010a06137a21ec3710282119a00ac36f16a200540a0843d087f0ec45b3443d86e22d620a0c37116b205041d985cb0b9a2dac5478b6903de07a42978b2d166e00cc02b86ef2025104654c83af15350e766068e3a86f709cc1998d96813f3f846fe402d833a067c3364015802a00b404f886d028218ec6d3886d0a22148c22085fd16d902b621d8702813f1fdc00a801f001a10f41b8836f025e0f6c0a08b6506e22bec5ac816d168617340f38b69166e14bc02b8553095a0e742084015887a0054262879c81170d640c94015805a007c00a800d0036027c273837b0282022c3b6802d1a76208403880ad0fd1027e016843d1bf2027c3b684c11a7621dc4108d2f0c1a202c6d48d0b10850d96196827305ea35c2056c51f0a32144429183650eca19cc6fe8d5901590d9628f85190a22148c62e8bf5015b1b84674880a813f0dbc1ba8b7c805b400c04f802d06de3ffa04fc14120061cb4045c68f17a639241fa8d6c805b400c3bb8141087a0d941b7872b0e5a1bec38a868f17a6339471d8e4919e635b442e8031005a1794299858d087e1b9c37584a109821d1c3408bf50bce217c3fd811f0c22)))) (q (q (ReplayFast.packedGroup 6 0x138c64b481789c212fc64b42a3801600741c18c2b09ae0a8c09647ff8db62f2c5e2877a8ff3305c7fc47ed8d1e35623ebcbd71582088410f8ab08be309bc2f847d39ef21b6a3dbcbdb06b91e4e25d8df48f1f12ec21f478d863a205a3bdcf071b5e36e23abc7af1c121e2a36bc11d17a91ab670086db0dba2f2c3478efb18c2206231cc4b52021141e0d181a506b2141a31ac31906361eaa2ecc4b109f5165e09e81731a7a1a12183c673060d0a3e09281230ffd06be7a1857b0f6d06ae1ae87570c71013e0d582fb0342013c18481ab034e0aa42f281af06721dec2b5860f0c9a1dbc33782eb0c6906be0d5804f069e0c240d381a105f60aa41538655023a17947588824835706ac0278351069e0d4c19c828f0f161e3c3c9878d03fe09bc19082e30d9e1b040d7428f8356013c1a883730f520d3c1a887d70fa609bc19c813d05c60a3c3648d64851f0d3c1a887d705c609bc19086c3035f048c14741ab8caa013c1a8834f03561b5c0d7858d069e1fb48038d3a835f0d3c1a88597035e1b5c32c86ad0bb21fb62f687ec8feb112466145d9896e37d22cbc7410bca1764292851b0c3a1b5c3fa859716f217b430787ec8feb17b43fc46d7901a20943f5832103fe1b5a3bdc2fb1e85013e0d281a7009e0cc418a404f809e0d84600404f86c6013c19687ab0f9a3d0c0d181a5034e172c5fa82510eba1ea45e2834b1a7619346e387ae809f0d8c027832d10fa3d0c2bd86590ef6201c3fa84b7044213ec60c8e488ef7002c00e812d0ef52a960918b0c8ef706843bd487d901a1964721887c8efb088410f8ac88ef7048c10f8af48e831d045e645d9801600742738383080e13742ec47418bda2f1a283c0e1049d013e600877b009d09a65bf821d1599013e134804e85132c2c58a8285160909a619683610346002c0d28525034200647a187410a0e173405e80ff16922cbc59d8b77049e2b9c142823b0fa5013e196835b0a26068c005801d0a4a06840fb8c8d0bfe09a4552804f0ef909a61ad8ebb101a013e0d181a10512048c57b8aff009e171c1348b00954b0274084477b98021dec005801901e602f47ce477b8ef60d847a1477b8016006407980bd065a07c43a0c5cd0a4a06845608b49165e2f5c28387ab050a2dda399c1a5034e1bb619783148d5b201c2f6887c8d5316d419b8fba8d470cbc00581a503420064308ce171f750b3e0d18013003a069c0aa82cf02b1104620886108b07138c39944518cfe34a21e8c6151765039e6d4867f0ed903361918f46805703cc0058013003200ac06680e707a202f455a80850af618bc55f43d1819a3e920d7c7f50bda215a073c02b07a20d3c1ab835501e6039c0d1800b003202f455981af15450f461e880cd005603cc28981a30016069429281a70342006415982d705aa02f45588ab3156a332421b858308a211345548ab7155614dc68386a30d5203bc37681cd06fe2ae41d68cda8b0700ac079800b00320f4405e81a5019a069c0d182d5062a2ad455e858302da2aa22c1c2a319650f4601580f30016006405e8ac2835f1dec11d87da819b03cc005801900560bdc17c80bd019906ae3d585ed0f990336005801d025a2aa4066812304c21fc2066c1230f5500ae05180f300560bdc17c87ab0f6603340d781ab154906be01582f91f561eca0d5cdf110161f0a066c0f306aa1dea015cad701e60f443d4802b06ae1e2c07380cd15c100ae0d18ad7166a06845958513034e0acc16b82d5180200ac3518c3f01de1d040e68b4119b60eb42bd8d1d168d00ae01581af035631b45a482810a6a160c5a643d183422b5c59581a3166a069c159823906aa38e416b83d10d5a30fc0d78c0716910f460e681c91682152c07d8cdb168e0f445444ad785c230bc56b8355180f068c0d28f430b8e094256bc0a305c2068c0d38ad70f1637c41ab8ce305ad2b5e05187a901e6060c06680e7180e002c00e834f18020cb409687ab02462b5a617c0a305c2002c00e81a70342301c17887ab065a0a9c154811d0bca04bc7588f090f99301e17987b297af088410e8b2e979b20342f7886e978f17ac3ff4bb384de3da25d8c5590a912eae0e78c4c974b183c4684b99806a23925cac255194203925c3c00f000a02fa5bec3c71c752c96705818695e302945db4ad586b218ca3dec7bd07f510761cc841c954320ac346458b863a1db43b9868f0d3e05fc07b8f06841f083c2c54a6b827e12a46ee487386b203840c74869810a2a2242cc0450d331a6427e484f8862051c24c484b86820bcc424cd7f177211022a0c207185a093c5ff854104591a2e0bb868b06b910962128186906b0bcc18f8bcc90572f2c1a44827863a0bcc40bcbf11df1204e1a08e2a9023049c5be47fb811e00fc00645318bf614c4784404d809a38523f9c06507491fa62c0809307dd00360068bd6870f00341c347df801a3eb23eec00d1d2d1f1600687c481cb003407247cf801a3a523dcc00d1b591ed60068e20829b00340a645a9801a16a23d8c00d17651eb60068df68f3300346ca4785801a323a2f9c00d0be5149e006852680430034010441188220ef459247839c5613ec17f8fae8f0300f41c7477785ce3bd23aacf910db90df644a80cf11f5008e11e802306f9155e2ab861a8ddf04940bd466b801a08cc117808f185d1696189830d054d15fe00680b10ea9) (q (ReplayFast.packedGroup 6 0x1eac3ca40e781ce194c422851b0a4a3a844188cf70a2620e2073c65301cd00ae3098b6e8017002c0158341009e1eea015c04f00560d043bf834d06961e5428387da801703ac1a0829b108a0d1c407834b0fb633a40d585ed00150a6e19c829a8f770d1c40747b3810e1b6a111c22316591eae5e28bcb0f56061a3d7c60f16dd144e30d801d8c1a2dba005c5130016007429285ff0fe204b40918b028f57362c71f4499885212fc24c41b7836e392a3d4c4eb0c8d1e962618a868f3f18346bf84ad1a9106f60de87dc8f1707e401d81f48ef3010464a47578082384a3a0c2791b751976004800502b115066ac8c191ff114c61aa8207049e076419b85311e3e1e62298c33706aa081c628854082670cfc25d84fb1bba1cb43478531063a04ca298c15f17690e062748530824f049c32e403180620e02356c2e31ff91aa6279884e87ff0ffc3f445a78b4e3992351c2e5188d18d67738e988533139c71b40499f420122147c2eb1a7d069e25b836e826704cc27d41a5866e16d46b340eb866e0a6200cc0b91d95004e0098019065e3eec2d780eb065e3eec2c681a5034208b404e8ebb034a0684197822d013a1a8c0d3817b023a0bec14740eb81d61a8c4068323034a0684197822d013a05fc0d3c6930df206940d0832f045a02e4433809d1f7616341fc40eb834a0684197822d013a3eec2c68eba8033006400981a5034203ac7dd8231177a0cdc04e81ab034e1aa442241a7835602740d3833d0c230bbc5db41a78d521faa075c019002603ac0d38309067206940d0822d013a3b620d3c58d034a069c0d08f6f0c221fac75d8d6d013a1d941168673066635640d54611834e06947b7831d067a30041998f47035506360528eba81d7163400980eb013a16bc75d884481d7004c0d281a1045a004c2c68337108a0ccc3f88d6d0eca19cc6ac40198026006431a8611034a06843bf80eb108a06341188bbd013a1fc4354ceff1c9106363bf81a5034216342d8882d0d52063411646a981d6211418b8f450c7d18d635480128c23141c3ca8611108a068c0d0867f0eda1a6c3bd401980260bcc00c4611834208d200cc635001606940d080190d5a0c2430846ad8c6a068c0d282510d5a06842d882310e67027456c46ad834206342e482308c6b068c18e82f3035e06940d381a10c6a0cdc116809d1fd62eda31ac31d0342141c3d2867f17cd17f633f8d128a430d045f941af8ffe3802009c5fd0346002c0d280130a423d0c7d28b35035e0eb404285cb169608f43d4850704a20d543ab45218bfa013c3d981a50a421ebc17b802b0c6a1de43568d250a0e03243c5833f179e3802356c5210f5e0bdc3d5804f0f6618d42fe87a9067a0d7436d8bcb178a202c3e18df10f163c1c11f8db88a43013c15982fd0d5a1ea415985210a36068c292861d0c1e2cfc11e85c516f51ab6159804f0f6606940d3875706b20c5419a80e70cb517f6179804f0f650cc659e85fc85371ccc02742998b5e3eea075c653053603ac0d08235053203cc0058019017a2aec015879306610a6641f82610f8d08d619b885481d703cc005801905320a6c11a80eb01a23eac3ed40eb846a03cc00980190d5a1eec0758aa28d5b08d407985210a36004c0d080190b5a03ac5738add1546088c2e28eef0f5108d60d281a1066e16bc11a46a986a21cca2fecadf047a2ba2198c0a30f5d0b3e19183fa854f0a8417e42a386aa0b7a14dc29b034a0684198822d009d0a6e079800b00320a6605e86a9017d06ae0d587f0851f069c0d08333054d06ae073880719022032073c00b003a039c0d584bf025e0a6414784bf0e82144c29285fd16050a6614c80e7035612fc15182e10a2614942fe801d001604bc40d84c307260a6c1a08e2285371efc14d8bf31e0a2eda14dc33f067621246f888188533039c0d584bf05460b841a0829a8357039c14c81ab19ee0a8e289800b003a14940d0812f1d4906ae0d580e70a26002c00e85250bfe04b45ea874110f106ae14c80e705e60a8c0d58e9b09c210a41a084ef063a0d7455886da8357039c14c82f305460d0418e81a3034e0c2419987cd03560d7441286db1dd60b5c5e2814f0c0e38fc3d242a38a26002c00e85250bfe04b44068bd502461d0458641ab85e6039c1a0829909de0c7428d8013199a39143c686df10ce21bc34484e30852137c1518c3910ae35cc24a84bd026a181c0d5817507722e3214cc2e101ce144c005801d0a4a0a64559429b8f1a21ba14cc34101ce2b0418e82e106ba1b6c40b860709de1ab42148e470f4a0b3c14c829b17a91ab618e835d0db62f2c3c685130346002c00e8525034e068409785fd0f3e0abc78583091c4a1ab240bc0e715820b846f8881706821e34307881895830d04170831d156f0d7442dcf0f0db51b5e2f286d68f7f216c04f87be956717fc0968bd5051e3082558cc971c8e1e923ddc0a3014a1eea43cc28f1d612126750879e9037069c0d08cc490070bdc5d542a98552214415342cf86820c740d381a10f6e3a3461040e781ce149428d861b0346200c17082cf05b5200e1a08803109221e2401c341063a068440d87b7184217942f6811d10062aae17b82ac90370d0442440e78a4a146c30d834101ce110436d8bc51555039e1a081a105d2209440d860d1afe039c3b687af0d1e2ccc10e8e48955735fc69d881a90fb) (ReplayFast.packedGroup 6 0x3c8a40fceb713f91a6619d893488a309043c38699103e21642284833840e20c65e58f5518c20d5450f482d97960112228c941105a0d0418f80cd124e33a40d9893505ce1142416c2611211207e4ad878704821a6452c881f13520c743bbc7771ebe28ea40fc26114b11a6640f8241201e273434c8e7c903f09044a0825f122d20761308f988f0f09043c3881d14f6256478c8a7b134e00d45e48a12903b207c4f24819981631ba3c3c241103a1e1c1a888191037081c7aa88249033379440c881a9053302c7e6481d84821e1c40e878706e6279a3c3c7870976342c6fa8934903f0dcc4ac481d903a1a6440f48258e56400a40fce7d18c2270240ed0030e561cb45e58bc517a639f47858e3f17ea04d430383031369206640c900305ea3c6c395481b9c12260a40cc9a919ca25da3dccbf513691e5e30789348f0f256c67289268db30d5c3d5808f0c650aa628987b8850f0ccc0d982730551090612082870ca623d2120c8f70db2236c12088a1050e23d479387870e0a230445886dd06661e5a3c3c24111423c9c4608333065601c42df876d17fa0b841738d7104e6233a120c36706820cac3c38f270f621c1417986db0f6e2fcc6108bfd0bd2179c2c88219023e16f412046d9850e196447a436d8b7e2ff21b5c6d91aa50a1e14386550a22236a143c36b114223dc27e872b0e5a2f143478bd300e239246b688b1013a163460988db0e5a0a1c39a436b91ee027c47584f50cb60db4395872d178a1a3c5e98d3b1c7633cc5fa88cf023a17941b54817813a3b3a143c68f17a619d46058e3b19e6110419982871181204636e859e901313f439a86751e9d1f9e19687c984e60bd47e242b9869a2f2c5e282b90d9d1f1e13982f7196d1ed62838c908f630c7c69d8bb91dad1ebe346875d1b9635b23d0c61f0f5d1e5e3298c0b11ed1bf618883048d43181c09a830286db176427d88f1094212dc26b88e2803f0d3c17a801e86d70aac460436786ce0db41b584bb0ed51116106851a86d316b4784436786da0dac3cb836706d21c144204369888a0d9c1b6836b0f8e134434686a10dfa21d41b487a118c235643da478985ea3a1a37ec4ad0f6111161b3878906ce0dac1b687030d1a00d46ed88090f920c8c167817f10c602743bf84450fcd0da61b3836906d61b841cd80c90fce16fc37e480f8daa065220fc0c9083d201609182f117c91c661a984f30e321b823fcc4f3029a065a3efc5070b9d1ed640f8d0b10111c662d481928dfb1ed437e841e8dab037406c80208caf03746f644778ff22fd2229c5b517f2114c68044438c1a0bc431b43678e320d9c23b84430fbe20ec32b887b1a5e20141b6836b0da61b54268876d0eca1a5c69d8cf31c7620742f2879b823a0aaa23bc36d06d61ec423b86d3095604d43b6900d1b3a1e6a38cc4430fbe0d9c414883b09561ec223bc36d06d61c6423b47b186da0da41b587b08f8f0db41b58702888719643ef8443097e20cc32987c7108d110e32c87df09de194c42385050fbe0d9c41484e1088620ca406c3eb009d110e25984428daf2f4c3478e3b0dae33ca38dc71b083d12662778498900f17ec5fc47ff87460e942858005072111161b6836b088900ae159802a8ff7187c5b747f18db63d3a3f5c5ef102100ae30f802a8e6f1a3c74f44d787061cdc2f28e9109ae16345b18c628fb71b4c3ed47e986820c7c1798f3706b90d9e1b387df86da0dac38287978e061b6a238c2f306820c7c61086d70f6d11166a2807086cf19641b38653108d0d9e238879709e21814419812506ce0db425a8d5118ea11123e9c68f1de11f1e250844288ef0db41b4860d08ed1c16179844088e3194c3e3870508e221ea382c7c70e0a196442347058f8e13bc38282f3069a1e3422087d310e11f6e3b68d7e8f9b0c7c70047c78e0a0db41b587030da61a3434d8e3b1e160d9c1b4816102ba2d4c5ad83cb152111c61b6836b095a1b4c38b84708f8b0bcc71147b18da61ec2382c4c3098a1f143878705094211c460a876f1b391c16382886a8f8b1314261871709420db41b5847110d63414382c4a106ce0db4092844488870d9c1b6836b0bd6110c382447186da0da409f84708f631c5c3d847c389e635ca3dfc0e5032d1eee01a88f88f73081c1858279045e2ffc02080208f6b0dac1b686d28f63183423747ad97e205e239bc4e71d6233cc08e87651d7a1cda36cc7650db21762316c0650c5904be01f8f57025d1eae27887998a36064a37fc6ff1a7518c61aa82f91b8518ae1a78e391b92073c18986071ea609422cfc341063e167c1ae862b0c6235346d44795869616fc62c478f9c7a12c62588de68eff16c4609466b9ba63c1a2f9cb99140914c60708252838f048c0928a0280ab08ec02a81c68017002c29845a980161fea2bfc00b0cd5153e005857e801b002c006438780160e1a293c00b0fbd14960058e708a37002c3e240e580160392289c00b0f71141e00587b4829b002c0a6429b801616a20d1c00b0f61068600587ac81d7002c3cc40e7801617ca027c00b0a4d008600580208047153c01140138af637fa005c00b009e084c009400b81d6002c07381a30342004c1798e45053616b45eb8bb685371e3c43041ab863a0d7436e868f1e69068e073865a81d7002c073883f034612ec7158df51c8613ec306880f0fe21cac41c82f71be2))) (q (ReplayFast.packedGroup 6 0x21266f88828908f00f43904845908a211c1d8887e908f2d741df8a8c908b2d3c5aa83b915151dde3bb80b3004120f60928123117d20ee1a488aa90670f841ee853b072920c646388b7110e0cfc791482d85e63e2a414c81305fa2d0a2c2c585103f025c1f7481385e60bac409481d82a20524010481385e227aa408ccb1140217ac4fd47d397ea22123e0c8131fea22aa3bbc7770041186630c86171911111e2f584468f7f193c2df87b99a7626ea3d0c3410f370d2c7f9479786b21efa3bbc7850135178e13c82d4885f10bc2f146ff802e10c469646e78b5e2ffa2fec2791edd17de0d982348be313cc1ac81950326051c07245db910a1bfc44345d199ca224a2d3c2e30be11516053865501f910ee2d28d7705590b1e1638c510a0e09421bfc4bb0bed0b3e25d8b6481fb03f432980a6854709cc0ed82a281fb03f452b80a7048200d450982cf06fe20ec4ac437f806a284c12f89e507f2269c1a080a30c210b3e07e8a57048229bc761868f0dba00d47a78a1281fb03f4167824106821744130831d20063f4439587350b722f1433a8da906ba181c1708dc506cd03f605380fd059e09041bf83f908750dfe2d6825f09fa1cb439a868f0cea3ef47a7809d06fd0fe65fc82350a8a081c1ac8f6f1c66176c28385a7009d03f6167824107f203f427e8fe90e590fe616780a704820cdc2d790030e5a1a3c1fc825f1d86276a21dc24120063f4439585b917962f146d480451eba1e5a1fccfbf17fd0dfe3738230859f029c12082cf149617f42d683370f2a13f44e6872b0e5a2ffc5e5868f013a01140bf894106460dfc4fe42cf8482029c27e872b0e5a1a3c37b80a5059e18841fc80c707ce27f42c687031e1210ec528470b82520302384c60f143d1c1e1aa8db28ba320742e8447384de0b9423946e7836626d234cc31f048e38022fecde5131d17464b3825f131d166e103859b143d162e1c2840a88a3197c33343f189fa305c62e43678c1e260a0f1c60f202d06ae27e87d30e5903f605280a3133d029e1208451014e03f41b389e70cb2296413089a9063a06ac3bb895a83570c742d8834106b20dfc50a82ed03562ff404e85b9046233e40f18c0e86cf097c32c8a58825713c430240fd814e090407e8a590f4e29c2053c12b014e0004120826107e21f041a087050db61b745e28bd31ada33cc296864f1b5216ec2de8cd30ba20d9a095c0a7000209041a08edb0f4e267a053c001014e0c7c0958f5d0b720bcc5fe412b8482000405385fd0b7204ac34c885f126a162c6dc412b8bfa16e400080a702560d0418f837f019a27c41738bfc8bfb0004053834104820c7c2fe8e570d330d0406686db0dba2f2c0228eb7124d17f600080a702560d0418f8359181e33e417981e30bf91a0e0d98bbc8b370d547aa4445867e1a62095c0a7000209041a080cd0f4e28246748444814f000412080a7025609844b340a7814e000410983f1063e04ac3f0834105e62ff43db8bf309af16ec2de85e90bce166c1b3c7470d0504ae12f8240814f0004120812b10521a4c37c84d704be029c4b3400386ce000a334c3670cd11a0e1b387068ccf0d9c385466186ce1c2232fc3670ccd15461b386608257090409584d784be276a095c241063e3b0c05286930d2e1be43b3825f07f2354c2c68cf30f7227842f2812a888b1ec4518400181fa00021fbcced02a905c6038896681fb1964228400188a20904000894101fa292c1b989cd02e2263c6ed882d0d1905c62d8820710621a346ac8e4913fa027468140fd92823bc404f868d131e2f2c07e8833139903f61a4894080030904278800109c6207c7508a5102e227341bf898f1bb6028c747868d0d262f143418d3b143e03f426b8a4281fb0d6403980fd043e032459681971a4a06e4222437f86b216c41998207037e340c74080bb0a0e3acc5ca417180e209743b6898f0d1e16c4724809d081a04461f2883c8003090452583671de21a5c3b38cf30bca029475d858f0b261a4434486930df21a3437d8bc5106e0f9c714841707ee10842e987090cbe0ddc21c86e714a21ac427084550002047c08884a102e20dfa095c3331caa06cc0958c9889af131426b445188a21e8220bc5bd0c92154420b45138b722ff2228c5130f36090422888111089207e69789fc902320441ac881f1e4e13f47e8872b0e5a1cd42dc8bc5181619d46d483330882217c30382e11b8627c20e9c33303a5207e6f184fd1ab2207c3964811908e097c79389b5036619fc40848478f2a2732422c84506b237944c78f2709fa25dc3958735178a19d46d4885f0c0e200c4c148459bca1e544b345138f36114452c824106823b6c06689a9142a0ccc12f89e706b2074e10381bf1d02141c60781d30366144c725479b8f361e863d08a7a907f18045b947a1848200d46978a128f3720fc3d084510f360902414cddb1de2267a3cdc3530f35206619788188f371e6c422832f105121166f28d2f12ed1e6e196879b040e3a1c149822f172608b23cdcde509fa12ec3968df520021a3c4c185e50f3638ea420c38309963f5a41fc7a109fa1cb4347883f1ab21e544da483f89fa1cb45e9868f0f2a38ec67984bb1bea04742f282ab13811e863d0883f1c86285241fc4bb1bea1e2451d47a18f2a279a3c3c7a114751146120878708a2295c4ac8035142620ee19f88399d8e) (q (ReplayFast.packedGroup 6 0x1bbc06980a90cbd176e104820b07dd17460d9867e8b67356448f45a3912a0fc4457457f8156226a2b7c4ff0e561cb45e2868f0a5237d450d45299a763f92135c51104d513e635e866689db1ac420b8660898337c44dd426b897613e43958bc51be209aa1b8c12513f50aa60a6819284d71e6c3df40fb81f62a220e8cfcf02fd021607c8ee518cd01760fa81f900ab00ec042404b840e0742011c0ad00460b14056802319fe02b4025802304d6015419782070b6208bc3bf80bb0caa0d441548371192201741258eab0bb50dc621484f301ca0c5413e81151efa3d9a154c4bb107a37d463e8eb111a50156197877f01760d4464e80550d0109ae05686550046012c1358df10f1208dc2e8888484d702b40118cff015a008c67a80ad0096008c13586550192130407187790b460fbc2e4837109e60cbc10383510bc20d6c27a85f103be00241548c42898301742ed834d1f1909ae32a832f193a16e427e88210e5a302c4694023815a012c13580231a1612ec2bf83731f9509ae05686550096008c25d84fb0e5a2f4c131837303b722d45fa88a680bb224c70488d2804737c40568353065e0d8c02580ad00ba13cc1358353065e3abc0c981470976315c2dc8ea91cee161c104822d03d6077c0ed83ad09822ce455e80231521076e1ad821303b6218a135c3470b65098e3e9889280bb02b432a832f04c60bec0d98bc11a160c447ea822f1f26173402e4263809602b425d865504c613ec3958bc506b6084c27a86010e3231f45b986ed04d6133430586b9075a15ec276874316ea14a42b78b571a2a2cc238ccc571b720d2c4414263815a195402583531782180413146ed9fea1e0c45a45b3869622a22bfc8831c1222a2276c04b0fc6098e41e813104c509fe30b8f6084c731f458141db865e01941d387850a2e09fa0ecc577009d07460ec81db0629015610385b303a2141c7ad8776809702b402a82c504c602b402a85b1182602ec103832f045e0d4467a85f10526012a131c0ad00aa098c162c2f919e90aee34082c50dd9098e056805506a2081c1978cf509da012c1498e81037e1ed4621404b99ea0d441038239065e0d6c10986e518f20c543b48f7f16de1c640ef83710b9215fc58e8b370096098c15d87228e33081c6218e4b0b923242372c207065e327434085c903be08ba276c055015a0d445e0865509e60d440c981470dc2038c2f886e519ea081c197835b09ea17842bf81b50b92168c621837107de0aa638c804309be0c542768d1908b613041544779840e0cbc3bc46ed86a2081c376476980c2045a154c2070472084c0ef8e4b1c822cb47028b5083b709ec0ed82a88eb7076434046ab8bde255a0b1c16316510d7e2698cc086732bac07b8aca856b143c5b842338466173c10587688477143c2858fc080ab0d7c11d80ad065e0d8c2bd83390426015467c85b918b101561b1835301da03e4633834f10ae015211dc85f015a0d7c197836306a603b4109884f00ab0d3c1ad8b4315c62c7402a8b371f2a1d6c00a405584760ad4355805490bf02b41af832f06c60c44427874118d5213e056835f065e0d8c1a980ed01f11d060da8edc8dc700f401c8456892f246c5fa890e88ff327c24b443b836610ea203c3dd07c2010c2bc8394829305243a0435f815a0b3c37184c106be217c26080f903e2219c26984db08fe2dbc42785b1080e32f46388b6690cf02b463380f9006e1304042801100be31ac0f8842906be0be424f884f19f232346518f6690c72d6459b900b16d521860fb855518651b8e16780ad06be0cbc43084f5099a084c07c81e503d60f3c1ea86e290c3161c0768f6b09e63b9c754878518fe3e72371cae3166e2cb45ac86e316a1215e65d8b8710ad217e2c380ed09e63b9c75480851f391de66098779045d1fe600b80091ed61fe242bcf5702a5018e031805903f1056e0ad8a81151205b4548485583663a745f7484f81f2319c3dccb871dc917862f083148a870f041dd8a98815b150c05684f50bef17dc32d4543815a150c28887b911563edc28c47b98a2212ec27f872b178a1ee40768ae31013033c06889128f87135472946f7997631922a1cfc70a4d0e361998e5880930e342a180488a4f13d432d441989d6149a056c0ad034f144472188b8815b390c40481a709fa1cac3968bcb178a1bec34780ad109e280427486f7098210a427984df07ca34ec4f58e7b029e032420c87c2815b202427e872b179627ec05686f7808a247a056c8090f1e280427e872b0e5a1a3c37b80ad13f21e541fc89ae909f0dbc77889f8815b02941f38621015a031a424cd5910771a3c418c6dd1e9d20260d388491012403c18e84fd0e5a1a3c7618bb5124604746c48ef9124910661cb841886df1f8c4288d88834f0dbc0d388b9064613f4395872d17961a3c5e9817f013a2fd446f833710922224373883a834f0dbc0d3833f09fa1cd433a8f2309fa1cd433a8f8f0192060c06080d71062229c25bc2071a49069e1b784b71092069c44544b786de22ec44284b709fe1cd433a80c11be222da1b7c85906de2124721891e8b3f16fc489436fa01e21242cf8337063a213c27f872d0d1e05fc04e86e706de1e54487484f9012213a2cfc84910aa13fc39687350d1e19d45da81230b3e24aa42ac4fd0e5a2f4c42784b717ea2532427c4b712411ee66f887950f71) (ReplayFast.packedGroup 6 0x2860548053014212ec27d872b0e5a1a3c6ac8dfd0d1e12ec133802b015e24b448f8ce91f51099e4a0898f1bea166a050c0a11ff21cb43478dfd0e562f140578d4104ce23fc2c78273065a0bd46b885d284cf0cbc60582708143014c32a80a082e335646fe84bb12ee37d417a8982814308e40b884bb09f61cb43478dfd121202844d4417186a2081c0b884bb09f637d43958f55126905c6197878920061cac3968bd91816099a057c34d14d502a60548053097613ec395872d178a1a3c6fe8d590caa02bc7708d7f12c626bc17f85af1e123be44e540af8caa01c44e640a980a602a430f84bb1bea13ec3958bc5003a01c44e040a980a602a425d8e4309f61cac3968bc50d1e37f40b88ee112d6257c1b28962815302a427a865b06ae0cbc6d140a980a602a4801872b0e5a2f143478bd31ab20adc7708913123602bc24b42b79282256c057892681530d3453584fd18aa3164395872d0c0e15345e5868f17a63c2c6ac8135026e04ec30480a9060620dc2c98a58815f0bd46ae40a9942a200405440ad8f5e0c7c15b82b9043235b2029c511015a014c01180af11ae37944c547699ab227e2391c98b0b462922368c7931435014e02980af015a1c8c0708e7b20061cd433a84bb1bea1b42391c053015e02b42b790030e561cd45e5867518c20454368c705143515be288893c882f356445e40ad8ade105c01180af015a37c46f28793130115be0578417004602b442c8de5120902b6056834e882f014c1cd80af00a6195423084fd0e561cb45e58bc517a615bc2fb8c611e0e36e451a881508261e3c67984bb0bd2105a2fbc793126115be27e872b17960d442b78d0b0a323d54783820d01921e6a2b7c78917b214667218922815f14442fb856f004602bc32a85188bef15bc05785f68c57356444b45f7804613f4396868f1bfa17dc25d87688bef1e4c44c40af9be202ba2d9c2f90c5515be05784f30a5e014a28cc4bb0add10fe07586b887e7020c08443f18b8625a20afc355190d02be80180af00461cb43478bd307e6057c32a84bb0a32342c6fa83f087e704cc05783f30e562f2c630872d0d1e008c02986d11fc90fce39580af0046030c02983511eaa0c341b18bcb178a1dec1228c610caa008c11b872303ca03d21f8c8ff07e224e2102c0db01be00820afcfa905e610fa057c20502be1edc0af80af040a400c396868f097638247f282f30f69057e02984f5040a17dc10280af02be400c395872d0e6a2f14347867507e63d3c2d9415f80a608143df85270d7202745a190030e561cb45e5868f1e16057c0bd47bf80a602bc10282fd05c213d42fb843f05c212ec3dac34509f61cb439a868f0cea11047f240af80a608143da8527015e1ede21f8de305e63ea221fc4bb09f61cb4347843f1f511ed625d805309f61b463958115978a2f2c0e7877a815f0d5410383370d72002c05a80af01be008408a81488d7f37d449942679c8624aa102c05304ce081413890030e5a1a3c6fe85d38caa24322c7cd591bfa23f2138c351040e400c395872d178a1a3c6ac827107e63a1c2c78d3b1271163e2d78e6687e734ec48e42718caa1e24495420580a6099c1028825179609c463090030e5a1a3c6fe8655130d09c602982051e360bd4801872d0d1e35646fe865512f508161a8881a814334bc750832b013e12ec80183450e561cb43478bd31c9205f46798d6d01420fcc08f85e70b1e1dac3688427040a09c41a686ce84cf12ec029835b01e608e4230809f06563a841f384fd0ed6400439685d30d1e05f408f86bf0d6e099a3d5cf551af91e6e0828107006e0312324cdf30c91109609e82eb08491c661a58de08ddf35644b945a38bb2306402b434f8caa23ba056c4bb1f6a34bc27d87e71179014e02980ad069e1e5432a89de869f014c05687950c7612ec27d8df50e561cb44df8bcb178a2f4c38c8f0b1c7e2fd409a8607060626c2029c6ef00a6008c3ca85a3015a13f4395872d17a637945e28d3b12d625845fa834f12be0bd413983051be223ea2d1c5a311691e1644c8dcd11a51da60d58df5130d1c8e44c809f11a51c665e98df11a16125a28cc4f918ba1da2029c4bb0e3202b437780530a321c8c7628df512211c8e27f872d17a6125c1a984f30dc2064c0a386d509fe1cb43a18723036a19fa3bbc07d0211014e3bb878509fe1cac5e58f0b1e0e014c1a68c571c5615343968bd30d1e0d1409b87d50b251e161a289c48eef13fc415872a8e3312ec27f872d17a602b46f8834f0dde0be438c8d0b09f2317460187699c8623f238cc71901591d0e68d89b88e331c6427f472389fe1cb43478dfd1a36257a38cc2f90e560d3c1b1830b060908f611e8b3689f3346c495441789fe1cac37d8bc5082e0d346dc8e3f1bba1dac2dd85d5026e13e223fc47f09291bbe32a80ac8ddb0c8c40240018c760002373c52b03611aee1ab87aa8057118401543d1868e0f4235cc3370dcd1ac601185448a670d5440140318a6600c2340c31d0f6d197e19f8b2487a3050c1e8426b866e16bc32340ad8a221e5413589c912260d3462c8c5509fa1534395872d17961a3c5e98187027604dc05689d10fb2164e30480a99c9235b405480a10b1e164c22840ad8f2a09ac4e4891309fa1cb4347834d0e562f2c0c3813702763e343ec8dfd1c86258c4d780ad1f8e03cc13389cb0d76))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c1a0835d0db62f14323860f1b5108a612b834104b608a40708e7b06820c6c179835d0db61b745e2868f1afe37f4537428f83d2041a12bc257051e3c04510428f84ae29344a18dfd0d1a0a3c08a89ce851f095c4a18a4d154237f212bc2571dfa3a24323831b06ba382436e8fa312a1095e12d834104520bcc36842298c2a2772094c1290881086641d8d5a835f14242a741738caa06bc0b98991130a0cec066897882e706bc0b989ff13e6085e38282158c1e216a0b9c173024606bc51082150432273c1cd82168433183c1a3812304de0b8c19081ff0e321b3c364868d0d820a3c15f85a50dda295c09a8a4d0bca13cc0c983090389085e510834704de0b8c52b83d1042e1b220b9c215035e0bf410c862905da048c1f880e106b20d04323880b1e9e28e436f81a31d821a245158135097a05ca10cc2ed0246086419d826f042e20c210cc12302620c8451b85ef096a356c6958b090d2201b426686c50af63934148421786421b0c6db866c842b06bc77e82fd1e2a06bc1638efd05fa174431584e90852085410b81a30b5a2d24110821f156a2cac05b8caf0382095c1af845d1b9e143c2858c310c3a0e9c24f42179d120c84323826f0d9e1fc210ac2170432085455a8b4904522caa323ce45146518ae098812315f117460d78efd0c5511b67768b9087e3096c4e142c78f960b1a0d7c6550ba2073c0d7867701c214c41f88d251cf61704186864708d919de2e881af13fe26440918321128604543468dfd02f2293404e85ad081632bc3eb41af863a17440e78f83035e144c29841af8ba2073c18e8f830da219dc2d68341063a06bc48586110dcb02742118bd68da3073c1a0831d035e242c72289508c8f13a407385c90c8d1a867818b648cef06bc49445d19f061742332c54f0c4919861ab8657031e198408245a58b4a06022e8c677139e19946f885d08cef18ac6f8867704b61a82315c341063a18ac4db89191e9e048c36d87ad0cd72f2c335462b84b618aa350c9b71016279233bc9791016269a332c9ff0696295c30685bf0ca21fb43b645d186e6250a236c9ff0ba2295a211ccaf081502a65298a5708da108c0544661828a153a315c37312150c06180867686ff12b41bf462984de0d0418d87050c221b6c10b86ce8c4b102c206838b07da008230ac2f31c89099e361866d03fa099a2fec61f1dda2dba2fbc3130df9174e1918f2e824f34e46c0812684cf0cdc13345d1833e294a2d2c0ab1321067e21184a30fd506760ce819f0d9d0c9617283248b270f9c2df85928b3718346df8db08b2718346a344cf87ce0d3429444478846111a237c7f71afd000e3328002883f0e642df8ff708de04d4267841f032113e66bf870d09f10aa627982a888b3138422c458f83662fbc42a88510b4915be7c090088a53108c3ed45199da23d3a27ec5d10db913e62518f2c89ef09cc15744978c1e1c2a21ecb6f0c4a2dcc3148b74877b2e5c5d483bd153d0e9e61c83a71f2d105e10383550bf90f1e09a8498858f055c1634303860635621b2c4a9068e185471541db82ae32d2054cd410286076a019c511014200cc1b280a900a60f1c19a8ff90e561cb45e2868f0caa1b446bf8ee104e60bfc4e48bdd02fa1c8c08e85fb05ee36421e3c0a909ea196c7fc872d0e562f145e9868f1a8218346bf8ee105fe05f408e83c7146a1e244ef43c799e6179415587fa815302a47fc872d0d1e19543b440a99ff21cac3968bc50d1e2f4c6ac8a0d1a823b8462f832b0b7227e46ac817f141a27bc4d8809d1ada163460986ef1bb602a420b43658142014c5258053014212ec6fa8e4309f628c4504872d04e60bd41968d710caa29c2181c12305e20f1a019c0330606028432a843c80670c0c0508033015e17da019c0a106ca00ca21ec0af0add0d961398ff90e5a13d432d832d05ea35c4057895280673fe43958bcb00661462181c0530142292c02980a1129e0d3425d8df51c8638ac6ee8a310d422822169c03f1fe10b1e40982fd16310aee0a1813f12590ae60a186151b610ade106879a851b146c3cb427185ee3baa133c22f051a191a131c2f1117106fe17889fc82bf08340af41718cca1982050c51104c6014c050817101fa12a427d872b0e5a2f1434781bf1bfa226a131c053014205c407e84a909f61cac5e28d410e5a1a3c13181bf0952231c6ac83570c1a22e45ef87c084c703f425484fb0e5a1a3c3958bc5015e06fc44441db8c2a36920b8c6550142098c25484fb0e562f146a0817104ce12a40ed84fa84cf13ec396868f0f0a217431583651149076e3958bc50e5a1a3c0df417184c6014c00e817106a60cbc1b1865504c6342c0ed820705761de42d582c683b712a427b872d17a61cac5e281db03563b843a141db9dc2076a131c0530a8905c602981710a8906fe1fd82ff1afd05c625484fb0e562f146a080af02e2221c0d58655127105c627d872d17a6342c32a8263035613e2054c873087a14c418682cb191502860548053014205c425d84fb0e5a1a3c6fe8d590e562f140708359037e099c2948c5f0b723762133cf1d185906fe4fe898f1bea06fc1998207185a287c628850682e30284054826710e60384029817104e2007630f801c84e33fe43958bc50c1a317c5b785b905a6094a0b8c0530976390c27d872d0d1e37f40b88e8712ed099e07086e519e9) (q (ReplayFast.packedGroup 6 0x41439b872c80a7014c19ac28119fe08a20d0ce491fda2292029c033050208a402980e109ea196c19a85ad038a17e42fa8507041e094c2e7855b0341026e106809a80a703f427a865b0976014c19a81c5050208a42fc85f50a0e083c0d084f506d216b45b2857109990e864808057127d0df61e88c6e84531e5400f42259a1624e2104cc2308fd06266b480b9041208920a8c9930b46295200fc01f0982243c0a881391369054600f84c1121e054432a89b920061cb4347872b179612ec3e88461069a31647158f0b1e0e182409d813701a6104c3b5878f1c76109c090866882a3007c260890f026626ba050c16d02ce333a00fc4c1014212ec32a8151068a13ec395872d17962f143478bd3003e27143ea8f071e1636e471f8e491c7633cc6b68089027604dc2be86090c1600a42f4845082a312ec196891b0f2613ec3e48910814313040c4851109ea244c05084bb0452274480183450e5a26ec3478bd31aa239246b68cf31c76272c04e858d0bca047427383d11d46313c2078d8f02920fac1c486250c3205443b0849b074208ca114c0a1045216b478489cb0962258c02b89ca8313130429384f503121ac425d80231f8e131c27f872b178a03b45728dab09d1062625d84ff0e561cb439a8bcb0d1e19d42848341110213ac1be81888a1322ac6ed896289d70c6c72b44e9901222aa050c0a1139113063ca84f50982195476289b900661e3c4d984bb0f2613ec4d6872d1be20f42260c7950a2226bc01984c1139a3fe4396870f09d2274419a85ad0f520da42f28ef3139513a64e68ff90e5a13d43c783d11395130625d8df5098111b628b87a288a70f942798744887f153c3bb43c387320f0a21dcde912f5105e33f868687e325f402b8a1c87a3139c3478bd31c7639246798d6d023a02742f2858d076b103426e83b486eb0dd42ec43b589ce210422e43819d4223621afc7fb05db183438442c78a9e042215fc2eb1b410ae60508a0c856f02e42d882a99f720062153c1b300310a6e06e86d50a9e162a13ac14504e90a4662b8bfd0c9e05b4641410f821e1b3a138cff90e562f146d54037806e32b2135c4b909fd099e2f68637180a1d4212bc3570f3108ce2058c4f07122032105c1a51539075e185874a834b150c1de419980c2312c70d40e795fa2bcc0b28a8081532a7c5d083b5153501e603f80790041002e32a800b015216d405c8ecf0152002c0d2820904160c4418980b90b6a08c412b833717fe13ac5fc8f831a02363c2068f3f09ba099c75180e708a611342b981d7033208cc70e851b05fa11b2133c6030a8e17142bd8cf884af02a40058229866e35a410480b90b6a2ffc112c109020a01dc078421585721c7443241d79ede0664104814c8333046c36a819682e702d4734400b8152002c0d9817303ae16bc3418ecf1c5e082405a82a90bf905ce32a81731dfa02a400581b30502095c2d78fc70d063b3c105809d045204f410a81991aae06842b99023044906662d782130c760a9c37b8b2316422c5c29a81990d4e1d1c2cc857d1689095e0d98337128624dc74480c10f1a2edc36e8955013a1a3c2fd8bef176a0c4c75642299e262882112c0a9001606cc0fb8083099a1a8210ac33708761bdc58c41d78b5e075c34141738152002c0b981d784160c447e385af1d9e06cc17b80b5071a3a7463281a103ae09c20b9c00b015216bc341400b8caa002a04cc0050259002e04c817313fe02a47c18235001606a44218a2082e702a404c86b91f061cca04cc2250132273c4ff8a21064602a42d7826f06860b8c30785bf0ca21db436182670ba63dca04cc225042a02a42d789f305ce0cdc704884b0f3a05cc4948a13013a13a42798429013108561128e85042a1ecc7914225815216bc7c182250452273c4ff8a4d12860c8c091834b0b7e095c0c0809d1be208c452b81a90c1a164c3288a530eda13a43618f3304d5095e2df834b0d1a2f14328860d1e9508a61a082150f661c12112c225139e27fc1918123154205f2112c33f06e6085606689b682e7283c4db833d0f19002e00580df082e10fa054c173015219542d68f09042a264410189a4842b05cc19a80a9038a17942d68f090caa089477e8d4b02e602a42d68655044a3bf4784831b06821e341ae8215146d08960b98335015207142f285ad1e1213ac32a822514a608a46f88a57064e04945f1901b0e260f9434b8d55081908a6054865502e616b4784822514a6250c02b868d1796045478380d7139d08960b980a90b5a3c241148df1044908a60548173068216b478482f30e0a1e3436d89551796045478380d713c508961a082f310961e3453a4211816e0422054c65501522644108821713090846054899102e60d04179833504e60844425878d1842269c4d2811d1cf613a42fd84290292117415780d901ba3122108c0a913220d04179890b0e0a2edc33586da84070d0441340a98caa08a40b98257149a080c51083470c1e02a427983270422169408e812514a613a478484290702168426f881f020908463468bc50c9902a6510860f068e3bf430f8a57095a326c0a18d410f3e02a4136876f0ad617ec7848c930d9630542e4829b1daa11d40e183970ad1080e12b8df10452095c0b983350406293452b8211139e038415b421182e608e41a5859314a63c242d0822504220412114c2291dfa) (ReplayFast.packedGroup 6 0x69c52a41bd827e3fda0d5c13914b1069e0008a5b099e25142788d3713a20d2c2df821514460d5c0c981350c1a353c6d8403d871e345c01e8a7e81f703ec55a4035800200d20d2c0010bf906863418eb517dd0676134821f04422b120a8c7af17962f147858f071c7e36e423584130e050506032855e8267118c0a08b6e824336d403840eb81d6042208fc11f124a17ac495411f8bda1aaa081c0011186224428c88d08177082c0d28fc9077902ce0008f7a815f000452282ef140901be6b0888a80673b4c31e402b85ca01ba00fc0011dd9000e103833317ba06f411640018006007c7218001006600ac057839b02061e4c4f840af803e000401980bb015e390c099832b033a02cc1b7811f11fa248425c84fb105e4004396858d0bca1a3c14c81511c91047e099878f0656378c0be8121023e034c41240b3803e000401981330f1e02ec057802b1c8624944ba87fd01650676099801f000200cc05d80af0056390c4938801016625da0a8ccaf044504ce00f8001006602ec05786550056390c4958a1512f60c9c1ba8de3142205f408e8121023e36240698345140d02ee000801f0176390c1cd802b0a2227f205dc1331902390c00081330f1e0cac019802b0176247c4fd8de306de05f44fb8121023e12e40698e308267144400f80010066390c0ed810f0b5a378c4b786e51fd902ee493813313f902ce194834d0976400c62c836b1c5637746ef882f0e5616f42dd8609026e104c2ca86670d7a1c0a057c0b90efd000605d8de5016605441ad81a100021e3c01980bb065602bc721801f12ea0dbc4b884b904d620bc39690010b1a1a3c2f2817d1c92047404e88590f26103c47e896d071606720d0c0b30f1e00cc05d832b015e390c2548ff91bd220bc396872f12ea16343478bd30dea05f47248cf3023a02742f2840f1d460ddc1e18970817702cc195863b015e05441ad8e43003e225c019878f117e02ec000836f117612e427d882f0e561cb42c6868f17a606842668cf3013a00a408e811f0bca1e4c20780d3116e0e2c17a819d883239ea05dce43016602bc44b832b09523fe4417872d0d1e372a059c0af02a2390c0598655097610ea059c1511c86195446240af82a202ec7218151003e195435882b9015e0d942d8892b016627d20a8c271033a069c6408150833b09c464082130d6209c414881ab06560672148c6b104e20cac721801f11720d9414888b704f316e47ae42718a2209c40d381519c860542138ce43003e1ac40198271140202bc1fc82d8833b390c3f784a70c1a20bc3c184d70c9102ee35884a90175034e5e28bcb069a3c1c7858db91c7e067406940bb9032007a059c355040e0cbc6098315017602cc13c80e50eb60082213cd891eee1f8a20cc14901c90fc609c888887a30be479443a1840e0d54628850706fb0d540258c0e86e30bc471a4369987a173a00fc795003d0d16395826a85eb22140198d590f1e1504347888f04821cb41b784fb0972222a16cc541123d007e721801e859f02944c542a386a6347a127c30b05b107860918370831f0e946918065031d076e0018a00821f02e42da833717fd040e0708660805700ac254810309f61cb4001803308c213d41e8878f021e076a081c5410056000c0818655015e24aa081c5410056000c13880af123d00ae2a084c101c212a423f80330a82130400180e102061954330802b13e9040e13880330a8213040f0800301c228044b785ad1ff20c9c395872d178a1a3c62f817f0b720274081853083c303841ac8207017200640f0824e81ab037439e805b020d034e20980d501a61c0c334846b0baa109a14fc50b0a1a32aa149c4e70cc9069625081a48453007c4db4225924225347a48946841f14f42ff41db88ee24920e2c80b01f9054600181508207173c0f4810282e30bb45b7401d803a09020a8cde512dd014e6f880fc8047112416140038066000c19982810452081c02984f51ad216c40118bbd02a2196c103835105263a1a0a8c2070b622ef419981c5100e33a414f82a5098e076a001c0030065043e27d872b17960d3462b8e2b1e0e3c2c23584130ed5000e25d810f000500b631d865a800700b47048003026600b2001c00309ea0b3c016834d00060a0411481510b5a13ec6ee8c571c561cb409a85b90c0e1a3c10783f105461062016c02d021f000c31d8526805b000c029802d06d214444a2402d89f61cb434785110741000e25d828104520d44001810f09f61cac5e28e3f1b7215345e58f0b026e3d540fe834d0e5a0d143048bd3065635b4679802d0d9e14b42be8170821f12ec6858003021e13d41be8003021e13ec395872d178a1bec029800317a61a3c23084371a7623fc3c88e3b1c9235b4679811f013a16342ca85910bce313c1f284ed0da5043e087827305ea0cb47e284fa821f014c75086be8007342c1128655000612ec2a14003850208a432a835109760d1427d88230e561cb41938f55069a1a3c0fe8ddd1bbe38ac266810f0d9e04ec06986090242000a112c65500a612ec6fa82248a870d144c3450998f23e1219ac335014d0a461a0829083c3078408144ff986e1522275c4d51b0d13a601d8f9e80a7014c019433588c20072029c05309ea0cd4167c3690cb5014e0298461059d1336193817c896315d42bc804e8937019c0fb42cf89ea131c167447f89f6))) (q (ReplayFast.packedGroup 6 0x16567c9843c8b2718343c3430180fa0c022c8c50f1c31162e71f86430ed9156e15c8c5d0531036e17c81cf0ab6342c1a8836319ea33541868d251b66036c2bcc55d0b9607d43c581c1103a335a2baceb919e5156e17c855a8ad334bc0eb455b86aa322c18581cf05ad153e13582b9013e0a6221dc0a3015610ea2a6c5591ba9150e470882711a90b3e05182ce83b315cc0ec454184e20bd41de85a7083114f61a0834b03e514c6307841e8a5308a412f82708a4f049413f431b86361d541ae437b85ee0dea1e0cb27152e05945c740a981522e841e083b7174514961e787288a3f135467d44f7866613da28cccf70f4a0e4a0afc15f1881039e073851902ba05ac58f45199522058454145118daa064204ac4e3012a366a15fc4b5057d13b62768d7e8a1b1c747fb450786822ada133c2f104cd13ee36d8429097e391a27cc51b1e76008227acdef0603010c08442bf85d60afa134c22d000209a2133c60d095a099a15fc60f068e17ac15f8d3306021d3a276c71d1b81135e0918f3109ad131e69780350451110e256844286ff131c1bf84a9107d135e13781231ea1035e1b280d70871133e5e48222899b0bcc1788271098200d422544c18002196a154c0b905510d261a481f2801730543b78d408003000400544bb80021eea25cc0010be512ce0008ba4895f000428f44a980023d92253c0011e5511fe0008e8888ef0004742446b80023072231c00111a1118600088b288bb000448c445b800227a222bc00114e5112e00088dc8877000447644398002270a217c00113e510960008a32883f00045154419800228821fac00114790f1e0008a60878700044aa43bd8002294a1d0c00114f10e3e0008a6486eb000453d436f8002252a1b5c00112a10d960008936868b000449443298002250a193c00111210bd60008a5a85df000452642d98002291215cc00112f10a660008a0a85230004461427f8002283a13dc001142509c600089fe84d7000450b42698002228a132c001130908b600089aa844f0004485422580022682111c0011321085600088f8841700044ee41f38002273a0ebc00112b906f60008a68836f000442941ab8002297a0c3c00111c905fe0008a0481d300044eb406f8002266202bc34d0dae1db434d8e3f030e181c1e3404b814a293a020c0e30a3500c61f0815f07bd00367ae85c90019003e0988149099100361aa8041040e3d7402b850718a20cbc719827b17de12dc0e78231001a003c00b80e3009600c40f5806f01d205fc0eb81550cb610bc67b860082ff185c2a483e081d3161407486170a920f7c32d815f898a3452037c4b7001a038c7ae804100ae141c06d8031002e08c40f5800f009616146888c41108a01ba074c27b03ae057c0aa8601085d01be7ae835500ae141c13d820718a22fbc11881b5025a07ac25b80c9039e03a403786010992185c217406f82be181c7ce806e82bf09ec0eb8c9308960552074c4b71eba34440e780e90856116c22b85d709a6075c24a8154806312dc7ae804100ae141c1aa827b001a003c00b80e3039e00c2025c27b039e0d540f6803184fe0554653400d808208c40da8f5d00ae141c13d84b7039e00340f681ef194e04240af400d808208c40da8355040e3d7402b850718a20cbc13d8bef096e073c10982390566012c7b084af194e07e41d5851b001a057c07980831882196c0bf84e10a0600c20bfc3550082081c7ae80570a0e31441978e330b82196c1188c41039e3d842ee827b194e0eac2578bef096e161410982390566149422e8501006300c4074cf5f044900c625e83f504ca1adc35a86e901de03a45c58b0700622e0a074c1cb0392152c5d3404b808208c40da8355040e3d7402b850718a20cbc2e08bef096e073c0f5865b0d763e74084815f01d2075c30c804b014d057e28d8bf680af16ac7b6404b87e2202c7af888480833d740208227096e023c0e7804b1e7a172c0fb404b8082089c199832f062e12dc04e80c9039e038407f81f305c22b64023817f0d1a2f2c7838d2f123d010625b808f1eba081c1aa804b045e06dc0208507017e3d6c102404b8b560e82023c00114b606ac0238a59097e29541058945037a38241b98d5900ae3be451189d11402264c18b83551d56057c025420b8002296c0238a591a6e37c44e88a230b7e183c0edcb6f19c22daa0dec00114b606ac0238a59097e295409284a1069a1094511868d17960d2408a89d0808f000452d81bd128a34dc4e881ab0942011c523860d1dc21dbc3b88c150ce2107a0d5c1db128a06ac52c81bd808e291c1cc834d095635fc3b78c150379076e00081ab14b2296c2788d9b149e076c0008a5b09e2407a0d5c047148e06ac52a84b316c906ae0008a9514b5069e26184ef1b35011e000804714b606ac4a284f1192e34dc30284c313a229540928a590b7e0d2c29481a709f208541f28a4f06ee288c60d80b70db106ae0d58001008e1e9452d40478002296c27184e1149e295402381a714b1011e0008a5b008e251426184e114aa134c26a83731c8e27443468d5b1df228047e78ce91c12288a023c00114b634dc1058a59098637c400089d100e21dbc3378a5b09c6293c1f3876d0da616fc511860f09c2295409284b5057e10e41118ce1056a2c445ce80470ee9088e3548b9f190a2c4a105c00114b6138c52784e103b7) (q (ReplayFast.packedGroup 6 0xa4420f80bf1432026c497833f016e28b467b875f1c46289a04dc0bf143202dc516809b083e34dc4de831f052233dc0908a268137026c50c80bf8cb2107a04dc341017e043c04d892e821f02dc51680bf083e13c418f835b0ebe388c1ae8a270db62f146bf8a2901cb12fc6cd40bf86b6232451283410ebe2bc205bc653083d026e1b989bd0136232420f80b712fe194c516841f068205445148057104e289a05bc10f040e16c405c8683145a11a43d589ec81370dcc4de841f068239ac34d8bcb0db609844bf8653145a1f346058247066627b2026ca41005f3a84523400381360a2c0f381e5009a0f84247802f0596019c0018153002e32ec1f180b718661e946cd810919ee041c62280c504920914733865905f900be04d8659016e07940f3804d07c20a2c00182cb00ce054c63c809b091e366c42b80f507c632ec0ef8cf71fc630c408b83ad18660b8417e8281055e3e6c0178309062e095428980c080070b2c0f3804d051602dc0338c3300062c6c2f84003851601340f281e707c60f84247848b0596026c05f8067016e30cc24980e50f4a2b5467b84e501c6196417e8003093a10f2072c1e70596026c03380b718662b545f585ce818312d446c40bf870a138c66182c319ce053204dc2cb03ce079402683e10516122c24783e300ce02dc61980bf070a330c0608147029a039404d40c18596019c0a983f318f203d408140bf83ca0b2c03380c1030632ec0a98017017d060e08181e503ce013414580b70596019c61985f116363e72060c1e502120a2c0f381e5009a0f8424780b70596019c6198b1b0a5e079c1658067022e054c00b80c5040e041c5f58249062a08ac2e7404d83ca079c0268c35015102fe08180bf1f39013661a80b70596019c619828b009a03041cd811081830a2c02684f30182147c24a40c18596019c05b8c33009a077414584f3038604d4170860703060b0436486cb0d1e2f4c36f8d370a0a139427084e31ab20b5c17d861d056a14743e780c11fba10040e842d7838e38ec50341838596013409a82e1030613942708a2d144e0cac31c4183851613cc282404d8596019c14581c3026a0b8402686070922060c16b892f1dc63c2a16bc2e105821b24366868f0d3e3c2c28284e509c2253471e894683070dbc20f8d8318c102de0f2828b03ce0b2c03381c305c20e7c2b385650ac202a402684f3028e125426a842905ae0b8c757851f03061b540848001016a02dc6ea42e381e60d4c2798eaf06c2147c7ce8ea9048a09fc2f042d789e6141420f834705b21e341e3404d826a0b840a98119092a13bc1b7841f18c21a743658531058100be5d48b2d161e2bbc54e852b005e1a9402642bd8c0210f2145cc2503ce07941f0828b05960a466b787fa8517079c0f280a884ff00d408142358ad20d12117c2291a5e116a10aca93085d04460818035022208542174111822207f601680b2822307f40818215006a02cc1958ea104fe08bc27984291a761db43478bd307f6376c7248d6d05320ae404e858d09ce304c26f8111098d08be01a8ea104fe0cac175834704f635fc0a184ad00661db45be85e50d1e2f4c08e83fb1c9235b414c809d0b1a139c1da42159a5e02ca0fec103006a08541a2836501660d1c1918bf51e4a1d74194802b8c1e0d1c172826f178a1b1c01586cf0c960af422e81fd1b7908560818035069a08542178e6b0d362f4c5fa80b2842b3a0c0678103845e0c9c10a844b099a0cfc18e828b02060a4410a822f064e112c24b87c708c5040e10a822f08960a040818215099a08bc193844b067e0c7411a828b9c1a118211ac215099a08bc193844b067e0c741ae81150db5085611a8215052108d611a8d0b08c5085632a8d2f042908d61178e09064d08be0c1822f08960c7426685070c1a014a0c1c183045f3b14148822f17ea17b43ae8763178a19bc69d846300e211842d9814f08860902117c655042905860b0865e84470c8c18e8270835306a412e826505ca0ae20dac0f306e106a621c82e5045102ce1868319016600040c1c44b063a118c173844b0966141a059c319061a060c059822304be08bc0d48365036a10e2117c035068a14a40dac1b5046906a619d85af066e08bc0d4828a836b06d42f881a4845f0cec2d78231013a1842111c5af066e00d420c82710646048c171826f044607cc1a1828b035208bc11881fd013a3c82145c26f05c60c8c145873909ad088e11a81a90a7102ce01a83ab07ea0b8c13780b304460c84051812305ad02ce01a80b31cb50fd6138826105710eae20c826104c90dc6052843b04490c6618683f506e20bd417384bb04d60c6472d82f486e30c3417a837110960dd21b8c18303ae0e6c22d830d05ea0c741fa82e706d90c360c1865503ae0fd41a3860f061a19343b786cb05d62dbc0d2839b0546116c67081350b7e2ecc5a58ee904d50c3630782eb068e085425d826b02460c8c13786ad06ea19343b6876f0d461a3c3618689061a188422b430d84d612a41b8842703790c2e60886ec8307060c186830b1c121064231847f006a20e4217430b80020c2a186c655061738241fa43078a36178c01042d7868e135c183817884a30c4c3f2405d80ba0c2c7a6405d839e0be406d83550b320b5c0308cf51a163d3418682510b9615e402e81f50756005c0718caf1d2605522ccc2f91c71) (ReplayFast.packedGroup 6 0x3b7c38f815482030ffc1f7809702010656233802e82e7025c082416382e605bc0b1418787ba1044017417f802e0044078417d8ca6000205dc0bb07c600ba0b9ca9d02ce2a120a8c00104fd04ee29f8c72826f126c43040e5873200ba071c2f901a206d407980c31a4d034601a80e501c604dc06882c5045103461a580d0826f034401a813681c7034401a80e3026f0d1c217412980ba3492071c0350572376c3468bc501a203941a6834b068a08a417c85b31786073c02e8dd91a4a08342bc40d1806a039409d803502a20ae40718229065604dc1a280d10b7e1ef414c85b102521db43b8868f0ce2392471d809d022e3a8c017841d0836114c13d4151806a038c12e822881c705440728035026e0d140798207065e302c3b6864f0b72350c071837d0221054601a82b91bb61a345e280e501e6193c32685b90c0e18c4088413781ca39ac34d869f0d1e1dcc01a81371bb60ae209bc035026e0a64778813b8caa09aa09bc65504d6392404e877f025301c411440e5806a088c13880e5068a13347ba40e5806a03cc1388111109637c413d40e199d60da205bc0b70749031e2e5855f00dd02de2af8571184d02b62e185731bf502a60548ac7043e2b42054c21d04422e0204dc265013e1092037c3e1015200ba02bc2c30e41007e69b805701b60e6c070861f003e041c041802f099612f45d640579a6e1302026c4df012e065a022c3df108a00ba01dc379005d00ce25e802f807602b416c8653148e00cc02b803b015a0b640178653148e00cc270804d008a0274724868d0112325c49d4045807602b401980450b060b62022c0ad00760b643298a47009a23542c68e8f031a26242d88a3e806700ec05682d90066194c5234033815a00ec037898905b200bc25f8a43009a01144fb80330bca138446a809f1d1e376c09c8a3f0b1a1a3449d8bc509e235fc69d8bbb013609d406384df07da0394205844f016d03967088f66818f11243e140b7881e339c1c5828c80df02b401d82d9005e12fc521804513ee01bc056803b05b2194c523832b008a27dc01985e50eda1a3c5e9817d1c9235b408e809d0b1a393a037cd7f1a7604dc5dd4045815a00ec02285ed0065015e01985e5007602b416c802f09c2013446a8a3f08023bc41f386930d2e134437c84211b32031a019c03b015a00cc022c0e5148d00ce02b803b015a0b64017803300de290a019c0ad19e61d745e2832b0076013446a80331dc2026c4e38e631a5e01144c44057807602b402688d5080215d2017c0ad00762904072802e809b015c026829080af013404d803b015a0b643298cf7148e29046a88d3d0eb9013601d80ad05b202dc49d80e5148e04a45218057009904a601d80ad016e04e449d40e5815a00ec32982d8816f00ec05682d909e234dc1ab8df10cae06540c98bbb0ca6290c06c8135028a1aec056803b148e35fc2cd8f170eda29044fb8bd31ada16340b98293131211bc51f40ad8cb202b2057cf591ec502b632a81bd1a5e05fc056868f17a638ec679811d0bca0aac04d8e091d8a0dba056c655037a34bc0bf876d1a1634ec04d406f89de0392022cce913ed00ee01d80af02522fb405b403b8076061c303813b015e04a45f6834100de0d6c76d8903019e01147648aa70d362f2c4ca85b90d1e2f4c36d84e303a235b46798699013a16342f28971081a13ac13b85cf07d6076201dc1870c0e04ec094803b068201bc1ad889d1116096c45687af02a202b45e58bc501fa026c7838f0b0c9e13bc0648413026a16e412c8703186a3e220c3c1ab007604a444e825b030e22b20d5c12904c2097c4b2818786b201bc278803b06b6064c307860d0136053c07e413b815e04a401d88e704c2266a094c849027602bc0948a07030e253412f89d9092e04da0c3c0af02522124503813b04be27640c1c35903a504a609481530e0a00ec1a0806f06b61b6c36e8bc517a635fc67980fd0dae35aa0a9c2f7050d04ee09d803b015e239c1a0806f06b611c42a1413b807602bc473831f06b602fc07e413799d2026a090c84b01f903a630680fc807700ec057c65300dd00ee03780af068200ec67b882714c500ee07480af063e01bc1a082f31c460d7436e868f19ee04844a38a5d063600ec0be412180de33dc4a382b71a6e265c12d89d281d303a403780af00ae0d041798827109a0122074c0af00de13bc1a088270e0a13ec53140af815e01bc074831f1096252469b82f306da2752074c84b14cd02be14880af0272299a057c31f05e61f345fe85070db618345e581151cbe08fc4ea406f8242061c1308121030e00d425c835b00de04dc0de8341015e3d3c57886db03562f2c5e28e6b00e20dbc1fc80e8826f0d040908f250971048600081bd024204a63d8809a824304a46f88120825300040de831f017e0e3a090c001037a0dbc0db835b099a0122044c34d17962f14785864d1b3a04d4303849901f9012618f834106ba1b6c5e28db91796397c32f86dd17a61a3c71d8d6d19e6392429685e7005204a409d81370112182c2be8450807713c4297835b024a00ec0e3899714ba01245dd82f30f3a04845f9403b89e214bc67b901f052212841ab86570326065409a814501b20084179831f00760db44b2403b81d601b401d841702e9048604e858d1c4d045e0918526821f11945b040bf8c1a02de17985068137)))) (q (q (ReplayFast.packedGroup 6 0x8ac57d8039007e3e72029c22b099a2be4029803f007203ea029c03501e60334266822b15f202641118cb31632196c071805301fa04fc05f832880a703cc02981a30149038e079807310d1033600081fc811303cc00081108037050c09f8939003624ca043c4ad163d018e0328c3a80bb017444680631c12232a031c063117a021c68588d6810f0d6c0d5805d111a0c741ad81031c021b6c36e80890d1e3be44744063810e235c031821911d1018e081805d111a021c03188d6810f34bc1a7405d810e017446b408786b604846f888cb019a021c45e40cd819a071c47740cd86b618ec0d588ef06820c740818c210f1a1a0408e88e90bca2f54055c275014d021e19d80cc80e339e422f404d8206013432988a4809b017444d834105e6040c0268241063e388c1ae82d9113d018e1718f4e80bb1964081404d8206212c32c889a805b0cbc1038e8706a22f82010c4391c121172000c07105f2000402e81cf025237641e8820d0296051401085cb0f15000608b80710002040c071811700e20be4055800104fe040c0168655045e0134043806301a1021e2bd8e6f07060b2c2e784dd07d631dc23685c480c708ac70e807300c60bc40bb4063810e1a12026c4e706ae10a473d87f90b0e39ec0a784f306ae137c02683eb022a008430b81d900c502ae03884090002040c05580d10646049c0da8d2f08d5049e05580710002040c068822b02f21a5c3b3811717ea19541164117881201c2055c0010206034417880710002040c12e822b04fe084c17c8ebf00e2000408180ab0caa08ba055c2f900ba0ce2038c001020600b41ab80d11be203f442584ad060604d40c984db00e2029473785ad0b62133c17a4071831e132c13d400189820be4000802d1be2342c00f822f06ae300c05580710cc203641b183170cae045c2c8812704ae146c0e084db0536132c0b180ff189e163443b863e824f002421f41178cc2036432b824f03be051421f407180e21db45e98bf50ab502ae1ab8363062e300c00f80011a1608bc32b8df101e60dd4134826b05e23b841a581ff0b7e048c3b687710f3e1a3c359856b022e198422b80ab0301045e06480d90486070c3c5821c822b375c0ef402d805a045431d8df106fd00b608a8d0b0059045608a810302fa045c17a82030741045e08a810302fa37c4685837e822b03cc0298115022e1024116411781e619540294115814603cc0298d0b1be219541ba83a1024e09aa029c10301a2071408b8115033e014a0e2c117038a045208bc0b31e4e02cc31d827f0a81045608180350cb6040c266863b0166088c08b8c0d04e20ef41948d5b0d1a2f2c08a8e7d03e50c360a0854d0a910c1e032804485ff2e1c7ac815485df138c67341af880606ba172c2e516a10ba62f6826885cf142c1d342e5951e08fc5ac4225844a262a09ec941027a287a14dc0831e210a4e14d84f11b360d5c32b8193099205141494247848e2a3a14dc4f106ae18cc0c981450535096612c8a8e814329240508a6c856315641d340a186820c74050425584aa2d9a14bc2970881099600081028457048c06841a99c1209920cccb5916a208ac5b341518332041a020c2b10081038e068812301c606a405940a582a209fc08180a501a2048c57d80af1575054608182ef04c2054417742b986aa081c77b404985e60122137caef15da119456d42378b9a02ea0d4c0f304fe18ec11781a904ba0ae413285ed04de35ea0cfc19f0779075e116825d08b6195411b81d684b32d9c12c8b50853303945ac4279800a0e4a105c7290fe6041a0a8c22502a2082c212827905d20cec18f84fd06b909e619d82988417054411282790206082c17282999e4a0a62172c22502a60542105c33f067a0dac00f820a84f309e412f820a84f318ec0064151844a115c059835b02a20a640be8103095e3d3c36d8bcb178a37c41b58e7d1b7209e410542e381121b6a16cc6d70db9089611282f306821c14425878d0dba267c4ce86d70ca6268a16bc5231fb60fda165ccef1d4604c2162c2ab127e19641e142ab8582223c13082ab120d0b061e182c1120e0aac32c893e85830b0449283c30cb224fc0be82c485830f0c32c893f02fa255c1a082c1122a1ec43d78933178a34c429942c59e4e255a160c2ab04b6241a157c2f7039e032a155c3c30ca6255c1a082ab12ae0abc3b38cf31ada17942c682c1102e2b62160c2e110d90abe33a869708823924170809d0b1d0aae792892485230d24194428d820613c444484ef02720902145cd7f05fe18f2143c3cb19f903a60748b6e821f2dcc0878b2284ab2d4412a8b6484f703945ad4277959e2b4c2328aae838b37c40e242758c1a141a131c0f3022101d61d68074805f0f140174259877e00ba12ac3bb005d0926255802e848f0ee40174245876e00ba11fc3b3005d08ae1d8802e84530ebc017421f8ada00ba00dc4a3003508761ab830683bf0d5c27c404b809607420eec34109d9032e04180ca816b02d43bb41d382a23ba201bc0ff006d074602388de838f194c0a841618e523fec05d40a1814205846104099802202620b1c163078106761098423033900ae19581c706ca0d145fa802b0eb9071e7048d2f085d04ce09986ea80e701cc017401b8036111c2f582ff0e2235e20dec7750a3106de179826283570bcc46b419780fa01dc010405b80b6) (q (ReplayFast.packedGroup 6 0x2660a880d30092038c0a084490132137a003c0070e4a04120a0c397016a081c07f8140840f0e5c0cc81c78b960052056c39701fe02d40568141833217340f781b4815b0544024807701a6038c22484df012e001c07883970712065c1f5804f039e0acc11c82c301fe03cc5b48abb02822cda003c0070e9216142e7404f8c3e071c056804e8283088466c81cc8133001c3a480990b9d02fe18e834101a2081c17980bf0e0a256c36e8f270a422b6434781410b1a02747678dcb1211081e41382c082831c1442586dd0282249a0c2ce01067e06120a2c0cd0289033e63e80cf023d04ee09d829f18e507e6195831d008d07de186806e8037057400d41bb8e5206520d7c3010da9062e1a6878c803b036c00e41238862048a0a8c4c90091043673a80d719a1019e0628fe71895010e0d780d50062019c0218395021a0ff40c5815705ee07e40e78150831703340cf8107031618d2033c50b037639440fb82f700ce055c00f8c32835f13242428045035e345a0ffc295026103de07a83cb04ee03dc13741f383e6155a0fec34d18fa1a044798219118907ee30f855d0c360d5424041f38856175c0c0413d83e604f4222878d17e629da0f9c2bb027e0d043c682c4828f2d641238b668003051c0a58000828b0d5c0a2819283d3033c57141af87fa03ec0838061035d077e22480d309be1fd439d41d581b6082a0dac40b036905ce18083928063020c0848107011e076c1e483d30b9e02d4018829b0026155417e81d5049605cc07841db81aa15ec2e78053008900c60188d85195d075e25881f883a7038c044810906021124661873e834f0e941d1850b04f102ce1ea8780809302cc0e98729032a172c05a80b3034e1d240eb81df03b6074c0a7872701a201220efc0b303d20cc20edc1a701661d240f4825303af03fc090c5cd0241074e05981a701f604440948780838f09f40ab861f02361cc42194049838e1f844e689170092279a0e1c42d198502ce5b281a70212070c0598a8f048a2d620e1c0d30136345a0d3c25505620252059c0b301f6082a0b9c0cd03ee07ec70f8c32824710b426440078246070c05285cd036e069c06d847b1f4201140b98c6b000e37420a2c357028a203a0d3c5cd036e06640e184c901c602940d38720836f048c80a81c282bf074413388b88247057c0e180a50b9a048c0db819902e611f20dbc5cd0246057c105819882bf048c2e480d10b9a02d40e180e3014a06640db81d303ae15141d4833104a61ca407c815e83af066423e858d186a0ffc198825318ce22ac45a82f30a41074e0e180a501c6173409181b7033201940e98c3b08f9074e2e681230fe606620dbc1d70331057e44188ab106a22d2091c0d1016a070c07180a50cc6057c7d0853f19a2211c0e980db089a11247ce854509be16042db8afb003a13dc0db85530246076444288b9106a23120eccca90325069e2248007034d05ce1ff81731ba1075e089819300ca1fcc1ac8cdd08f9070e0e185cd04a9070e42385cd00de02ec0e18fa083a70c0439041c7849209ea0e2c7270c5a041a0e1c111037b1ffc0b041b58462389c3eb8224835714ec0bb41a981362fea0d3cdd109bd0696118804d8fae013204ac09516c9068e066859e80030bbc000419f852600020c8c2870001063e3ac80008313069c000418188b200020afc15f000105e6288800082ef06f400041638a3e0002095c12b000100c60188000829f21f4000414b8db200020a3c6bb0001050636b80008253366c00041278f4a0002090c5830001045e80f8000822b18cc000411383220002088ccf7000104363ba80008207325c00041018c0a000207dc4ef0001038e280800081b712fc00040d7898a000206ac4c30001034e270800081a3194c00040cd89e2000205ac659000102ce2828000814b140c000409b89c6000204acb5904522d4202dc5810201014e2928141020d008e0118d8c8073000408483d907ae025201ac301008900b6000803f0b52044c02d8cf718c900ae612804480530c7c32f4021a03207da000c05303fa02cc000802106ca0d1c69d876d0d1e2f4c5fa83451c920274014802d00a6008400083650c1e11742df81da8053000404d82268043014c0598021000200ac0fe4021869a014c0fe80b3065600840d4809b0eda1a6c01c8db91e0e3c2c3bd85b9019200d42c6839d1d7635b408680290eba1d9406986731c7900d601a8103051e173a04dc32b065a1a3c5e98e491ada086c336826d05f635c201cc76d0d363c1c69d800101ad008602980b3004207f419680350206000478c8188804307f4000809b1e32008470480388137382404d409998b616140824053806a099432d8d0b000200d41328053046a040c06d8373045d014e029803504ca0744697827080a70d6c029408986023eca000c08903a60002044c001177e014e01a82650cb5000601a8103000202cc029832b01aa007c132822f034a085415186e1028e036436a8197058e02d42a7830b0d2a07fc174405380a600d413280010206007c23b80b30656129c11787b306b9014e01a8103000202cc00f8265045e1064192827080730dcc1b240358112034401a82630caa102469781d6806b00d401c80cd01e608ac57d812d18f20334079822b00a600d457d82fd01a2088c633809d19de05e425b868d0a7a2f2c30882908073) (ReplayFast.packedGroup 6 0x16340eb80b505c20344176813d03f2061405f401380da042400780070046004c06a810d0055004e084800700de02ec58d8c250a7e05da001c06d0212003c003800301aa04340098c250b9a0112009c06d020e01840048007001e000c06a8155023204241ff80130136038c26f40138212000c086800701aa041c04780091c36004c02985c70089004e004815706aa148c60780668007042400181111cea08da001c163020e042404780091c3601842d480071bde055c2028e7506aa056c0c080030c82031c60785cd03ed003e0128109020e003c5b28a8f02ca05ac58e85a915f5003e007800700320f3c547400f80da004c03681070212023c004800f013216e400380d5016a187c0688b6f05da164c18f80cb05c22ff2009c1070212023c00780130e4a001c01880d701aa038c05280170022037c2408434802f001c00482af01e1003e00785ce8027041c007800701aa011402c80b6801f001c1e68018801300240038189001e051430f8b6f0c1a002400980070312003c0a2861f003e00bc5b78017017200e467c402f8012004c0a780070312003c0a2861f003e172401882a716de005e0f1825b06cd004e00480070312003c0a2861f016a05c2007c00700fe0842004c0b500120294003812b002e003c012802f0212039c035813105a6004c6c9400f801e005e0038657028a37c403f84f4801f033400484d5003e001c00782090196004e00382fd010615ec1f98c69020e2c6c690400f800e04ac32e8c65001e020c0ad400f9ce6197400382fd0006020c2bd83f318d20312004c103000e004c018800f002600240a280b51051004e01b80350012005c0128109018a001c093812b008639d43ab85cd008a30940094043819a2fa41888682806f00d40048017004a0424062805b0bb61a0a01ac007001e040c01a811302f206bc03f81da806b001c09380350cba3b7c36a8106806b001c0078103028a01fc18081da801f00d4003800f01b2037403c80ea806b001c09380d10b9a381c00780d90a921b5403c8034805f061c003812b029e0c0441940198032009e54780258106001a011c57b000d00665ac800700da009401780d7021200640118045021a010a011c00701aa079c0f6806d0212041c59b819b00c202740648051000e03cc0138075004619ec33c82b301de05640e5810b0aa20fa4100808d0e0208f420d401980322c72017c019163a0094036806f16b2001c017803701a6026c2038108806f001c081812702ad00be00182b3059a00bc0f68026805f03cc0118b8505a22e22011c051000e03cc011402580322c740368107021216a40b4401980321052011c67d039900660368019004e00940ce800701ae1abc57d401982ca2d940ae8b5915f6001c06b805101e601d433d8c3f0262001c14082a1053a2cb437381b10a6e14d45d783d31735003e7d38007800e01240528019006e082c23c84df001e065c04b8022801f012400c83a70a2a082c06d80a5006e1bfc15b8049000e006410583a7002e142c23c8077186a405461e807d001e07d40e087dd02360a945a180070032012416e8b6f0c4e2db2007c049000e0064105801700ee01f423c901505c2003c17d87dd02360474017858d02fa07e41ce800700da012425080f303a20d04345402f800e01dc0708018801f012400c820b01b6003c05a82fc800f001c12c80191a1a041a011c093020900660038199016a1734003801903de06d400c85cb01fe005200cc2e5000f008c0248019006e02243c08847014a11242e7800709bd008e0178301009200dc01184eb024602240588196805f0124044806d006e0c040178019094206a416180470992151c0b982a90a1e013c0be80b50b9e04ec0fc8cc3020a024404c8205049a07d40ff82e10292302424f813502ea1a146958bcb1e160b12027c0371be2053411d4047806e0b0c00c85cf006e06a40448049032e070c08280c90136137c1f583e5089e0e2406d82c3197a00bc00c84a10b7202a400f80b502fa015c3ef804f08661bc4303848d026a06fc5af8ab9008e08841c680ac815304140bf819f0c3e015c5b78b610c462d72044c02f0032051a01bc0e3009100be02481d505ce05ca00cc5cd0a7600bc00c810901723f6200cc74903de0062017c0490112112407183010e7e06a410680490112036c0e280b5005e05040e981ef006e02a2017c0490112112407183010e7e06a4017820d820e04140e18196805f0124180873f0112036c66385730892038c0d48141089a15ac1bb84a10192074c0368197006e00bc37987150466128421986070c3e19140a2813508ea02b20e9c1d3009106fe38d8474833b07b403740bd807e3fbc05e405980b20c1a0a8c489185103960a880e50a8905461cb815100ae051a0a8c14102a208fc5a8415180ae2a3a0a0c57702820c041c8414182a2012407187f500ae0422023c04705e606fa023c14113fa011c2f68aa482830a5c05f40ad931e242417982968133092c707405782a20124071807d02821124226844f01321d240f881ef1ece02d4156801900ae0394056820d033a2cb2106cf71131d0676156819d05060a143be8288815b02d44fe897705e6067204cc15100920504224807d01c6015c0a880490282113c226844900fa034c07185cf016a16e426f83e501323d9c08280c9015a051400f87a10b11))) (q (ReplayFast.packedGroup 6 0x540078a4f009604bc6fc8013156a1a442bd80d50e22006655f80a70c5e2f8a00ac009000602d400280d10252012c0978abc801b002400180d10016001405a8007002a045c094801702a60bdc061800d156a2af40b3816d006605bc556801914fa0204632401581a2002c00280b5001e001c00a801705ee09cc00d811d024a0dec4c68e631bb6027c74785e50d1a29242c68d9115560c240dc830500020b1200dc0d10016001405a8007002a00640018e3b0d2e1d9c0688005016a005c17b800f1d620e740a9858d017a35444c680a3013e2ad4524862f0816331c55f40199c761a5c3b380d10016001405a800f000e005c17b832b06f62be475885e5155606e46a88627131a162c05182c502962aa200bc13103c218044088b02802b0024080800f002301cc00480db0202006a003c00914463a8450e811701b60d7a002c00301a20c74002800701aa005a003c003063a034400b80090252004400282f30202003c1ad80d11be22d9425a82ab067e2bc40504005800a00cc5b24005800600440028df10222003c18e84a105e601cc69582ab000e006400a805f00a900560018015000a044400c80b30f720d6c00780111be20bcc18e84a100e634ac1558007036e06d200cc00f00e62a3a003c00f000e07a200ac003002200146f88111001e00645ac8007040e00542e58c6701f202147ed82b90275001e001856f1f02001a00cc09b1be2044423c8483090a002400180d1186a0b6c17b84df0c02018c5b680cf15c500160018009001e034405382490032132414c8525074a3fec3f98259000a077c07a401b8006034405382990a4a2a3a00cc00901ca04a40de8b5a8023002400c800f0022040400582030f4e28ba00cc003002203440c483348023003c039835b00162a3c1798b4305fa07940f881eb05022cdc5b38b2d04be09842a581c9043e39b2007c00900060044005800f1d42233400e8116801f000c00880b500320e040688011001e0d0400c801b05e6000c18f8e010a0e00a40fe86dd0c0e04d417b8273049e35c200dc7c5055500660048003001e02d400880d1022e036c05387e900060fc2007c0090006034405a8df106ae064c09a80a7022a0044007815f095a0bdc2cd88d9020203947fb8717182a2f4c3b7828b1dc2179402088aa801f002400180d1016a37c41ab8193026a029c00c81dd001d0066004800301a237c40538357032604d408b8101094203942868daa8023000c068800b11a602d40e882f3002204446f888f30316224a008c00301a202d400881d0802f0bcc055400b816a002a009c073007600f45a8400b842e002a008c84b014d002e00182b301a2004c41681d10016044406088d90bd6183c3a9400b8006034405384ad0286184c00580090026034408080108027183c009400b81ca002c23a401380120acc068801316de187c15a8111183e295470482c5003203542bd8129035a292417e809f031a26342c681b3002e3b3c72a81830b9e00b409b4019806601cc5b280090006044406884870326044c187830916da2a3c40884e92011004e21b82b301a22dbc2ce80130bd62db2009c009086e03441598b6f0b3a12d41758347024a11cc5008597128a004c09a808b13a2005c12e8992802f000c004819306220c241878113036606846ba87411f3a00fc0ec4013824a3e1a008c00311b20afc0e8400d80060b3c2bf805c801302d4001800d0006002407d80fd0c1a2dbc00980171096004200bc00301f6187c0668cdf03f612042ef81cf05aa142425b82d718cd0046001801301f603f430680cd16de187c004801101da20240d18ae88027000c07d80fd10960a32008c00301f603346ec87070a120942004c0e30011003607d813901f900260088009002603442bd800d0ac61652006c0110af60344009800901f633c4613901d00d20032009c003019a004400482e101f603f406880130266187c2c88c1f05ee043c08f80cf052e2042009c0d10af603ec0668157059a0bdc15e401181f600242648011012a06547e1812118a5004607d81a702c1003600180fb01fa003409f8086801b039c6b180cd058a12945488b1f16e6006c17b811e8013000c00480110af6004c06880e301f601ec05b83db0b9e136c73781eb09a6136437180fd019a005c099861f0e9a337c17b8181090204b4057800d18f203dc0264017800603ec066850905fe319c0d240138006004400480e301f6033426c80130a1232940c783cb0b920052009c0030012004403d80e303ca03ec07e80cd01a217240098133002a187c1648bd101d9004e07d84d309b240740c88c2708aa145c150820e8023002407180fb03e206ea004c0e30012000c07d80e88013002407d84db09a6136430f806f02a2158c00880051996005c0c040098006002407d80fd00262ec4099800301f6004c0668f8118f2187c0f9801785ee04b2009c0fb002615ec6af81c68027000c00480fb01fa03ec2b9857b074604ca004c003019a03ec0048156801f000c42588d880130b340744007828e06ac1724003804e008c009800300da0424083808f001e001c004806f0176019473a838700410026009800300da0424083808f001e002400380d5021a016402280f11852005c1aa82df062613fa00bc06d020e0024084800f021a016400380d5008a30a45b785490a2a145c06b80130192) (q (ReplayFast.packedGroup 2 0xc05a80d1000a00340058007002e004c00a809d017a00fc0bd85b10d06000434685f71289005600980d1000a02d400b800d001e00540518ecd13250056001800d016a00140688a55096a0054007817b156a1a44388801900e601c453e4019800603442bd80d50031004e001800d016a00140688a55096a) (ReplayFast.packedGroup 1 0x12034400280b5001e0034000812500062952000cafb01a2002c00280b5000e004400b82f700010046004800f0007045c08080108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23025 : (runProg 6 (evenMask 217) (s23025,get4 s23025 0) p23025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h16 h39 h40 h46 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s23025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),Z5606,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z1967,(R Z2995 u124 124)⟩,⟨⟨(R u84 Z183 84),Z4769,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1307,(R (R Z6749 u16 16) u80 80),Z1307,Z1307⟩,Z2222,Z3375⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5211,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1469 29),(R (R Z7198 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u128 Z2467 128),Z3688⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z5445,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1737,Z7534,Z1737,Z1737⟩,(R u113 Z2713 113),Z4008⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1111 24),Z5658,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2083,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u14 Z256 14),Z4807,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1349,(R (R Z6858 u40 40) u104 104),Z1349,Z1349⟩,Z2242,Z3467⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5237,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1505 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2517 113),Z3735⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1811,(R (R Z7769 u40 40) u104 104),Z1811,Z1811⟩,(R u120 Z2762 120),Z4235⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4535,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1161,Z5710,Z1161,Z1161⟩,Z2156,(R u128 Z3195 128)⟩,⟨⟨Z296,Z4832,Z296,Z296⟩,⟨Z1384,(R (R Z6941 u16 16) u80 80),Z1384,Z1384⟩,Z2270,Z3563⟩,⟨⟨(R u12 Z521 12),Z5262,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2555 113),Z3794⟩,⟨⟨Z934,Z5526,Z934,Z934⟩,Z1838,(R u120 Z2817 120),Z4345⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1215 24),Z5769,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2189,Z3319⟩,⟨⟨Z334,Z4861,Z334,Z334⟩,⟨Z1413,(R (R Z7071 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2356 109),Z3618⟩,⟨⟨(R u12 Z569 12),Z5419,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u128 Z1645 128),(R (R Z7458 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2614 113),Z3875⟩,⟨⟨(R u84 Z1018 84),Z5566,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R Z1869 u104 104),(R u113 Z2939 113),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z5619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1972 u104 104),(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u1 Z195 1),Z4773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z6782 u16 16) u80 80),Z1327,Z1327⟩,Z2229,Z3434⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5216,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),Z7241,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2505 49),Z3704⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5454,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1755,(R (R Z7610 u40 40) u104 104),Z1755,Z1755⟩,(R u113 Z2726 113),Z4031⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4515,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5666,Z1140,Z1140⟩,(R u109 Z2110 109),(R u60 Z3060 60)⟩,⟨⟨(R u14 Z265 14),Z4814,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1355,(R (R Z6902 u16 16) u80 80),Z1355,Z1355⟩,(R u12 Z2249 12),Z3495⟩,⟨⟨Z495,Z5242,Z495,Z495⟩,⟨(R u29 Z1509 29),(R (R Z7370 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2525 49),Z3756⟩,⟨⟨Z883,Z5497,Z883,Z883⟩,⟨Z1815,(R (R Z7797 u40 40) u104 104),Z1815,Z1815⟩,(R u120 Z2771 120),Z4314⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4548,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,Z5718,Z1191,Z1191⟩,Z2164,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z300,Z4839,Z300,Z300⟩,⟨Z1393,Z6956,Z1393,Z1393⟩,(R (R Z2292 u76 76) u124 124),Z3574⟩,⟨⟨Z554,Z5271,Z554,Z554⟩,⟨(R u29 Z1567 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨(R Z958 u20 20),Z5533,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1846,(R u128 (R u120 Z2868 120) 128),Z4351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z5781,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,Z2203,Z3327⟩,⟨⟨(R Z348 u103 103),Z4869,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u60 Z1420 60),(R (R Z7078 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2361 109),Z3633⟩,⟨⟨(R u12 Z579 12),Z5426,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2626,Z3880⟩,⟨⟨(R u84 Z1025 84),Z5579,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u45 (R u39 Z1886 39) 45),(R u60 Z2957 60),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z5636,Z1091,Z1091⟩,(R Z1976 u104 104),(R u60 Z3007 60)⟩,⟨⟨(R u65 Z226 65),Z4779,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R (R Z6786 u16 16) u80 80),Z1333,Z1333⟩,Z2234,Z3454⟩,⟨⟨(R u1 Z421 1),Z5223,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1490 93),Z7274,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5459,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1761,Z7716,Z1761,Z1761⟩,Z2743,Z4205⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4526,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z5674,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2122 109),(R u60 Z3068 60)⟩,⟨⟨Z277,Z4820,Z277,Z277⟩,⟨Z1359,(R (R Z6932 u16 16) u80 80),Z1359,Z1359⟩,(R u12 Z2255 12),Z3521⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5249,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1530 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨(R Z907 u20 20),Z5512,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1821,(R (R Z7808 u40 40) u104 104),Z1821,Z1821⟩,(R u120 Z2776 120),Z4324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),Z5732,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2178,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u39 Z310 39),Z4844,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1404,Z7004,Z1404,Z1404⟩,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z3591⟩,⟨⟨Z558,Z5280,Z558,Z558⟩,⟨(R u93 Z1581 93),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2589 49),Z3859⟩,⟨⟨(R u84 Z968 84),Z5540,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1854,(R u49 Z2895 49),Z4369⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4667,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1278,Z5805,Z1278,Z1278⟩,(R Z2211 u47 47),Z3335⟩,⟨⟨(R Z352 u103 103),Z4883,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z7147 u40 40) u104 104),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u109 Z2412 109),Z3644⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5433,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2660 120),Z3884⟩,⟨⟨(R u84 Z1035 84),Z5592,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1924,Z2965,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4486,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1099 24),Z5653,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R (R (R u39 Z1999 39) u40 40) u47 47),Z3045⟩,⟨⟨(R u65 Z239 65),Z4801,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,(R (R Z6840 u40 40) u104 104),Z1345,Z1345⟩,Z2238,Z3460⟩,⟨⟨(R u65 Z447 65),Z5230,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2513 113),Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1770 39),(R (R Z7743 u40 40) u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2756 u56 56),Z4212⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4530,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z5693,Z1148,Z1148⟩,Z2144,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z289,Z4827,Z289,Z289⟩,⟨Z1376,(R (R Z6937 u16 16) u80 80),Z1376,Z1376⟩,(R u12 Z2260 12),Z3547⟩,⟨⟨(R u12 Z516 12),Z5256,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1553,(R (R Z7416 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2550 113),Z3769⟩,⟨⟨(R u84 Z923 84),Z5519,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1828,Z2787,Z4332⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4584,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z5741,Z1200,Z1200⟩,Z2185,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z328,Z4852,Z328,Z328⟩,⟨Z1409,(R (R Z7053 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2318 109),Z3613⟩,⟨⟨(R Z562 u76 76),Z5298,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2604 113),Z3866⟩,⟨⟨Z979,Z5549,Z979,Z979⟩,Z1864,(R u113 Z2927 113),Z4377⟩⟩,⟨⟨⟨Z174,Z4686,Z174,Z174⟩,⟨(R u93 Z1292 93),Z5845,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2217,Z3351⟩,⟨⟨(R u24 Z359 24),Z4896,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u84 Z1444 84),(R (R Z7191 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z3675⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5438,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1723,(R (R Z7481 u16 16) u80 80),Z1723,Z1723⟩,(R u84 Z2670 84),Z3990⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5599,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R (R Z1948 u40 40) u46 46),Z2990,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4446,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z5610,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1968,(R Z2996 u124 124)⟩,⟨⟨(R u84 Z186 84),Z4770,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1321,(R (R Z6764 u16 16) u80 80),Z1321,Z1321⟩,Z2223,Z3395⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5212,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1473 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u128 Z2473 128),Z3699⟩,⟨⟨Z724,Z5448,Z724,Z724⟩,⟨Z1749,Z7590,Z1749,Z1749⟩,(R u113 Z2714 113),Z4012⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5661,Z1114,Z1114⟩,(R u45 Z2084 45),(R u60 Z3054 60)⟩,⟨⟨(R u14 Z261 14),Z4808,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1352,(R (R Z6886 u16 16) u80 80),Z1352,Z1352⟩,(R u60 Z2245 60),Z3488⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5238,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7304 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2518 113),Z3737⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z7770 u40 40) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2764 120),Z4236⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,Z5711,Z1174,Z1174⟩,(R Z2157 u46 46),(R u128 Z3196 128)⟩,⟨⟨(R Z297 u78 78),Z4833,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1385,(R (R Z6943 u16 16) u80 80),Z1385,Z1385⟩,Z2273,Z3564⟩,⟨⟨(R u12 Z522 12),Z5263,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2556 113),Z3795⟩,⟨⟨Z936,Z5527,Z936,Z936⟩,(R Z1840 u40 40),(R u120 Z2820 120),Z4346⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5772,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,Z2197,Z3320⟩,⟨⟨Z340,Z4862,Z340,Z340⟩,⟨(R u12 Z1416 12),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2357 109),Z3619⟩,⟨⟨(R u12 Z573 12),Z5420,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7459 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2615 113),Z3876⟩,⟨⟨(R u84 Z1019 84),Z5567,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R Z1870 u104 104),(R Z2942 u125 125),Z4401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z5620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1973 u104 104),(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u1 Z201 1),Z4774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1328,(R (R Z6783 u16 16) u80 80),Z1328,Z1328⟩,Z2230,Z3437⟩,⟨⟨Z406,Z5217,Z406,Z406⟩,⟨(R u93 Z1485 93),Z7243,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3706⟩,⟨⟨Z767,Z5455,Z767,Z767⟩,⟨Z1756,Z7615,Z1756,Z1756⟩,(R Z2731 u125 125),Z4194⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4516,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z5667,Z1141,Z1141⟩,(R u109 Z2115 109),(R u60 Z3062 60)⟩,⟨⟨(R u14 Z267 14),Z4815,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1356,Z6907,Z1356,Z1356⟩,(R u60 Z2250 60),Z3498⟩,⟨⟨Z505,Z5245,Z505,Z505⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7400 u16 16) u80 80),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2526 49),Z3758⟩,⟨⟨(R Z904 u20 20),Z5501,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z7798 u40 40) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2773 120),Z4318⟩⟩,⟨⟨⟨Z88,Z4556,Z88,Z88⟩,⟨Z1193,Z5719,Z1193,Z1193⟩,Z2174,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u39 Z307 39),Z4840,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1394,(R (R Z6984 u40 40) u104 104),Z1394,Z1394⟩,(R (R Z2293 u76 76) u124 124),Z3575⟩,⟨⟨Z555,Z5272,Z555,Z555⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7440 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2579 49),Z3830⟩,⟨⟨(R Z959 u20 20),Z5535,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1848,(R u128 (R u120 Z2871 120) 128),Z4352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z5797,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,Z2205,Z3331⟩,⟨⟨(R Z349 u103 103),Z4870,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z7120 u40 40) u104 104),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u109 Z2363 109),Z3635⟩,⟨⟨(R u12 Z580 12),Z5429,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2628,Z3881⟩,⟨⟨(R u84 Z1029 84),Z5587,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u109 Z1905 109),(R u60 Z2958 60),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4476,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z5638,Z1095,Z1095⟩,(R u39 Z1993 39),(R u60 Z3009 60)⟩,⟨⟨(R u65 Z227 65),Z4782,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,(R (R Z6787 u16 16) u80 80),Z1335,Z1335⟩,Z2235,Z3455⟩,⟨⟨(R u65 Z434 65),Z5224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),Z7276,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3715⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5462,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1762,(R (R Z7733 u40 40) u104 104),Z1762,Z1762⟩,Z2751,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5675,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2128 109),(R u60 Z3072 60)⟩,⟨⟨Z283,Z4821,Z283,Z283⟩,⟨Z1360,(R (R Z6933 u16 16) u80 80),Z1360,Z1360⟩,(R u60 Z2256 60),Z3540⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5251,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R u84 Z920 84),Z5514,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1822,Z2779,Z4326⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),Z5733,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2182,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u39 Z315 39),Z4847,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1406,(R (R Z7009 u40 40) u104 104),Z1406,Z1406⟩,(R u109 Z2313 109),Z3593⟩,⟨⟨(R Z559 u76 76),Z5283,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2591 49),Z3860⟩,⟨⟨(R u84 Z969 84),Z5544,(R u84 Z969 84),(R u84 Z969 84)⟩,Z1858,(R u49 Z2901 49),Z4370⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4668,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1281 93),Z5809,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2212 u47 47),Z3337⟩,⟨⟨Z353,Z4887,Z353,Z353⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z7173 u16 16) u80 80),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u109 Z2421 109),Z3652⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5434,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7471 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 (R u84 Z2661 84) 120),Z3885⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z5593,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z1934,Z2978,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4490,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5654,Z1105,Z1105⟩,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z244 u77 77),Z4802,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1346,(R (R Z6848 u40 40) u104 104),Z1346,Z1346⟩,Z2239,Z3462⟩,⟨⟨(R Z455 u77 77),Z5233,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1502 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2514 113),Z3721⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5471,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1783 39),(R (R Z7745 u40 40) u104 104),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R Z2757 u56 56),Z4215⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),Z5696,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2145,Z3158⟩,⟨⟨Z292,Z4828,Z292,Z292⟩,⟨Z1380,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1380,Z1380⟩,(R u60 (R u12 Z2261 12) 60),Z3550⟩,⟨⟨(R u12 Z517 12),Z5258,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1554 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2551 113),Z3771⟩,⟨⟨(R u84 Z924 84),Z5521,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1832,(R u63 (R u39 Z2801 39) 63),Z4334⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4594,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1203 24),Z5745,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2186,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z329,Z4853,Z329,Z329⟩,⟨Z1410,(R (R Z7060 u40 40) u104 104),Z1410,Z1410⟩,(R u109 Z2319 109),Z3614⟩,⟨⟨(R Z563 u76 76),Z5301,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,(R (R Z7454 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2605 113),Z3868⟩,⟨⟨Z980,Z5553,Z980,Z980⟩,(R Z1865 u104 104),(R u113 Z2928 113),Z4378⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4687,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1293 93),Z5855,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2219,Z3352⟩,⟨⟨(R u24 Z365 24),Z5208,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u84 Z1450 84),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3680⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5441,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1733,(R (R Z7484 u16 16) u80 80),Z1733,Z1733⟩,(R u120 (R u84 Z2673 84) 120),Z3994⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5601,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z1956,Z2991,Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4447,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,Z5612,Z1065,Z1065⟩,Z1969,(R Z2998 u124 124)⟩,⟨⟨(R Z189 u76 76),Z4771,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1322,(R (R Z6771 u40 40) u104 104),Z1322,Z1322⟩,Z2224,Z3432⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5213,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1477 29),Z7210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2483 u80 80) u104 104),Z3701⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5449,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1751,(R (R Z7605 u40 40) u104 104),Z1751,Z1751⟩,(R u113 Z2719 113),Z4024⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,Z5663,Z1131,Z1131⟩,(R u45 Z2096 45),(R u60 Z3055 60)⟩,⟨⟨(R u14 Z262 14),Z4811,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1353,Z6890,Z1353,Z1353⟩,(R u12 Z2246 12),Z3489⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z5240,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1507 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2519 113),Z3739⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5489,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z7771 u40 40) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2768,Z4246⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,Z5712,Z1186,Z1186⟩,(R Z2158 u46 46),Z3202⟩,⟨⟨(R Z298 u78 78),Z4836,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1388,Z6948,Z1388,Z1388⟩,Z2279,Z3566⟩,⟨⟨Z550,Z5266,Z550,Z550⟩,⟨(R u29 Z1565 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2557 113),Z3810⟩,⟨⟨Z954,Z5530,Z954,Z954⟩,Z1842,(R (R Z2839 u103 103) u127 127),Z4349⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4604,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z5774,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,Z2198,Z3323⟩,⟨⟨Z343,Z4863,Z343,Z343⟩,⟨(R u60 Z1417 60),(R (R Z7075 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2358 109),Z3620⟩,⟨⟨(R u12 Z574 12),Z5421,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1659,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1659,Z1659⟩,(R u113 Z2616 113),Z3878⟩,⟨⟨(R u84 Z1023 84),Z5572,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1871,Z2946,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z5623,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1974 u104 104),(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z218 u13 13),Z4775,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1329,(R (R Z6784 u16 16) u80 80),Z1329,Z1329⟩,Z2232,Z3451⟩,⟨⟨(R u1 Z408 1),Z5220,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z7245,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3707⟩,⟨⟨Z768,Z5457,Z768,Z768⟩,⟨Z1759,Z7698,Z1759,Z1759⟩,Z2734,Z4198⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5670,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2116 109),(R u60 Z3066 60)⟩,⟨⟨Z270,Z4816,Z270,Z270⟩,⟨Z1357,(R (R Z6917 u16 16) u80 80),Z1357,Z1357⟩,(R u60 (R u12 Z2252 12) 60),Z3500⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5247,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2527 49),Z3759⟩,⟨⟨(R Z905 u20 20),Z5509,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1818,(R (R Z7801 u40 40) u104 104),Z1818,Z1818⟩,(R u120 Z2774 120),Z4320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4561,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1194,Z5720,Z1194,Z1194⟩,Z2176,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z308,Z4842,Z308,Z308⟩,⟨Z1396,Z6987,Z1396,Z1396⟩,(R (R Z2294 u76 76) u124 124),Z3578⟩,⟨⟨Z556,Z5275,Z556,Z556⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7441 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2586 49),Z3854⟩,⟨⟨(R Z960 u20 20),Z5536,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1852,(R u128 (R u120 Z2877 120) 128),Z4362⟩⟩,⟨⟨⟨Z141,Z4656,Z141,Z141⟩,⟨Z1254,Z5800,Z1254,Z1254⟩,Z2209,Z3332⟩,⟨⟨(R Z350 u103 103),Z4871,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u12 Z1425 12),(R (R Z7137 u40 40) u104 104),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R Z2381 u78 78),Z3639⟩,⟨⟨(R u12 Z581 12),Z5431,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z2642 60),Z3882⟩,⟨⟨(R u84 Z1030 84),Z5588,(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u109 Z1906 109),(R u60 Z2959 60),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1096 24),Z5641,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u39 Z1996 39),(R u63 Z3018 63)⟩,⟨⟨(R u65 Z232 65),Z4799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,(R (R Z6790 u16 16) u80 80),Z1336,Z1336⟩,Z2236,Z3456⟩,⟨⟨(R u65 Z440 65),Z5228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7284,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2511 113),Z3716⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5464,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1763,(R (R Z7741 u40 40) u104 104),Z1763,Z1763⟩,Z2752,Z4210⟩⟩,⟨⟨⟨Z61,Z4528,Z61,Z61⟩,⟨Z1146,Z5678,Z1146,Z1146⟩,Z2133,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z285,Z4824,Z285,Z285⟩,⟨Z1368,(R (R Z6935 u16 16) u80 80),Z1368,Z1368⟩,(R u60 (R u12 Z2258 12) 60),Z3545⟩,⟨⟨Z512,Z5252,Z512,Z512⟩,⟨(R u93 Z1533 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2531 49),Z3764⟩,⟨⟨(R u84 Z921 84),Z5515,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1826,Z2780,Z4328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z5736,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2183,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u39 Z318 39),Z4849,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1407,(R (R Z7011 u40 40) u104 104),Z1407,Z1407⟩,(R u109 Z2314 109),Z3595⟩,⟨⟨(R Z560 u76 76),Z5293,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2602 113),Z3861⟩,⟨⟨(R u84 Z970 84),Z5545,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1859,(R u49 Z2907 49),Z4373⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4675,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1286 93),Z5838,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2214 u47 47),Z3339⟩,⟨⟨Z354,Z4889,Z354,Z354⟩,⟨Z1440,(R (R Z7188 u16 16) u80 80),Z1440,Z1440⟩,Z2435,Z3656⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5436,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7476 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u84 Z2664 84),Z3886⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5596,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z1943,Z2979,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),Z5656,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z247,Z4803,Z247,Z247⟩,⟨Z1347,(R (R Z6856 u40 40) u104 104),Z1347,Z1347⟩,Z2240,Z3463⟩,⟨⟨Z459,Z5235,Z459,Z459⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2515 113),Z3722⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z7750,Z1789,Z1789⟩,(R Z2758 u56 56),Z4216⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4532,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z5700,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2151,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R Z294 u78 78),Z4829,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1382,(R (R Z6939 u16 16) u80 80),Z1382,Z1382⟩,(R u60 (R u12 Z2262 12) 60),Z3559⟩,⟨⟨(R u12 Z518 12),Z5259,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1555 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z3773⟩,⟨⟨Z926,Z5522,Z926,Z926⟩,Z1833,(R u63 (R u39 Z2804 39) 63),Z4336⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1204 24),Z5754,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2187,Z3317⟩,⟨⟨Z331,Z4854,Z331,Z331⟩,⟨Z1411,(R (R Z7068 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2322 109),Z3615⟩,⟨⟨(R u12 Z567 12),Z5305,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2612 113),Z3873⟩,⟨⟨Z988,Z5554,Z988,Z988⟩,(R Z1866 u104 104),(R u113 Z2933 113),Z4380⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4702,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1299 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2220,Z3357⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5209,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z7195 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3682⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5443,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1735,(R (R Z7486 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2682 49),Z3998⟩,⟨⟨Z1042,Z5602,Z1042,Z1042⟩,Z1957,(R Z2993 u124 124),Z4441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4450,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z5615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1971 u104 104),Z2999⟩,⟨⟨Z194,Z4772,Z194,Z194⟩,⟨Z1323,(R (R Z6779 u16 16) u80 80),Z1323,Z1323⟩,Z2225,Z3433⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5215,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7220,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2491 49),Z3703⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5452,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1753,(R (R Z7607 u40 40) u104 104),Z1753,Z1753⟩,(R u113 Z2720 113),Z4025⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,Z5665,Z1138,Z1138⟩,Z2107,(R u60 Z3056 60)⟩,⟨⟨Z263,Z4813,Z263,Z263⟩,⟨Z1354,Z6895,Z1354,Z1354⟩,(R u60 Z2248 60),Z3491⟩,⟨⟨(R u14 Z478 14),Z5241,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7345 u40 40) u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2521 113),Z3741⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z7776,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2770,Z4248⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,Z5715,Z1190,Z1190⟩,(R Z2159 u46 46),(R Z3209 u125 125)⟩,⟨⟨(R Z299 u78 78),Z4838,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1391,Z6950,Z1391,Z1391⟩,(R (R Z2291 u76 76) u124 124),Z3572⟩,⟨⟨Z551,Z5270,Z551,Z551⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7438 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2558 113),Z3813⟩,⟨⟨(R Z957 u20 20),Z5532,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1843 u40 40),(R u120 Z2867 120),Z4350⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u24 Z1225 24) u56 56),Z5777,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,Z2199,Z3325⟩,⟨⟨Z347,Z4866,Z347,Z347⟩,⟨(R u12 Z1419 12),(R (R Z7077 u16 16) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2360 109),Z3632⟩,⟨⟨(R u12 Z575 12),Z5425,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2617 113),Z3879⟩,⟨⟨(R u84 Z1024 84),Z5575,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u45 (R u39 Z1873 39) 45),(R u60 Z2947 60),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z5633,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1975,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u65 Z221 65),Z4777,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z1330,Z1330⟩,Z2233,Z3452⟩,⟨⟨(R u1 Z414 1),Z5222,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1489 93),(R (R Z7265 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5458,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1760,(R (R Z7705 u40 40) u104 104),Z1760,Z1760⟩,Z2742,Z4202⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4520,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z5673,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2121 109),(R u60 Z3067 60)⟩,⟨⟨Z276,Z4817,Z276,Z276⟩,⟨Z1358,(R (R Z6924 u40 40) u104 104),Z1358,Z1358⟩,(R u60 Z2254 60),Z3505⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5248,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2528 49),Z3761⟩,⟨⟨(R Z906 u20 20),Z5510,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1820,(R (R Z7805 u40 40) u104 104),Z1820,Z1820⟩,(R u120 Z2775 120),Z4322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4564,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),Z5723,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2177,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u39 Z309 39),Z4843,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1401,(R (R Z7001 u40 40) u104 104),Z1401,Z1401⟩,(R u45 Z2306 45),Z3589⟩,⟨⟨Z557,Z5279,Z557,Z557⟩,⟨(R u93 Z1580 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2588 49),Z3858⟩,⟨⟨(R u84 Z967 84),Z5537,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1853,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4364⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4666,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1255 29),Z5802,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2210 u47 47),Z3333⟩,⟨⟨(R Z351 u103 103),Z4874,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1426 60),(R (R Z7145 u40 40) u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2409 109),Z3642⟩,⟨⟨(R u12 Z585 12),Z5432,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2651 u20 20) u56 56),Z3883⟩,⟨⟨(R u84 Z1031 84),Z5589,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R Z1920 u103 103),(R u60 Z2962 60),Z4425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4480,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1098 24),Z5645,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R (R (R u39 Z1998 39) u40 40) u47 47),Z3041⟩,⟨⟨(R u65 Z233 65),Z4800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1344,(R (R Z6831 u40 40) u104 104),Z1344,Z1344⟩,Z2237,Z3458⟩,⟨⟨(R u65 Z446 65),Z5229,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z7293 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2512 113),Z3718⟩,⟨⟨(R Z776 u77 77),Z5466,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1765,(R (R Z7742 u40 40) u104 104),Z1765,Z1765⟩,Z2754,Z4211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4529,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z5688,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2136,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z286,Z4826,Z286,Z286⟩,⟨Z1370,(R (R Z6936 u16 16) u80 80),Z1370,Z1370⟩,(R u60 Z2259 60),Z3546⟩,⟨⟨(R u12 Z513 12),Z5253,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1535 93),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨(R u84 Z922 84),Z5516,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1827,Z2785,Z4330⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4582,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z5738,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2184,(R u128 Z3306 128)⟩,⟨⟨(R u39 Z320 39),Z4850,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1408,(R (R Z7038 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2315 109),Z3596⟩,⟨⟨(R Z561 u76 76),Z5296,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2603 113),Z3864⟩,⟨⟨(R u84 Z971 84),Z5546,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1860,(R u113 Z2921 113),Z4374⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4676,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1287 93),Z5841,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2215 u47 47),Z3341⟩,⟨⟨(R u24 Z356 24),Z4892,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u84 Z1441 84),(R (R Z7189 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3672⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5437,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1712,(R (R Z7480 u16 16) u80 80),Z1712,Z1712⟩,(R u120 (R u84 Z2667 84) 120),Z3938⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5598,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R (R Z1946 u40 40) u46 46),Z2989,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),Z5657,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R u39 Z2003 39) u47 47),(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u14 Z255 14),Z4806,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1348,(R (R Z6857 u40 40) u104 104),Z1348,Z1348⟩,Z2241,Z3465⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5236,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1504 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2516 113),Z3733⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5475,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z7752,Z1799,Z1799⟩,(R Z2760 u56 56),Z4226⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),Z5708,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2152,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R Z295 u78 78),Z4831,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R (R Z6940 u16 16) u80 80),Z1383,Z1383⟩,Z2269,Z3561⟩,⟨⟨(R u12 Z519 12),Z5261,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1556 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2554 113),Z3774⟩,⟨⟨Z927,Z5523,Z927,Z927⟩,Z1834,(R u63 (R u39 Z2807 39) 63),Z4342⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1209 24),Z5756,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2188,Z3318⟩,⟨⟨Z332,Z4857,Z332,Z332⟩,⟨Z1412,(R (R Z7069 u16 16) u80 80),Z1412,Z1412⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3616⟩,⟨⟨(R u12 Z568 12),Z5418,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u128 Z1639 128),(R (R Z7456 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2613 113),Z3874⟩,⟨⟨(R u84 Z1017 84),Z5557,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1867 u104 104),(R u113 Z2934 113),Z4384⟩⟩,⟨⟨⟨Z180,Z4704,Z180,Z180⟩,⟨Z1304,(R (R Z6723 u40 40) u104 104),Z1304,Z1304⟩,Z2221,Z3370⟩,⟨⟨Z380,Z5210,Z380,Z380⟩,⟨(R u29 Z1468 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3684⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5444,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1736,Z7517,Z1736,Z1736⟩,(R u113 Z2708 113),Z4006⟩,⟨⟨(R u29 Z1044 29),Z5603,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1960,(R Z2994 u124 124),Z4442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23025 ok23025)
