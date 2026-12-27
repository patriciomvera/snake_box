import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212584583192) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 9298077831044803428376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 882790748243132424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79790579942186610048679940) (lf 963877534184423468) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 138549069316126) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 828747553654112278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 118758262374436) (lf 974903) (lf 974903))) (node (node (lf 9346855575561) (lf 963886874261880899) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 864785690750533676) (lf 134702859460757) (lf 134702859460757)) (node (lf 761939) (lf 972885282054144068) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449))) (node (node (lf 711652314142883974) (lf 9298077826646756917264) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 7896125296833490157620) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (node (lf 3391829) (lf 9002902928456405270596) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1134996726496591896) (lf 1335443) (lf 1335443)) (node (lf 126455045701766) (lf 10603528222) (lf 126455045701766) (lf 126455045701766)) (node (lf 127557845958852) (lf 1130494775330652172) (lf 127557845958852) (lf 127557845958852)) (node (lf 1067481769849749676) (lf 1107966880113098772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 11677319208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 14496784472) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597305) (lf 12348686392) (lf 7852597305) (lf 7852597305))) (node (node (lf 1204243) (lf 7895891089861657165840) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 117659287601196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 127553751547984) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 9076689887159191650340) (lf 3490077) (lf 3490077))) (node (node (lf 48932092846089) (lf 783709901133512728) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091053) (lf 954875276826345526) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 9076626821371245559816) (lf 7047258149) (lf 7047258149)) (node (lf 3440993) (lf 1098997064119550032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 94568939094056) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713566560397) (lf 698140415144149006) (lf 112713566560397) (lf 112713566560397)) (node (lf 909417) (lf 7231862349700968775702) (lf 909417) (lf 909417))) (node (node (lf 112709673787531) (lf 12885450816) (lf 112709673787531) (lf 112709673787531)) (node (lf 335889) (lf 138546787041320) (lf 335889) (lf 335889)) (node (lf 135804653068487) (lf 891802896575283236) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 118760544075846) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704458261) (lf 9664004112) (lf 5704458261) (lf 5704458261)) (node (lf 3825639449) (lf 1008901980485500974) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 1130534363923857512) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 972868784883367974) (lf 3375413) (lf 3375413))) (node (node (lf 972878684850667656) (lf 7822194189957278826520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845)) (node (lf 3375485) (lf 8781713156148537688168) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617434119) (lf 123156241842216) (lf 2617434119) (lf 2617434119)) (node (lf 3020251149) (lf 954849988058726430) (lf 3020251149) (lf 3020251149)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 9002902903167637831702) (lf 7852433461) (lf 7852433461))) (node (node (lf 9961448974183116652550) (lf 1135019267223158860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1135024762163740712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 1130533259983028262) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304157438144) (lf 17181638744) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7822230218758660702340) (lf 810727101388193808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 8265096203806836424750) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 78074452492296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 1062950674377605176) (lf 3547567) (lf 3547567))) (node (node (lf 855771350710796430) (lf 9297969744653746339864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 130851414065166) (lf 16040911015) (lf 16040911015)) (lf 107212047712272)))) (node (node (node (node (lf 1106053) (lf 783715955561054232) (lf 1106053) (lf 1106053)) (node (lf 810742502000967812) (lf 138548666662936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777927) (lf 1044920334828765192) (lf 15503777927) (lf 15503777927)) (node (lf 8389500973) (lf 127553281785876) (lf 8389500973) (lf 8389500973))) (node (node (lf 9740061028098951421958) (lf 810743601377476654) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 61026049810471) (lf 783720896249823272) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307415701) (lf 1044920335768289302) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805928259798) (lf 135250937036836) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 44531361898505) (lf 1008923977362178134) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 963864884029079596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 1098986071620747332) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 9002758795676143108132) (lf 3244301) (lf 3244301))) (node (node (lf 963857191877664902) (lf 138548129792016) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389140541) (lf 123157382692916) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 8707601867903835865096) (lf 1876131) (lf 1876131)) (node (lf 3408215) (lf 8707836088069808390212) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 783715955963707422) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1134993975837786142) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845958792) (lf 891797947766325260) (lf 127557845958792) (lf 127557845958792)) (node (lf 1957999) (lf 1153055654958497812) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 105557411676195) (lf 13624270987) (lf 13624270987)) (node (lf 385065) (lf 98959670804520) (lf 385065) (lf 385065)) (node (lf 103367511432038939215151174) (lf 15838961772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862825528) (lf 130854232637496) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12013707411) (lf 711647909585862672) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 9298113870836938735660) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 130852286480464) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 9003056033251550101540) (lf 3440927) (lf 3440927))) (node (node (lf 101715094462613) (lf 918817891967893528) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592287) (lf 14227767350) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1153049057083326472) (lf 7852564549) (lf 7852564549)) (node (lf 3162467) (lf 1099005860212703312) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 98966985670696) (lf 11074183301) (lf 11074183301)) (node (lf 7046766601) (lf 9297942726354516951070) (lf 7046766601) (lf 7046766601)) (node (lf 130305886822541) (lf 828747553117241358) (lf 130305886822541) (lf 130305886822541)) (node (lf 893009) (lf 9076536757075279380502) (lf 893009) (lf 893009))) (node (node (lf 112711552868493) (lf 963875879145439267) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 13690830888) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1130531060825522212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 14496235600) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5704687637) (lf 6641602564839673528336) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703129) (lf 7822284274044454305838) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 140754334580840) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 8707836071577133973542) (lf 3359031) (lf 3359031))) (node (node (lf 1269899) (lf 7084333434206809341976) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 7896161332227578953792) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 7969876222341210996748) (lf 7986864231) (lf 7986864231)) (node (lf 3506557) (lf 1153056760107286632) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 7527136360068471586846) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 85222083919892) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 140747555340310) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87420906365063) (lf 14227767363) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025331) (lf 7084333445201925619756) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509781) (lf 1130537658029604902) (lf 123709622509781) (lf 123709622509781)) (node (lf 3219847) (lf 135255500439656) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 9297969740255699828752) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056381) (lf 864790088797044788) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 666607517010395144) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260741) (lf 9002983986652628320312) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140077751713934) (lf 963853888912801816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 8265105231896812109908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 6125057700878335901710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89619861782544)))) (node (node (node (node (lf 1597573) (lf 918841536568459288) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 1130534357481406472) (lf 13356277897) (lf 13356277897)) (node (lf 139104127639725) (lf 135249863294996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268778631) (lf 918829992434565166) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 918828887084204072) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 16845684774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577773782) (lf 118758396592166) (lf 16577773782) (lf 16577773782))) (node (node (lf 5435957261) (lf 6346364587667236257808) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 1044943975603830854) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 8560118002699601379364) (lf 3195157) (lf 3195157))) (node (node (lf 31337759301653) (lf 6420178589958019465240) (lf 31337759301653) (lf 31337759301653)) (node (lf 499757) (lf 9298122882434240004148) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 747672310303211528) (lf 1892515) (lf 1892515)) (node (lf 3277145) (lf 1107994367903793222) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409392645) (lf 864780749256523806) (lf 1409392645) (lf 1409392645)) (node (lf 7046766631) (lf 7527046288075924013086) (lf 7046766631) (lf 7046766631)) (node (lf 1053954476615417994) (lf 1130531059214909452) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 10066984982) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020005387) (lf 1597494) (lf 3020005387) (lf 3020005387)) (node (lf 4362444841) (lf 954862082686615592) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748119) (lf 16375832692) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 13153992772) (lf 2072827) (lf 2072827))) (node (node (lf 14161436819) (lf 7822131135164449013776) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 7084360467899201519662) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 135250333057104) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 1153056755543883812) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007063) (lf 1008889885857480728) (lf 119309428007063) (lf 119309428007063)) (node (lf 516151) (lf 963886874261880886) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 78074720927756) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 1108016358136594512) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 112155286634531) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 98966650126366) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 1044920335231418382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 8560117995003019984918) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046280383705464964) (lf 13691543628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 14227767336) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 828753601303609382) (lf 1777753) (lf 1777753)) (node (lf 210014103650366) (lf 16375513168) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136283283) (lf 7822194185559232315408) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416614552) (lf 112161863598126) (lf 12416614552) (lf 12416614552)) (node (lf 6376054815) (lf 1099009161364930670) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 9003074048749571244070) (lf 3506491) (lf 3506491))) (node (node (lf 156136825651212) (lf 7895990173451506008088) (lf 156136825651212) (lf 156136825651212)) (node (lf 565315) (lf 9298122889031309770816) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1153051256375050252) (lf 7986798631) (lf 7986798631)) (node (lf 3408255) (lf 1153056760509939822) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208351879) (lf 94561624227875) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1130533258775068692) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980596) (lf 9076870023447705403414) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 810742494550982700) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 138001057972280) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 17181802604) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546404981246148614) (lf 954842291477331984) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 1008905279020384308) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 90169080578056) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211591) (lf 9003056044246666379320) (lf 3211591) (lf 3211591))) (node (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 13758931077) (lf 1130484879457419272) (lf 13758931077) (lf 13758931077)) (node (lf 860201) (lf 1071934784022380558) (lf 860201) (lf 860201)) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 954846689523949592) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 810734797835272222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143173) (lf 698140415009931276) (lf 15638143173) (lf 15638143173)) (node (lf 130307497500845) (lf 972858889278717972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268844169) (lf 1008901984982138926) (lf 10268844169) (lf 10268844169)) (node (lf 855780147877691534) (lf 1135001672419213352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 13288824902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815065) (lf 134151559610406) (lf 7986815065) (lf 7986815065))) (node (node (lf 79724123619464) (lf 7084234350616960499728) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508503) (lf 112161729380396) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 1098987171132375110) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846103) (lf 7526983234382605828120) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 963875879145439286) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 9076545756577952743432) (lf 1990851) (lf 1990851)) (node (lf 3490139) (lf 9076897071433748742214) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 6641611579735509680158) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162573) (lf 1130534357749841932) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976937) (lf 130851950936086) (lf 7449976937) (lf 7449976937))) (node (node (lf 5167489029) (lf 123156241842230) (lf 5167489029) (lf 5167489029)) (node (lf 532525) (lf 112155286749224) (lf 532525) (lf 532525)) (node (lf 119311441649815) (lf 2097307) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037532) (lf 134153572876356) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3556941843) (lf 810727101253877776) (lf 3556941843) (lf 3556941843)) (node (lf 3825655833) (lf 864786790262161454) (lf 3825655833) (lf 3825655833)) (node (lf 1024093) (lf 1130533263338471512) (lf 1024093) (lf 1024093)) (node (lf 3162407) (lf 8781478932684030279718) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 774702702415675416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1135024762163740726) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933)) (node (lf 3424633) (lf 8781713147352444665944) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764803079) (lf 116559171977256) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395921) (lf 698140415546802196) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 9076680872263355498518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 954875276826345539) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 963886874261880872) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 91269867634726) (lf 6510288983) (lf 6510288983)) (node (lf 17249042624) (lf 129756868477016) (lf 17249042624) (lf 17249042624))) (node (node (lf 117110136283269) (lf 7527055287578597376016) (lf 117110136283269) (lf 117110136283269)) (node (lf 499763) (lf 117659421818926) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 140753998405750) (lf 14967038111) (lf 14967038111)) (node (lf 3408193) (lf 1153056755678101542) (lf 3408193) (lf 3408193))) (node (node (lf 1288081174635470862) (lf 7084360455804573614104) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 138552156323916) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 91268994875406) (lf 15638257863) (lf 15638257863)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 918841537910636588) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 8265060166213724373022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 101166076067876) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 783713206245908618) (lf 15033983072) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 1071957876786708536) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 135256305746036) (lf 3383707) (lf 3383707))) (node (node (lf 118208171548823) (lf 7822284257551779889168) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 7896071253637961613364) (lf 1400987) (lf 1400987)) (node (lf 140752589652184) (lf 118756383326216) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490125) (lf 9076870042139403075640) (lf 3490125) (lf 3490125))) (node (node (lf 1466531) (lf 9298023787849274884120) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 747682759421771784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 1153056754067488782) (lf 15906726091) (lf 15906726091)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 90117) (lf 774702701744513048) (lf 90117) (lf 90117)) (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 85221278613512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 9739988966106397196292) (lf 1008900885470511148) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154436111) (lf 9298113863140357341214) (lf 3154436111) (lf 3154436111)) (node (lf 119311307530437) (lf 882790749182656534) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 127554355527716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973581) (lf 1008922877850550356) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 918828887084285996) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 1044942876092203076) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 7895918115861830975622) (lf 116557896908816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 9298077846437966217268) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 135249057988616) (lf 1925349) (lf 1925349)) (node (lf 3424597) (lf 9076689904751377694788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 89620801191966) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 954849988058611742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760544960648) (lf 828747552983023628) (lf 118760544960648) (lf 118760544960648)) (node (lf 1135037413930401964) (lf 140747421122580) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11476770955) (lf 1008905279020367907) (lf 11476770955) (lf 11476770955)) (node (lf 3154485289) (lf 963865983540641832) (lf 3154485289) (lf 3154485289)) (node (lf 48934106488855) (lf 16846094424) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852466233) (lf 118759604551736) (lf 7852466233) (lf 7852466233))) (node (node (lf 1543675923) (lf 9297843639466133225488) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 123156845821996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 138004279394384) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 8560262117887677497380) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028832560988180) (lf 810731499300388888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 963882476215304246) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 972852292208951304) (lf 7852630117) (lf 7852630117)) (node (lf 3490145) (lf 1108004263508508752) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 107213926793256) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 7822203200455068467230) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 10403037198) (lf 130305886871693) (lf 130305886871693)) (node (lf 909393) (lf 7969732112650693017622) (lf 909393) (lf 909393))) (node (node (lf 112711552835723) (lf 13087801408) (lf 112711552835723) (lf 112711552835723)) (node (lf 532497) (lf 12885426216) (lf 532497) (lf 532497)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653533) (lf 127556637229126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46732801155093) (lf 963849490866176016) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 1135002771930923054) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 1130537662458789992) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 1044926379995037734) (lf 3391797) (lf 3391797))) (node (node (lf 972878684850651272) (lf 7895981166252251250712) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 117660629778496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 134149814779916) (lf 1892455) (lf 1892455)) (node (lf 3391869) (lf 9076870068527682142312) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764917767) (lf 138549404860456) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 963857187447685150) (lf 3020201997) (lf 3020201997)) (node (lf 7718232147) (lf 828747553519894548) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 972859988790345750) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961448981879765196806) (lf 1135019264605519939) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93091568025198314593337364) (lf 1135030259721961512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385241) (lf 1071947981182058534) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 7084360451406527102992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 9298113871936450363438) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 6051171642093026263048) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178821) (lf 1071957873766563896) (lf 3178821) (lf 3178821))) (node (node (lf 999886538786652302) (lf 864774695634255896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565911115702338) (lf 123159664394326) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 134149948997646) (lf 16577781959) (lf 16577781959)) (lf 774708755769425936)))) (node (node (node (node (lf 1138821) (lf 810737553325326360) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049378) (lf 7896161310237346398232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 1130531058946473992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 129752305074196) (lf 7315497005) (lf 7315497005))) (node (node (lf 9740061028098951421956) (lf 95668450803758) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 61026049777679) (lf 810742494416699432) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 1098963531296833558) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577872102) (lf 17181212708) (lf 16577872102) (lf 16577872102))) (node (node (lf 5435957263) (lf 1135024762163740739) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1008900880973873196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1107993270875504708) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 9076545771971115532324) (lf 3244303) (lf 3244303))) (node (node (lf 963857191810515078) (lf 9298113855443775946768) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 138550545711156) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 9002749773083725561864) (lf 1925351) (lf 1925351)) (node (lf 3424599) (lf 9076770969544670511172) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 878297595452440606) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 6420241643651337650206) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557845942408) (lf 85221547048972) (lf 127557845942408) (lf 127557845942408)) (node (lf 909359) (lf 90170020102166) (lf 909359) (lf 909359))) (node (node (lf 13624500363) (lf 105564055535670) (lf 13624500363) (lf 13624500363)) (node (lf 4362461201) (lf 864790088797028392) (lf 4362461201) (lf 4362461201)) (node (lf 103366625961301253300994070) (lf 16846258284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 134152767569976) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14161191059) (lf 7084261372214724771856) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 8265105209906579554348) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321741) (lf 138004682096720) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 1153049058962374692) (lf 3490079) (lf 3490079))) (node (node (lf 119307280507029) (lf 10200875032) (lf 119307280507029) (lf 119307280507029)) (node (lf 532543) (lf 14362001462) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 9003074032256896827400) (lf 7852564517) (lf 7852564517)) (node (lf 3342691) (lf 1108013059601662032) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221666949) (lf 3624206371) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 810734797969588254) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097464516) (lf 882790748645785614) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 860241) (lf 8781397859094644441110) (lf 860241) (lf 860241))) (node (node (lf 112711552835717) (lf 963875879145463872) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 954875276826345512) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 1062939682415673380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652382) (lf 15570108496) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 83418980840614172431630340) (lf 7084324422609508073488) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 7896071250339426730030) (lf 105565532881048) (lf 105565532881048)) (node (lf 794719) (lf 1130534364192292972) (lf 794719) (lf 794719)) (node (lf 3424567) (lf 8707908129171172032550) (lf 3424567) (lf 3424567))) (node (node (lf 156134677839884) (lf 7527055291976643887128) (lf 156134677839884) (lf 156134677839884)) (node (lf 140750441922748) (lf 8265096213702441074752) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 972854491232206860) (lf 7449927751) (lf 7449927751)) (node (lf 3539325) (lf 9003083094431732973676) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208302727) (lf 878297596391964716) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 137998642053140) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 8560262110191096102934) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96216999387271) (lf 14228676692) (lf 96216999387271) (lf 96216999387271)) (node (lf 99517816152213) (lf 95669054717996) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 1107976778201088038) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 17181769832) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 864770297587744784) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 12080037940) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 82472499068936) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293509) (lf 9076770962947600744504) (lf 3293509) (lf 3293509))) (node (node (lf 303139) (lf 1008889885857595416) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 9298167937122211463254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 828740402130911246) (lf 1908841) (lf 1908841)) (lf 864780748316999696)))) (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 9298122867041077215256) (lf 1368103) (lf 1368103)) (node (lf 15638143175) (lf 698136016963354636) (lf 15638143175) (lf 15638143175)) (node (lf 130307900154029) (lf 17181081620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84122371432581) (lf 11678277678) (lf 84122371432581) (lf 84122371432581)) (node (lf 105015105872015) (lf 11543085096) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117540287063797563540) (lf 12349300792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 127554489745446) (lf 7986913385) (lf 7986913385))) (node (node (lf 5435957257) (lf 6420151563962208682000) (lf 5435957257) (lf 5435957257)) (node (lf 34638441930791) (lf 7822284272944942678060) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827027) (lf 1130531063107223622) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 8707691955289546227748) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 6641539518842936737816) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 9298167918430513791028) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 7969741112153366380552) (lf 1990891) (lf 1990891)) (node (lf 3359067) (lf 8560262136579375169606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 864777994370547742) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 94568603549726) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 1062934733606715404) (lf 1679437) (lf 1679437)) (node (lf 16040935598) (lf 118757322850326) (lf 16040935598) (lf 16040935598))) (node (node (lf 3020038157) (lf 116559171977270) (lf 3020038157) (lf 3020038157)) (node (lf 3020234769) (lf 1008905279020367912) (lf 3020234769) (lf 3020234769)) (node (lf 135804653084887) (lf 16846323828) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056435) (lf 127556503011396) (lf 2056435) (lf 2056435))) (node (node (lf 7748434236364146507923) (lf 9297870661063897497616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 98967723868206) (lf 35737953558553) (lf 35737953558553)) (node (lf 761941) (lf 138005219033168) (lf 761941) (lf 761941)) (node (lf 3227941) (lf 828753596270444582) (lf 3227941) (lf 3227941))) (node (node (lf 101715094446217) (lf 1134990677302902808) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 1008922871206674486) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 81373255860236) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 8707908156658962727000) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 112161125400616) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1071941932995690510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 9076626829067826954262) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891648401546) (lf 13690830915) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579221) (lf 14362001448) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 1130504672680280102) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720439936224313406) (lf 16509747280) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 99516071190661) (lf 9297933711458680799248) (lf 99516071190661) (lf 99516071190661)) (node (lf 12886417560) (lf 7822338317239982850094) (lf 12886417560) (lf 12886417560)) (node (lf 778271) (lf 1130537662861443182) (lf 778271) (lf 778271)) (node (lf 3522875) (lf 9003083055948826001446) (lf 3522875) (lf 3522875))) (node (node (lf 1279072875734794252) (lf 8264925054926368129048) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 581699) (lf 116561923440716) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 6124994650483552600078) (lf 6912794663) (lf 6912794663)) (lf 3441023))) (node (node (node (lf 13355835527) (lf 94568939175980) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 9298023791147809767454) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610181) (lf 1071941933398343700) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513849524) (lf 9076897045045469675542) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6420178585566483398790) (lf 14362894422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 7084360466799689891884) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1044936279022436408) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 134156391448686) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301523) (lf 1134986279256506384) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 1135006070465806388) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 91268592222216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 9076843020541638803512) (lf 3227975) (lf 3227975))) (node (node (lf 1351843) (lf 7822284261949826400280) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 10402988040) (lf 15369674949) (lf 15369674949)) (node (lf 15638249700) (lf 1107963581578215438) (lf 15638249700) (lf 15638249700)) (lf 13087408144)))) (node (node (node (node (lf 1204363) (lf 954870333587488792) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 86865042800670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 10403020812) (lf 14564237449) (lf 14564237449)) (node (lf 139104127393965) (lf 1044916484390387732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 684626317392527492) (lf 1135002774548742190) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1071961176664260774) (lf 810743593928343592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834291348) (lf 16845946950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 135251071254566) (lf 7986815033) (lf 7986815033))) (node (node (lf 9731948684) (lf 7526956208386795044880) (lf 9731948684) (lf 9731948684)) (node (lf 65424633258007) (lf 7822338316140471222316) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 1107994370387132486) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 8560172045895129923620) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 86871619387416) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 1008911876090232886) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 1153012773199069192) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 1044953867785797712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 954852741804097566) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 783713200205316126) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 1098963530625744908) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 135249997512726) (lf 7449976913) (lf 7449976913))) (node (node (lf 5167751181) (lf 138549404860470) (lf 5167751181) (lf 5167751181)) (node (lf 368657) (lf 116553870131240) (lf 368657) (lf 368657)) (node (lf 135804250415255) (lf 2097403) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585662906428) (lf 135253084520516) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 5704425491) (lf 79168461406224) (lf 5704425491) (lf 5704425491)) (node (lf 35737953542169) (lf 11677384750) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305045) (lf 1071975468972752984) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 9076626837863919976486) (lf 3211559) (lf 3211559))) (node (node (lf 972861642219094152) (lf 7084324427007554584600) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 9395896332) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 9003074076237361938520) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 116561319460904) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 864777994169139230) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 10403086356) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 891795194960723990) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 954875284275494988) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 1008922871206674472) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 972868789379727398) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 130856380121176) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 810731505810817156) (lf 95667175669776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 123156980039726) (lf 516147) (lf 516147)) (node (lf 123160269340830) (lf 140754334695542) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961))) (node (node (lf 10551960982613777367054) (lf 7527082313574408159256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 7896161338824648720460) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 101164599672846) (lf 15638257831) (lf 15638257831)) (lf 734170311808974864))) (node (node (node (lf 7305658333200028598407) (lf 11543273516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 116558836432926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 10403102742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 107763145932836) (lf 2023543) (lf 2023543))) (node (node (lf 783713206245908614) (lf 16912769148) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025301) (lf 7896017206044386557996) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272217) (lf 1130537659237564472) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 17181868148) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879239) (lf 8265006115321614434320) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 9298023803242437673012) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877)) (node (lf 3178833) (lf 9076897063737167347768) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 82473304375316) (lf 15906726059) (lf 15906726059)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 90119) (lf 774708756306296856) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 137997836746760) (lf 15503909063) (lf 15503909063)) (node (lf 8389501035) (lf 9932767252) (lf 8389501035) (lf 8389501035))) (node (node (lf 9740061023700435124228) (lf 1135001675037114412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 9298122870339612098590) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 891797948437413910) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 129753378816036) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361898509) (lf 1135023665269669972) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 11543167020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 1062957274601717828) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 963857191877664914) (lf 117657408552976) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362575917) (lf 116560312827956) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 17180983304) (lf 1990885) (lf 1990885)) (node (lf 3539285) (lf 972885277557784644) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 107212987236382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 963857187447570462) (lf 2751782949) (lf 2751782949)) (node (lf 127556637982856) (lf 1130504670935449612) (lf 127556637982856) (lf 127556637982856)) (node (lf 9298226494919463764140) (lf 8560262109091584475156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 1008905283517022260) (lf 13624254603) (lf 13624254603)) (node (lf 385069) (lf 1008901980485435432) (lf 385069) (lf 385069)) (node (lf 65426915254295) (lf 15570526312) (lf 65426915254295) (lf 65426915254295)) (node (lf 7047159865) (lf 127555697705016) (lf 7047159865) (lf 7047159865))) (node (node (lf 10109185075051545919507) (lf 711647908646338576) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93696104730989123407757334) (lf 138550008840236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956932425629850) (lf 129752774836304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560988168) (lf 83566507917336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 1008918473160097846) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 140746615816200) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 1062977062656868432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 95660598951971) (lf 11074117765) (lf 11074117765)) (node (lf 3825541129) (lf 7895990176750040891422) (lf 3825541129) (lf 3825541129)) (node (lf 130306960629957) (lf 738675560569667598) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726417) (lf 8560027923010472411158) (lf 7315726417) (lf 7315726417))) (node (node (lf 95117487743109) (lf 954868685058244672) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 972867689868099620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 129755660517446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3556941829) (lf 1134986279256391696) (lf 3556941829) (lf 3556941829)) (node (lf 4362543129) (lf 7527136368864564609070) (lf 4362543129) (lf 4362543129)) (node (lf 16980353229) (lf 1108013062084804712) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 1107976775717748774) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 8264916047727113371672) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 135249326424076) (lf 7047274567) (lf 7047274567)) (node (lf 3416479) (lf 1153052362060709992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 138551552344104) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 1008893184392478750) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 882790749048438804) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 1044917583902015510) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 1135019269370642508) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 6641611587432091074604) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 1130534359494672422) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075))) (node (node (lf 954862087250813060) (lf 98965710602256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548459) (lf 9298122879135705120814) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 6124958618387998687240) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195205) (lf 8560262128882793775160) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459926) (lf 918817891968008216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868503918561476612) (lf 138552827412566) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 135249460641806) (lf 16577781927) (lf 16577781927)) (lf 783715955024183312)))) (node (node (node (node (lf 1204357) (lf 864780748853870616) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 8265096191712208519192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564253893) (lf 1130533257969762312) (lf 14564253893) (lf 14564253893)) (node (lf 68726792233005) (lf 130851816718356) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84122371432583) (lf 864786796906020910) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218744414351) (lf 94561624227880) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 11007123492) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577872086) (lf 101166210285606) (lf 16577872086) (lf 16577872086))) (node (node (lf 1140957193) (lf 5829855753602429288464) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 1135001672419295276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 108862053679174) (lf 1810635) (lf 1810635)) (node (lf 3490067) (lf 1153012775078117412) (lf 3490067) (lf 3490067))) (node (node (lf 1253401) (lf 711652306692849688) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 9298113875234985246772) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 9076536749378697986056) (lf 1990887) (lf 1990887)) (node (lf 3490135) (lf 1153051260133146692) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 810737553727979550) (lf 2483101701) (lf 2483101701)) (node (lf 3825541159) (lf 6641602572536254922782) (lf 3825541159) (lf 3825541159)) (node (lf 15772262603) (lf 972862741059141644) (lf 15772262603) (lf 15772262603)) (node (lf 16040935654) (lf 101165136543766) (lf 16040935654) (lf 16040935654))) (node (node (lf 7453250302387237781643) (lf 442403) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532527) (lf 918833285130780712) (lf 532527) (lf 532527)) (node (lf 103367511432038939215151126) (lf 15973179502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 135252279214136) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12013723795) (lf 7526983229984559317008) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 9298122878036193493036) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 134150821412944) (lf 8389402717) (lf 8389402717)) (node (lf 3522847) (lf 9076870031144286797860) (lf 3522847) (lf 3522847))) (node (node (lf 101715094462601) (lf 954846689523728408) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 15033172022) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 9003083039456151584776) (lf 6778560549) (lf 6778560549)) (node (lf 3457387) (lf 1071986461069115472) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 10939187240) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7084360459103108497438) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 891797947900542990) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 9076545764274534137878) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 1135012670153392192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 963882476215304232) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1071946881670430756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652350) (lf 15838576720) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516071190675) (lf 7527046280379342618640) (lf 99516071190675) (lf 99516071190675)) (node (lf 12886417588) (lf 8265006131814288850990) (lf 12886417588) (lf 12886417588)) (node (lf 6510338079) (lf 1130537662727225452) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 8781695105466144456742) (lf 3359035) (lf 3359035))) (node (node (lf 156136825323532) (lf 95667712540696) (lf 156136825323532) (lf 156136825323532)) (node (lf 140750441922744) (lf 9298113881832055013440) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 8707836057283482812428) (lf 7449927719) (lf 7449927719)) (node (lf 3359103) (lf 1153055660864077932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355786375) (lf 810742494416699427) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 7822284265248361283614) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 1044920335634071572) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 8781623039076013375510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938927759) (lf 14362001443) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 7822203208151649861676) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441764505) (lf 882806692436803640) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 130857722298476) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 918813493921497104) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 954862082686631988) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 675614716265152520) (lf 141302345474265) (lf 141302345474265)) (node (lf 3342661) (lf 8707908139066776682552) (lf 3342661) (lf 3342661))) (node (node (lf 319523) (lf 1134990677303017496) (lf 319523) (lf 319523)) (node (lf 14295867589) (lf 698134917183275016) (lf 14295867589) (lf 14295867589)) (node (lf 860263) (lf 8781478919489890746382) (lf 860263) (lf 860263)) (lf 864770297789153296)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 9298167903037351002136) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564253833) (lf 698139315498287116) (lf 14564253833) (lf 14564253833)) (node (lf 139104127590605) (lf 747678907372978196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731907717) (lf 13087653934) (lf 9731907717) (lf 9731907717)) (node (lf 131403384938639) (lf 963864884028997672) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 13154607172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913369) (lf 129753513033766) (lf 7986913369) (lf 7986913369))) (node (node (lf 79724190736521) (lf 6641512492847125954576) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 7896071249239915102252) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1071965573368102982) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 8781478931584518651940) (lf 3211543) (lf 3211543))) (node (node (lf 31337759301641) (lf 711652307632373784) (lf 31337759301641) (lf 31337759301641)) (node (lf 1024061) (lf 918839882200645686) (lf 1024061) (lf 1024061)) (node (lf 1925315) (lf 8707610875103090622472) (lf 1925315) (lf 1925315)) (node (lf 3391835) (lf 9002983994349209714758) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 918823944785068062) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 7822194193255813709854) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 1130533258238197772) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040902830) (lf 127553416003606) (lf 16040902830) (lf 16040902830))) (node (node (lf 5167521805) (lf 117658683621430) (lf 5167521805) (lf 5167521805)) (node (lf 368681) (lf 1135006070465789992) (lf 368681) (lf 368681)) (node (lf 122610110881943) (lf 16510050422) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 129755526299716) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 774698303698042896) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 7896017207143898185774) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 1044953871208480856) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861))) (node (node (lf 119309428007061) (lf 6420241640352802766872) (lf 119309428007061) (lf 119309428007061)) (node (lf 516143) (lf 1135023662652096566) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 666609716033650700) (lf 15638241445) (lf 15638241445)) (node (lf 3375481) (lf 9003056061838852423768) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1543577607) (lf 112163272884264) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 7896017198347805163550) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 1130534357884059662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 7305793441184017317910) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864371) (lf 15033172008) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401685) (lf 882796796832153638) (lf 5973401685) (lf 5973401685)) (node (lf 141304224555201) (lf 2097232) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 117108257235077) (lf 783705503623921680) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532881048) (lf 7896125293534955274286) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101321431) (lf 1130538762373087342) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 9076870032243798425638) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 9297942723055982067736) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 117661435084876) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 8781325797102559870990) (lf 16040927463) (lf 16040927463)) (lf 3473791))) (node (node (node (lf 11208417415) (lf 864785697394393132) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 112160789856286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1130534358286712852) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 1153056754604359702) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 711647915559436422) (lf 15033720928) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859493557) (lf 7527082324569524437036) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272277) (lf 1130531062167699512) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 135255903092846) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 7527136352371890192400) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 105565196386356) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 101164197019656) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293511) (lf 8781713129760258621496) (lf 3293511) (lf 3293511))) (node (node (lf 1368227) (lf 7896071238244798824472) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 738675560167014408) (lf 14295801989) (lf 14295801989)) (node (lf 13355938164705535279146) (lf 8781623034677966864398) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 954852740864573456)))) (node (node (node (node (lf 1335435) (lf 963853888912908312) (lf 1335435) (lf 1335435)) (node (lf 95668720124038) (lf 864777994169024542) (lf 95668720124038) (lf 95668720124038)) (node (lf 15637979273) (lf 738675560435449868) (lf 15637979273) (lf 15637979273)) (node (lf 1135037413930598604) (lf 1071938082557263892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1138699) (lf 98966985687092) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 95661135872040) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1269840) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 17181229094) (lf 7986683961) (lf 7986683961))) (node (node (lf 9731948680) (lf 83572547584016) (lf 9731948680) (lf 9731948680)) (node (lf 65424633159703) (lf 7896125292435443646508) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 118757658394704) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 7969885242734605287460) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 8264852997332330070040) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 1135012667535654966) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 828737103596027912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375457) (lf 1062968266563715152) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 1134996726899245086) (lf 10000343173) (lf 10000343173)) (node (lf 7046766629) (lf 7084333437505344225310) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1130537656284774412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 17181098006) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 12885426211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362412049) (lf 117653515976744) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164807) (lf 747687708499165220) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 17181474884) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1677893637) (lf 864770297587630096) (lf 1677893637) (lf 1677893637)) (node (lf 4362543157) (lf 954858784151748654) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1130533264412213352) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863))) (node (node (lf 972878684850667668) (lf 7527046284777389129752) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 7896125303430559924288) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 118756651761676) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 9076870059731589120088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 117653515862051) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 918821190502891550) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 16845537300) (lf 6510223377) (lf 6510223377)) (node (lf 8389566549) (lf 8560181045397803286550) (lf 8389566549) (lf 8389566549))) (node (node (lf 25840603750411) (lf 1008918477656555596) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 1135023662652096552) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 1044926383417786406) (lf 5973401625) (lf 5973401625)) (node (lf 141304157438144) (lf 134154915053656) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 954846693886673028) (lf 7822203192758487072784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 972878680488017976) (lf 3506497) (lf 3506497))) (node (node (lf 105014031999119) (lf 98966247473176) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 9298113888429124780108) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 9530114062) (lf 16577847527) (lf 16577847527)) (lf 734173610343907344))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 117658348077086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762089264516544363790356) (lf 738675561106538518) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 108862657576996) (lf 974963) (lf 974963))) (node (node (lf 783713206178758790) (lf 16912449603) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 8264952087519248678956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905638552) (lf 891820488761327684) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 17181884534) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 112159850332176) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 112162266251316) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 129751499767816) (lf 827427) (lf 827427)) (node (lf 3244369) (lf 1153056756886061112) (lf 3244369) (lf 3244369))) (node (node (lf 29140078370853) (lf 7896125281440327368728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762288046086) (lf 828747552714588168) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16040943819) (lf 6051207677487115059220) (lf 16040943819) (lf 16040943819)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783709901133471768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 972862740790706184) (lf 14430036103) (lf 14430036103)) (node (lf 8389501005) (lf 118757188632596) (lf 8389501005) (lf 8389501005))) (node (node (lf 9740061028098481635332) (lf 1135014320024813612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449468943) (lf 9298167906335885885470) (lf 7449468943) (lf 7449468943)) (node (lf 134704738771141) (lf 85222218137622) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 134151425392676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 1135023662652096579) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 954857684640120876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154291384394) (lf 1071964473856475204) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3195149) (lf 8707610890496253411364) (lf 3195149) (lf 3195149))) (node (node (lf 963853893275631750) (lf 123154966773776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532541) (lf 117659824472116) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 7969732104954111623176) (lf 1876163) (lf 1876163)) (node (lf 3359063) (lf 1098986069003206724) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 774708756708950046) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 1008893184392364062) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874094915720) (lf 882790748511567884) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1135037413527748780) (lf 9002983966861419020308) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476787339) (lf 1135006073083625524) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 1135002771930857512) (lf 4362461225) (lf 4362461225)) (node (lf 65426780905495) (lf 16846225512) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825560) (lf 129754720993336) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10134659219) (lf 6420178585559972954128) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 138004547862608) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 8781695104366632828964) (lf 3408159) (lf 3408159))) (node (node (lf 84122774184073) (lf 864774695634141208) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 1135019264605519926) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 9003056017858387312648) (lf 7315693605) (lf 7315693605)) (node (lf 3539297) (lf 1071984262045827152) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 95668450738216) (lf 13221601413) (lf 13221601413)) (node (lf 7046897705) (lf 8264925058224903012382) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 747682759824424974) (lf 121509793800333) (lf 121509793800333)) (node (lf 893033) (lf 9002749780780306956310) (lf 893033) (lf 893033))) (node (node (lf 112709673787525) (lf 954868679756505152) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 1008911876090232872) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1044925283906158628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 135253218738246) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704425477) (lf 6420241635954756255760) (lf 5704425477) (lf 5704425477)) (node (lf 3825541145) (lf 105564793733166) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1130538761970434152) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 8560262118987189125158) (lf 3522869) (lf 3522869))) (node (node (lf 1269907) (lf 9297933715856727310360) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 138551351017536) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 9002749775282748817420) (lf 7047274535) (lf 7047274535)) (node (lf 3441021) (lf 9076897090125446414440) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9597689991) (lf 783720896249823267) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 1134993975837900830) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 891797948303196180) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 1107967979624726550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96216999387275) (lf 14228414548) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 783720896786710572) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438565912) (lf 1098969578946330662) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195139) (lf 134155988795496) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 7822230214356251344912) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 9298167915131978907694) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 81372987424776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 8707836081472738623544) (lf 3227973) (lf 3227973))) (node (node (lf 999903581552459918) (lf 10200989720) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940561512599404548) (lf 138553498501216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 17181032462) (lf 15503777959) (lf 15503777959)) (lf 878297594512916496)))) (node (node (node (node (lf 1335429) (lf 864774695835664408) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 9298113859841822457880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15637995717) (lf 1071941932593037320) (lf 15637995717) (lf 15637995717)) (node (lf 139104127639757) (lf 134150351650836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731907719) (lf 864786790463569966) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 864785690750451752) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 11141341222) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 11140726822) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 44531361882121) (lf 684626310882066448) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 7527136367765052981292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 138001997496390) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 7305739405685070168100) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 6346391613663047041048) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 8265105214304626065460) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (node (lf 3211609) (lf 972886377069412422) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630585349) (lf 89620801306654) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 774706000950558750) (lf 2751782921) (lf 2751782921)) (node (lf 13758980235) (lf 1044920335097200652) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 108861718052886) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 548918) (lf 1155085) (lf 1155085)) (node (lf 385041) (lf 12080021544) (lf 385041) (lf 385041)) (node (lf 103367511432038939215052822) (lf 16846274670) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693417238545760312) (lf 17181376568) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14161207443) (lf 86871082516496) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 9298167914032467279916) (lf 3825655861) (lf 3825655861)) (node (lf 794717) (lf 138005084799056) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 1153055656032239652) (lf 3178789) (lf 3178789))) (node (node (lf 119307280507017) (lf 963853888912687128) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 16912449590) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 9076870015751124008968) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 140753326932048) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 105564055535656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 7527082316872943042590) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 85221681266702) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662547) (lf 828744800177422358) (lf 16443662547) (lf 16443662547))) (node (node (lf 918813498284261508) (lf 1135012667535679552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089970077883973778) (lf 1135019264605519912) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798001593970114710) (lf 1107975678689460260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640521278) (lf 15972810832) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108257235091) (lf 94567664025616) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532881048) (lf 9298023799943902789678) (lf 105565532881048) (lf 105565532881048)) (node (lf 778327) (lf 140754334613612) (lf 778327) (lf 778327)) (node (lf 3391803) (lf 9003056034351061729318) (lf 3391803) (lf 3391803))) (node (node (lf 156136825651220) (lf 7822203197156533583896) (lf 156136825651220) (lf 156136825651220)) (node (lf 140750441906360) (lf 8265105220901695832128) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 9003074034455920082956) (lf 7986798663) (lf 7986798663)) (node (lf 3383707) (lf 9076897093423981297774) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 7896071241543333707806) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 1130531059751780372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 9076843001849941131286) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96217938911371) (lf 14362632278) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 7895990184446622285868) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272279) (lf 101165472284728) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 9664118800) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 963869282075590708) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 8707538817509052563464) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162439) (lf 8781695115361749106744) (lf 3162439) (lf 3162439))) (node (node (lf 352291) (lf 7527136356769936703512) (lf 352291) (lf 352291)) (node (lf 15369609413) (lf 698139315229851656) (lf 15369609413) (lf 15369609413)) (node (lf 860261) (lf 972855590743834638) (lf 860261) (lf 860261)) (lf 918823943845543952)))) (node (node (node (node (lf 1335431) (lf 954852741401444376) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 783713199668396062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995657) (lf 1130484879725854732) (lf 15637995657) (lf 15637995657)) (node (lf 139104127590573) (lf 9002839851673342902292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778629) (lf 954858789453594670) (lf 10268778629) (lf 10268778629)) (node (lf 131404458745999) (lf 1008900880973791272) (lf 131404458745999) (lf 131404458745999)) (node (lf 9002984002601856041108) (lf 16845930564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913337) (lf 130853024677926) (lf 7986913337) (lf 7986913337))) (node (node (lf 79724123619464) (lf 684626311821590544) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 9298023798844391161900) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1130534361642156102) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 9076626836764408348708) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 7084261376612771282968) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 12885426230) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 9002758780282980319240) (lf 1925283) (lf 1925283)) (node (lf 3440987) (lf 9076843028238220197958) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 8264916051025648255006) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 1071941932861472780) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 129752439291926) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020005381) (lf 117660831105078) (lf 3020005381) (lf 3020005381)) (node (lf 4362444817) (lf 105557411676200) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415303) (lf 16846340214) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 130855037943876) (lf 2072701) (lf 2072701))) (node (node (lf 1677893651) (lf 783705503087001616) (lf 1677893651) (lf 1677893651)) (node (lf 3825655849) (lf 8264952088618760306734) (lf 3825655849) (lf 3825655849)) (node (lf 761933) (lf 1130531064315183192) (lf 761933) (lf 761933)) (node (lf 3326245) (lf 8707691956389057855526) (lf 3326245) (lf 3326245))) (node (node (lf 119309428007049) (lf 6641602569237720039448) (lf 119309428007049) (lf 119309428007049)) (node (lf 516127) (lf 1008923970718318646) (lf 516127) (lf 516127)) (node (lf 16443613413) (lf 82472767504396) (lf 16443613413) (lf 16443613413)) (node (lf 3408249) (lf 9076843038133824847960) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2617319431) (lf 1597480) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 1098963530759962638) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 7969876227838769135638) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828891648401540) (lf 954875282128011340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 16912449576) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 891803996086911014) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249042656) (lf 127557845188696) (lf 17249042656) (lf 17249042656))) (node (node (lf 117110136316053) (lf 7084333429808762830864) (lf 117110136316053) (lf 117110136316053)) (node (lf 516157) (lf 116559910174766) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 1130538762775740532) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 1153055656166457382) (lf 3375425) (lf 3375425))) (node (node (lf 1288081174635470870) (lf 810731499434704920) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 680003) (lf 123158993305676) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375)) (lf 3506559))) (node (node (node (lf 13355901063) (lf 918828892922937388) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 7896125284738862252062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 1130537656821645332) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 91270471270436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 783705509597364358) (lf 15033172035) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 1130533261190987832) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 17181818990) (lf 3547567) (lf 3547567))) (node (node (lf 87421443301511) (lf 105562780467216) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 7822284277342989189172) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 9127460872) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342663) (lf 9003074058645175894072) (lf 3342663) (lf 3342663))) (node (node (lf 1400995) (lf 8265006119719660945432) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1130493675550572552) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 9003083042754686468110) (lf 16040960235) (lf 16040960235)) (lf 954870333050617872)))) (node (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 126455515504802) (lf 918821190502776862) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638143113) (lf 747682759690207244) (lf 15638143113) (lf 15638143113)) (node (lf 1135037413930598572) (lf 1098959680724140052) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1006739467) (lf 864790095440904244) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 864786790262095912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 2056272) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852597337) (lf 108863999754296) (lf 7852597337) (lf 7852597337))) (node (node (lf 9731932296) (lf 7822104113566684741648) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407855654) (lf 116559775957036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 138003205521488) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 9002902910864219226148) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 774702701744554008) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091061) (lf 13690830902) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 8781478916191355863048) (lf 7047258181) (lf 7047258181)) (node (lf 3408225) (lf 1071975465952673872) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 1134993975838007326) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 7527055295275178770462) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 698139315632504846) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944145) (lf 6125057705276382412822) (lf 7449944145) (lf 7449944145))) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (node (lf 532521) (lf 123151745204264) (lf 532521) (lf 532521)) (node (lf 118211661586583) (lf 882795697320525860) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 13288210502) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3556974613) (lf 918813493921382416) (lf 3556974613) (lf 3556974613)) (node (lf 31339638497305) (lf 963865983540707374) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980386013) (lf 1071984265065775208) (lf 16980386013) (lf 16980386013)) (node (lf 3326247) (lf 8560172046994641551398) (lf 3326247) (lf 3326247))) (node (node (lf 7969822186296669536392) (lf 94568200896536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565935485086) (lf 9298077853035035983936) (lf 105565935485086) (lf 105565935485086)) (node (lf 16443547813) (lf 127552744914956) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 9076897081329353392216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 117660831105064) (lf 4764852231) (lf 4764852231)) (node (lf 3020251173) (lf 10603642910) (lf 3020251173) (lf 3020251173)) (node (lf 1513262256791060496) (lf 738675560972320788) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 8389566517) (lf 8781541974282720559126) (lf 8389566517) (lf 8389566517))) (node (node (lf 25840603750407) (lf 1008918479804039244) (lf 25840603750407) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 1008923970718318632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510288981) (lf 1130531060959739942) (lf 6510288981) (lf 6510288981)) (node (lf 17248813248) (lf 135254426697816) (lf 17248813248) (lf 17248813248))) (node (node (lf 954862087250813074) (lf 9297942718657935556624) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1414164371881738282) (lf 7896161322331974303790) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 53332555800657) (lf 5534662808028219293704) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522881) (lf 1044936275599687736) (lf 3522881) (lf 3522881))) (node (node (lf 122606218043535) (lf 8264952076524132401176) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 117661971955796) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 127552879132686) (lf 16040911047) (lf 16040911047)) (lf 89619861667856))) (node (node (node (lf 22541666230281) (lf 954857689941966892) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 747682760361295894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974935) (lf 11006509092) (lf 974935) (lf 974935))) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 107762542051396) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 6789149506826970382372) (lf 3227913) (lf 3227913))) (node (node (lf 118208171532423) (lf 7822338300747308433424) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 7822338320538517733428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 130851011411976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445))) (node (node (lf 88255274378863047984037892) (lf 8265060162915189489688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229558381068294) (lf 1130504670667014152) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15772246187) (lf 675621313334919188) (lf 15772246187) (lf 15772246187)) (lf 89620398538776))))))
set_option maxRecDepth 524288 in
private def p30069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f62ee902b0b2618da25ac4b50962149289dc285042d44e630f91378b2619ba266c3d10b5211cc1f444cb8996144c266513589da44ce23284c8a26311d41f44061863a0182897c5cf094e1002380c79b0e0101860f680608e171ecc38547af801a00240c0471783da08cc10b90e9010d01862e3806104310c3e3d7871686170c3c1b1830aa25b152c1db86cf22573f740eb51298a76449e2aa8570a0bf01e482f4af382f215642644385870a2dec1c98af2870b0e241c1838515fd06260c48e03033a3a8a0c4c19b0342381a0c2c189002a0612892d125224e3a0c11f8ea4a24f090c1258e78a24b35ec6ba82411ae1448e77d8e8b05ba384a890c1f3008a082288fc3470686276233cc12702b519ce29d84f50ae1189e33c85850ce5188e31385830c452f3632f86611799447636c8576a23717041084485890a149288cc5f70c5d445e05080cca22b193433841e786ce0d842ab81e6a22714fc36c5111824e060a887c5810b0618ba7b0cf5f1ec618e47b0510d8b72411a348c64d2055034605080d08d1b1a342c68690a217186c36b500d838a40342925109877241ca2bcc3d90a7614f41fc45778af214242bb47538fb20d7c3b08752a20f0c843e9874b8f761d2a882c3b90c5d440e2ab8570a203028406750ff8392033a87ec0a101e943ee173815aa1f307dc12980249a5b1a4c69650f780b2437a87ac5d50c5943ce1dc83c89ef7174c1ffc3d307fd3dae7bd86a10d3e3daa7bdcf7b0d4a3efa878c3d300ca1002877c6970d2a3d92876c04b02b943ae0fa85e10b3943a631986faa1cf04bc258846ea1cb09fc07d50e3a1c625a432e8966a1c7197c330898aa1c30214398c7310f9b1efc37e47398e721f34042477ba1961dea86fc3d307fe4376042876f8ede1f363de86fa8eff1f343e7877ea1b7005400d80f4a1b3094414c50d78cba31da86ac47b21a71f1c3c1c7bb0f05434676986931da1433e2ce86b30ca6149239cc3d303da1ce43b782190d061002866c5d50be51f0e0f5905504051bc63e186f10f3e158a3dcc7c70d561bce37987b887cf0f441f350cb8f7a1dba864d0c91d26089474150c9847a08c473b50c78a22148c22641ff83d607fa862c90f068a24f2490c921122e05bc486464f8d66193a861ccb519421a6465250c187a2167c1f3464f8c9e149285fd0bf0222040c6ee50bf9b62042c6dd50bd8cda1b1285dc12702b9035e0bc855903d1034e069800b01ad42e62a083ed089942de1d7816903ad42d633486650b3942ce33f86caa1630e4c30686bca15f1e8c3d2875c83cb07140f250ad895a415c39450ab8ac611dc0e746c78a8a1b1a0b2c6b10d8a1b1c32685b70b39057e0af800d02c90f3e0f9803f0b7e0be410743cd879e0d841e646e98dfa1b9e00386e90dcd42a62fe8430a14f1594852c6d121473f6c3ce47198f761c62850c1f50441427e2d081fea13b16c42f9509b8036060a84cc127030d425e1ec81f3009a009284ac4650a49424e2dc844507f1424612882748e231efc3884c5598aa314c292476b8f361daa847c7bf0e614236326868ea0b304a41bf473780920c0c0b046ef8dde1cda056c1c901591e463d787908e4b4164392472d8bbe179c14d467785da16fc32886768def1cb42b286f70f4d422e29c852f165d42262a68b22a10f006c0c55079a0f21c92842c629053d420e3ce8564a10317dc316507f8bca0882111c1f5044541f60968180a0f7049c0c050798f9e1e7283bc14f02aa009283ac5930ce141ce128829ea0e31504249440b87b6102a837d05b0ac941b61ed85e7081541ae0fa85e7044541a623284988e131ecc38447138f5e1c4a833c64d0cdd419629e844c8e8f1bdc3a350638d621b1a830c7bf0ec9417e2f382208f0f1f3c3c3505d8e3a1e7a82dcfe70f3d41663e787c08f1b1e943c650578de61e2a82ac76b0f361cd2829c54508a541461cc901ca09f1d943df878ea09b1d143dd871ea09707140e480f4a093197c1c786baa08f17dc30f50458e8a1eec3e350438bba18b2820c7cd0f9e1d0281fc251053540f63408ef4a07716043455039a0721a7c3508ea2a0733a943518ed6a06f3aac76e86a51dcd40d62c685930c5940ce2c085830c5940c616282e0a05f1bd43e4502d83a21af40578603203940ae2ee868a9fff0e447ff50299fb61f02813c7d1204b3f9c809502387320f22809c38d202540861a48fd8a03f07dc0fc837ea037406c1e1501d84a209ea80dc7210da1406634b86951d45405e2178524a02b1ac41d0861b0d911be637c87490641404e29c865f0d7540467fc83c2a01f1d6438ec7c50e39403609781e48e871f143a1500b87ba0f7c2925009858e0b8a803c4d508c211fa802c4610959400e1728ffca003073c35d81350cb612527ffc5390c121af27fec251073a0dfa7fdc539039d3fe67f387589fef0b1c1904ff58a721aea31ac157038518ce3de873881f718cc2c5863481f303e400980fa8ebf1bdc3af47a98c561a0436646e58dca1ea42bf4ff38c563fc62a986d09fdf0ee436c4fed824e00927f5c1c503cd3fa623284949fcf1f143e14fe580ce03d27f1c7571fc31f3c3924fdf83b23f763eb872b8f4a1caa7edc7cf0f993f661cb83c89faf0e7413b47218f9a1f3c3ab46f58dea1c827eac52f070e073a7e9c54d0752075a2b4c42d0895159e2b484ff0acd) (ReplayFast.packedGroup 6 0x6b404d4eff807e0822740c5c7046e085a22ac057046e4622227c44f0a1a115273ece411cf7006c0c347bf8ba6019414287be9c8700dc8e04e418ba60194319915b042d09f6093827d22211eee14a87ba8803018c20040a384da17ec0514e2b80be45ec143916e9baf09642ce4003800639fc8ca8e89213e107c2ed8e810d2a375a6fec67f1409375e84e8e868ef71dec1ff43e1891e0fe218ec28712b5086e2c5861c8147028c12d40e387760f2a001cdd71cee39fc0858e4107c237f420f841d1cf63a0402f8f7b0eee1cfc2e9828304361dcc38580e301c2000c3b89061099a38ac18e908c9bfb39048dd82311d05038e6fe80e29c8346e420b8e7c9c7f40cc8664dfd83aa06121f0c0991cfe042c1f08dfd083e105c7818f01130a128c2508e3f1e1606b477f86a322e63c226fec3e11cfe042c04c91c51e090f8673f810b013239040db81ad03660f8420b8e7d1d023dec3b890611bf90f8672081ad07c2471c78e43e19c8206dc7408e7f021602641f091c31e3608c44a04e419c82107c20b8f0f045a39e2720c7bd1cfe042c04c89409bfb26142518e431bfa175c72085f2a11b3a248b98e869e3b017c7bd87770e7e3a040db8f1d1d050f8626883e108423a0c34f86991d12423474351c79d061a643468e88a38b17c44a051c3882239f28e0c47507c946fe2d785f2a2cf29f40b48baaa07316e41fc4f2185f6124278fc5df08153c7673c91671c553c3e02e8f0f20723c72787d1bb1e1e1a8c34e8f1f22e63c828dcd1b91d0546f629d8492a377017481c508d8bc642328dcc64b1cfd3c8602e90391e4146de29e844aa36b054409950ab806a42aa8d9c64d232146c62d483e8a30f05b420151798506085a375c6eb01c1391e1dd81e09c8316cc2d88e411c8e00dc2664e439c861284724514996b205bc59d4f1192ca0cf44bb47bd8f7a3c441188efea28715ec1f346eb8e161baa8a0d143080544be249851b089943ee28a8570a1df155c0f150bd813e1b9a661ccc119861492859c43707cd3c9e02e82830b8e085a223c64b0c863c9a169c4472299098613082d30dd942ae21b90c08f7f1efc7bd509f8c963a0a81ccf7b0ba60a0c3df5037a06a46423e7c5571fd51f162ea90808f7f1ddc39f82168f7b091c1168f048f77178411147b38e26001a39cc5d10e711ec629790aa8e2f015c38b47ada07240da3d5c053230d1e9602b91488f4701948a0479b87a644ba3ccc06522f11e5e09490fa8f2b1a4c87741eb83d6427a3c9c6b121791d862a790b2840707ac101420183d608021f1c3d107c50f961e883e487d70f441f5421b83da086a10bc1ed042d0ff61e983fc88070f4c20147238ec21c8a3a7c7a50e9d04963d281248ef31e943d147558f4a1de2381c7550e051dd63cd87748beb1ec42fa47458f761d12386c7c50e191bb63e286ec8ea31f3c3a847498f9e1d223bec7b30ef91c1e3df87068dc71ef437145f58f5a17d22bfc7ab0afd141e3cb85068ea31e4c283474f8f32141a386c7950a0d0d7e3a8835e8ddb1d3c1af41258e1a0492003c6ed000d1bae37580068dc71b8c00351398d8216dc89c517b80be45ea8d7c4e922514536032914ca23707cc88d50e787be439a7bdc0651ef5035e0e280d6a1530f7485446c78d621b1a811c3b92045424e1ec90928267071c09946598d66196212dc1f704b5087e0fa821e88630f74218421183e60842107c1f3041d082e0f9820a841b07cc106421d83ea08721fcc3d907f1180635a86008d8b1ac436242cf83f20b3a237c3df08dd08260f9820883c707140f141e9838a07a20f0c1c503c11b2635886c89feb0e547fa51ad80ea41fa8d5c075229541ae03c906aa02b151480a51a980be01946f451a786a20e5c1a951a588ca13128d1c173004909f6072802484f309e41b2827ca34304d40de519f80da102a8cec27306fd167e01b859ea337006c06651998bee18728cbc06b044307d42f08220a32b01ac83f473f8eaa1cfa8b3c23522cd464e2178450a3231774344518f8d02279a853c54b214d463604d800b01ed44c60fa85e5043d41fe0fa907e8f031f143c0459f87a2167c898440187a61002246c07920d91216246848487d30f441f4421983da08628b3c1ed0b8e459a8c5c1010109454e2db9152a31300ac0ce80868803128c200513b83da44ea3c5c5070f161eec3cb51878b8e45228c2c0730815460e0868084898343a404044bd898212f28c0c541092945960d89164a2ff006c07e474d8f9e1d341af517d873a0c328a4c1ed045e4522044c5af011145ee2e583fea2f30c548a651778c9a1a2a82fc1f520bd126e01e809a892f125c285849aa2eb16c486651738bae42328b8c3ff22df03843858772a2db16c48b5c5d70be545a61b28298a2cf0c5410c5165897606128b1c2fb06a90b9e17982e706fd458617d815ea2bf16cc211515d8b1e1644012515b84fe03da8a0c3d3063a44bc8a68447a2821dd2220c4470882149225ec4bd0a49451e02c9146811719441bf40898bee1882000c0890002022a8acc3d1005e0fa284cc1a92131455e2ea8630a2ab02bc08f5137a26e18728a9c64d0d8219ba8a8c71d0e4d1f3612c837e8ecb1f343b2514f805e13328a6c1ed0ba608628a5c5db214145261418216a28f0f4c2e784a108014516244815ca28741843b851418f361cf289fc5150895)) (q (ReplayFast.packedGroup 6 0x10401f803d08a6332c3238c2f262a107c60a8c270a22147c616849308ea2c6a002cc1b000a1cce3238ca4800b21dc01391fd0b4e08ec98680270476169c8ea87330e120434133920d000a02f421c9315081e3432994c3e70ecb1d9404251fda3fa192473f51fda3fa3412991c1c9038a0a5407e531b838e07140c6818f030231f2985c54d25d534960258c5e9a0b18f46564c338bb6088a43bc36706f209ec98e931b06ce0de413d81c706de07249918ccb10ee4c2c14d81f5004a30cc682863d186d34161ec843b192930ce1ec8c331a0a10dc692530b999621ac0e481c501fa071c0e48c5503ea21f40124ccb99964c2c6195323a6360d9c1bc827b0a46071c1b785110392114c1ec802503ea0a6c9938c5510d6332c9918c329997098c1338cca98ab3154143828319c5315629185190a22147c623828518a94c9e0e481c501f94c9666a828318954c8e60f8c13183a0a0c132886aa63b071c0e4931ca643089473f531f8392071407e904b04fe03fc8ec531d841a07cc2c38024a637071c0e49319004a4c3e2c7930ea63316442cb862ca62f0ea41e14877838e072443b887900494c5698a8439086a309a98acc2b087633fa989d311083a2fd65fa822504762fe25faccbd045e2fd2988d311047a08c465e5311998e089466e530f8b2a18b2986c059241921ae0e381c910d621a4012530b84ca30723c9c543073e1e4a105c2f904154c2605d81d0a60f16e42db8490a60b07dc0fa8298a60714bc928417f82fa05fc01253018a9614bc38652ff88ca13ac24942a186060a8297ec3d907ba112a335c6670cd6167297dc54b253e428c2b152f98b1a160433a52f78856108c2ec840a83c715640bc81e2a5eb15640bc81e4a5e714bc973905d0ac54bc629792e725df41742b252ed880a1082975c1d925d341e42b152e7872202cc0e852e587761b7a971c5f908614b8623084d708fd0a862df8210853b0a841b6829ca533154494c52df81b2076a96ec67f25654b6e3c48fe7248d4b662aa84f10ae14a1e1639286a58f14fc96352d78a5a412296ac46b02654b4e1cd86d507954b46038821c9f8b17c47e24ff1876e3fc2967c6d707994b367ed8ff387663fca965c5bb041949b609a926ca5930ee481052c78daa418a962c5350d794b0e34082c70ea61b3a329c65308dd1cde32a8736a5830e5c91c52bf8f723fd295ec6d31fba076a842c0d921094aee2dd820aa08b411417052b9858e0cbc17052b78bba18ba95ac52909be1582858c53521614ace23084d509594ac62aa8574a55f0eac93ec54f24f94ab633f92ab87561b3a954c5b70c394a9e3da86aca54b1f2c92352a38f1a12b2950cfdb253f152c919529d8d021aaa3bfc46109aa19fc23f877f0d9d4a6e2a88fdb25330edc93e52978a7a15c2949c0c525254a5631586d0a52702fc01252918192186c933528f8a2a11423c2c7470f0949d63319274a44f154c91947558a621aac91386ba887b1d5421e528d8192047a945c2c724e94a26109831ea4eb0e3c93a5287875e15440b7868303b60c843a58728a50b01c414f52838d021b3c92086a8a503119c099527f8e461e1293ec67f0d9d49ee3e09048a4f309d493bc5bb041d49d6171874524e71f1c35d5271873248e2937c465098d49b632d8308a4d70b1c3408215063e1d2c3e99232a4d315542788572a4cf43ec22852658a6a181c931c3950d7949860388024a4bf0a0418f525d80ce03f292dc0c904f549662989048a4771a1c163923aa4af0e6c91c522b877a48aa92ac4d90acd494e1db8fdf0d9d494609f81cea49f1f447f39048a49b0c341b98276a49704d40e752498a62197435d52478cba3fd2922d0290d75490e35592418de61f4a91fc74f0fad48f63c1847aa4771d4c369523987720f2a91bc3b9053d48d634386cea4670ec4918c6810d9d48be2898490a45b05240e9522b81da1f3a914c0ed053d087e2ed821ea44f1bcc3e3478d8f1a1f5a3aac7550f9148962df820aa4471f1c37986aea4430e3c824813f0f921bd40e7521f8862149290ec27504aa187290dc049041148662da820aa42f015c2e980870ede100a90ac5ad23a944460d39110a42716d4908c03f04193fb60378feca41f174c10b520da3aa0434870520b8e02000239bc129059d122e2458736a2ff01bc8bf818aa4130434000520785ee057a902c11f127d46c623c91b08f7701c43dd41b5836a057a901c02b213d4806022820c8e631cf43808084810308ec2d582dd01021cc410051e5809247928ffc5591fd547f62da90cca3f7097408e80d2a3f3194416751f78086058a8fac075214147ce02485bf0606083a8f8c5a123a947be2e0804d07f142a605290a8a3db1d641e151eb8b26160c33a518b8052014c8c551e988660f9a8f3c5ad213d03462d683e703fe10cc12e80d0a277173489d51e58b6a478e17b820ea3c317343d251df886647762d683e6a16716b485951db8b9600a408790f6a3b302148748216a3af1b8c38280bc9c83019c08a80a11c814756019826303fd474e01b82d7040147463c18506a39f16fc10751cd8a1213228e5c39d20394726064844ea38f055c7f451c582ea04ca8e1c06b229547062da820ca37314ec249916f8a2615c28adc76d0dde080284fc47507d1423682a83e89e3b17041074f1b87320f241b6827a9e1f17041064f0180d2) (ReplayFast.packedGroup 6 0x30a4150822f2692307a150c059038e07241508c1d212e4d2c61380850dfa41845fe83e685430164002837906ce07ec0168275010a1bf437d9061219647746138643186e02242be8f7b183d082e99c897f21660014291837906ce144401482a103f608ec5f782750416113467e808923b6341a105c20b054208ec1b3837903f609d454883d906ce0de40fd8275266a071c0e483f1004a047c3f142a1841600a499a933912fe42cc002852306f2071c1b385190a22147c0e482a104ea330c02c85cf17ea48140fa91ab20fe1ddc63e84cf199e1c0c253808311022c7498d80251a4a431a2e7c05900524cd48ed8085199a1bec04490cb266d0a861058005267225fc85985af0a46071c28881c9212e113415081c9038e425c0f985cf152221542118025009208146338aad027e05244d484f91595173e117934919ad0a8629185110392071c84b844d041600a499a897f00b20a843b887730eee1c1c3be8703261a020c0e481c7212e07cc0e2845f0a5e2c6453a88d50846153401284d10ac60814975879f16fa0d5c38e92508543148c28881c9038e425c226820b266a4ce44bf90b3000a0a8412285230a221134002933912fe42cc2d7893f023234142f942a180b207240e3909700520a842e783e51ef60ffc8a18cd48b9f479402c876d0e060214041822f07ca06340e381c518c2063c0ce8c7f19b645940c18ceb093a173c99743e58b5e4d22150c0590392071c84b802919da0a841178cd11aa21bf404183e50ece1c249868c490f76190c67c43e5831a07240e3909719da07141f383e50af611c4997932d093a318c0c1818f1901354683083e70af60ffa150c1c9038e425c67681f3010a2a4442a86fd004a4184024820507ca318c0a48aac841700a4002933912fe42cc2d78523038e14440e4825d04c64cfc37e86fb20c2432c1509205212e113404481c9038e425c3218d07242a33e48d8820b1aa1481629185190a22147c6618059266246ac83f8c7d0f36333a150d33f0df6432c37e826304ba00a4002933912fe42cc122920526aa476c1508ccd01124cde863857d26633dec65e457d87b2071c0e481f526610a868ed83d320c209740148523038e14440e49097089a022468383e70afa16a46a882a1266e31ca9aad06104c609740e381c91982425c67e83d107ce15f42d48d190542319c99bc0b1266d4816122933512fe148c0e38511039201646609097089a481299fd33912fe42cc99f805900ae015466b91ab19094cfe0149335056a021290acccd19f2479463950b3838e072461790b304c6485299bd0610dce04ec1f250b3985e30246908d11266a071c0e490b3242b331c84b8424a16742cc02c80290392071411d91db010a483469f86fd0af61c1c9868c51263e03f414a8cdca167016401481c7039210dc6819097198e08ec603d20d17fb15ec87b497fa67225fc6524befa1664cfa4bfc0050b5e25fc2f385f2951709d4311497f97fa25fc6018bed266e0f6c29181c70a22147c0e4921503e6425c012844d1802012421b8bef0826301c2498a8aa42b001499b92150bee16bc291837906ce144413a840f269f1134310521592fe300c607c643181d2ff64bf8bf918062fb499b80050a460de40e3836f0a22147c0e4822d17ea2ff484b91e5082611346008bef0926301c21b84750f8a0a6c607828516a525fe99b8523038e144428f81c9266a4854117824517ea307c66c8cd1212e4794209844d19aa124c6308cdb086e11d408f897ea42b4cd499b8005242a307c02b934f2696021437d863322761f1461b5353810a43a489d53518c8633fa260c057098244ea90ad335266e00149a787c500520f6c0e381c9242a07cc012804926a2015c04286fd0df64184319913b1a52341c63984371c86104c69d5351a42a07240e383db03e600940248cd919aa318421b93530dfa41847219350a6a700040ce93518826336a90ac02926a2336466a8cbd242a42ce82a90b2a6a300a402b80850dfa1bec84786332276333490a8d06a69f103c99bd33906f2071c1b381c9185e30246908cdd005204341178057266e340c84b8275198e098c49a8119241a15ec98f533780ae08bc0868029086e021437e86fb20c218cc1f3857b0f4a085c99b8c5099e70914679534d983e338c66b8e2b188d4c9e14d9326a69700a40178c26a693176c2f95347a68e0ab4152894aa0eb41d430f5347928e0ae44ab53458b9643da9a1c7350ed60f9a9a0c02d0052307299fc23b24290a8602482a0a67b1904656533b8c82345286ec05921ba4cba99cc64b19394cde13f9326a62b4c546415335822604346155333823e412a715c09f020638aa8f8c23d23e14cc61f88024a65f0164201532d838e01240ae532b8bee43aa790c1c70a22147c0ae8f2102b54c560e381c50972060a8fec20504e9475611981a1010d45760e381c922b934161bc836f039207142ea85db053603f2545c475159521de088843712990b5e16b8a8a800b32a443b836706f209ec29185110a3e00148ea82671a0a47f4020803d08a6124c04a932b19fe4c54088894ca657099c21d8b1b129a4cac0888c68a65711d4650530d813e040c05e51fd800a2fca682c36706f209ec43b8d05000a2fcc8ea8041192a1444291804108a6099c21d803f1522025420f894d2622040c08887bb189d4756291851117da))) (q (q (ReplayFast.packedGroup 6 0xdd437d86330e121eac8f08d3e8e1333743208ce286eb462c60d422da0de1af2070cca90e1208b43d983750e6a001403c8709045a0dd439a80050f6601c403a83790a320dbc28f82491a22322462880e110860a7c69f84cf1a8a0a1c66046ff8bc242021bac2490476331a116c22d17e503862fb870906ea147c3d985e117da47d4124823b1a2231446448cc700b2041c2dd8735000a30bc00c80090052027c875820f05ee0be46368659031e44c413f80e10e161bfc0414bed849233ca384cc59045a2fb439a87c5000a01bc1b7807506f20a6405d8c550e1131665f68735000a08b41bc836f038a46fc2ec85db0baa01ec14d88808e6b011439a4bed845a0f945fa484386f20dbc898928520fd20960d3809a8e6b16ec138820c845b08b4647806b104a00145f68734845b20941168c92904b210c0db8c59104a41fc1f290c29907412c63ec1150009209662c8843104a025c8ae91be98b30244421428b85164524520484386f20dbc288851f1086330c033806b00d20a6463f8c41046208941418c8918fa47941e7841d18b2322c24c8c8308f22d5a661c843038e07140c08c7a97db09c45f6484390863186004803b000925fe0e381c90b2a165c0124843908625fc661806700d601b4988841f02ce146428f8c60998725fc42181670a32147c04d8005022a330c9888417083e31862638f2118c208940014cc3a2ba059c1bc81c70a320dbc28f81c903ea41fc1118025053e0f6c2678003047a1f14652497f9086330c4bf81f52625330e03593129983129c5ac48438b760834138800500ce0dbc1bc806b053202ec42187c518aa023c4ad484390860012630c51f0a22124c28c8167098e336c66b8cd518c2128c23a8193141532060d687af1e01318e06c811698930de41b381c9019e034c0228276986f071c0e481f500f20092613c5ad007243840ff4c1f8a4614440e480d3019a011c2254c1d84520212607c55303b1301e00480fc980301c407e4bfd9a5244ec66c4bef8a72498a58ecfe30785220608f80f890bf14e435e484380d620966528231191d20060e391448f6708bc1248cdc8ed7154c9138fdd216d1d9e3d9814a8afb177c88c420b832e128c90b40bb800a306c081810d1886019c5f94005800a1d9c42180bb0f8a348205dc20b017607d44bf884318561d9c0e381c90bd61eec62781030afa00fc012876b048e33bc83f83cf1a5a34c23b5c3db038e071441287e101321084400876b10b613ac0c1885f02d6321a3b5c47102824cb4634457d908630ac05d87670f76313c081820b03ea25fc2918511089a0de41b382750ed639fc11e8b1d0af900d621b803504c616b443bd34303fd210e32580050176148c288820b03ea25fc22687670f8a306c0888d03086e071c0e488d512fa02540124767993a082c05d8767007e45748504767841602ec3b388430a4614440fa897f089a00141bc836704ea2fbc440887726a2341a5f7c1c7039200942c385950c41210e12e8bed10861daa5f6c03f263922063258c2e9087210c617863f186d210e131864319991dae61582631cfd1d9e05d85db237e001239acc8d0472324a05dc84306ce0de43b38275193a082c002836f0532220405d8c550b9e4c443b9826317da47c439a876b17de42ac9924bef808215f25f6cc51050633723b9ccbd050631122e7c5f722ad02ee440836f06f20a643b983670ece09d410585cf10d2098c05d8cc11122104486345cf8416173c4bfc1c703920f6402080248b9f3274440811106f21dcc1b3876704ea082c29181c70a32144428f81c9089a173c0128b1d2622105c66b8225198522061b7837905321d9c44047738ece0de41b7884305321dcc440cc1f18263074112828315411dce1b7837910860a64291877306ce1d9c13a8c9d041614444bf844d110210dc5f68bef04c621de04a887697df044465e91a9188a174c04f828322e12fb60e381c911a200924bfc36f06f20a640e381c900824574012859712fe18dc62a497fa626211a440ccbf18963354131828315d5210e1b383790ece09d464e820b0a46144460d877d108625fc22693110222220458ec095135324fc05d893491034c44440497fa6220104440cc8d04c615f2421c00506ce0de43b382750416022420e90c68efb0de41b793268ee70d9c1bc876704ea0014291851107b2161c2ca934e8ecf32740e481c7212e148c288844d0416306c0e481c703e600fc0129097192a144428f843710aa323c118822d194a324c20f91e50926328462d847511b5173e1ed8c988afb071c0e4884110860092105c37906de07240e2820b18064cd42be8d290b9e0a6c66c80fd050a1c2608c895a8b9f4ce44bf90b30bb615f41bc836f04464ccc14f457d800a4ce44bf87c521650a8611785d321ed082e150820b038e07249a090972695082e150897f041630a499a8005267242cc2be85c30b96420461b457d80b243dc1ff822f047609143bb8c1f183a308c38191e52356020c60a818f1831082e99c897f2166082c21b857d000a190c3e28d068afb0a840149335041610cc99c897f216600141bc81c706ce072484b82750112190c6668d150476016460342a1841610cc99c897f216600141bc81c706ce07245f684371802425c13a8089181d082e002933912fe42cc10587c5181d082e99a8005267225fc85985af0416) (ReplayFast.packedGroup 6 0x312a1bac64b19fd0c7601c88768103000420f8bf280f733fc0858c4a80a739fc0858c4480a32fcc000c37519320c74040800101c20f6c61b840f00a2014c82580ff00f632541ed8c370392071c01281f3080200bc04286fd20c24c7c2bd83e70866035412e8c27191910062008cd480a70f6c0408c370912015c0298c4689130dbc1ed8081186e0de414c81c9038e014401281f312fe0c74000840f0bb2038431884888803072465e85c50802309a028c31d000232a420783db010230dc070837906de014403982990b961cd424445cb8bb24462244c4890b96190c67f8bfd005e1cc22e5c1c9199a341c0168c27010a097437e80d520c2477a2e2ccbd19aa00b43b291dc863b17140708375000a02ec0288ca9000201f46148029010a1bec319831d00e2335c89d87c51a290c7605d837906de313408c87c51a2a0a7c18e45c5800a01f40398119017603844a04375810200040e38375005200ac2e2934b2682305420c91e5185a308c2e881630606172a2e8c0010b8a0dd4014802b182a4d2c20c8c2d26824794611848f0b971a8c61d45c586ea00b46468ca901020dd401781c904e21bfc06a43758e120dd402c808101c232a42e287350ba2122404286fb21961c2c02c80e1010a1bf48308ca9039243dc3be85cb04ba0354219844923ba341a2e8c0e1038a01c487e80ff0ba1171602c837906de071414d87a501f203fc04286fb0c6617123d2c7a521ee122608984888e1300042ea8bec86eb32a400087c500b2038405d80850df618cc65480010b5e0dd49a487088f4b172c2e98ce28e130fec9a68c55241d1716656913b191d1006219870881030024000837906de10042ed85c501020a7c111477d8dfa1bec84790cb07fe15ec2e581ff1999020604085c50012009c070904b01fe32642e8d3451959171600084010bb62fb2200c401010232a400080e10f8a002466b802719c61df42e58c47020e43da200c0811952000407087c50426009c004877d080231343df8c528803015c08380850df618cc865913b1ef63452040c009000a00042e2841300ae17640228043008e009c0078009002232a42d780e10102100462f8c690226021461386fd0df60974830863323ba44ec219808918e5100602b8045004e038465484010dfa1bec83086332276174408987a524060f9c6628d3b0866309c12e80888f4b01140708ca90af616b410b8c8b1999174673f91e71a391006042918902263472040c05701c232a46328cbf19fe340420081132312130404086fb1a0e342431985f70b3a193468585d10f4a4c7c62545c58002323c20985c48f4716b48e945c78292050448a45c58a3e0024654851923561f1442184c920d910060ce8d01031a063c98a41eb83e60114012400180023292030d06123d20352000c061195207243258001004e00bc01684008003192c00080e103d6171402880730f4633622e2c1eb0c96000499e8cd900ae171c2e247a3989e041c39887aa8b8b0384654837906de15f498f829883d7192c00081eb110201e49918489820e313a0f5c0e100020f6c61b8061008a01e4325807d1952122437e9061211e171444093231cfe47ec0f5448980f202142449323110112260298c4e8287050c100407b80ae323a000c06100fa32a403d8001004e00bc016802b09121bfe2248c948913072406a8271197e317c2dc83f9091210a2200c4010dfd00060708ca90392000432587a301fe033c06685c504ba09c43b68c131cfd1e8e32587a31a19171621990c10801000665485f701c200240218c19000210cc06385c520c24304325840098330114021800901c2097406285c5211e07ac64645c59832071c0e286fd0ee202140438107031a32642e28403093a412c0c18c3f031e310260cc1c9038a016402b805319ae313414a80f280030114021804701c2071406980ff18321bf4042800100b201540c687af190930660708ca9211e30646328cbf0b42080431082dd0b6e342260cd06119521e8c63391b11a3216dc3104c138dde07aa03dc07b022622063208d2890030024825407b80c201ec99d87a381c2171487b470984ba035237fc0d504e239fa200c44919fd01ee6548027005e00b432081c91a0e3334224827101a9018603d806106eb00141bc836f00e20a6c03e81c51101018665485f7000a01ec03780710e1203841ba80611a22337464487a3256e3512030c70900f600140378051001202ec07080610e7a1c043ba808500024d2c014802b031a30a460c8c15100217142008c2c80c30384384807b06ea32a42fb800500de01c495b86ff19ae32140308d1a8dff001403d806f00e203843258cd9190e1e8c6984375800a01c4028827f06ea344466b86ff1d010dd6002805101760dd46178cdd0052174c8ec4375800a014405d864b06e91bfe002805101761cf438080850052306a1bacc2b19b200a43988e8080f71c2403d8d11189a03846148ca923161bec3198f2719ae1bfc99d407b800a014405d80e100f617141ba802921ed0dd62e280e118260dd437d90cb07fd01ee0028051017603846178c510052021437d863300f6322403a8cdd18b3174c3d2407b98a230bc002870900fa059c62c807a991709fc88c4c599c5634fc2f08beda10232a2385cc4522f63332384c36f000a01cc1bc8079053232a42be80e10e12314c3208c508e13)) (q (ReplayFast.packedGroup 6 0x96e12d837ea3d31f5c3958772a3cf3f6c4a151e180de0602144c3ad1fb61d24144874ca3bf019c04d4ff99ff23fd28eec435188147561dd8feaa3a7050484f4fd987763f628d8c5e30d1540f6315903c895b1a0c23084d502de12b2681c6f50fad1ba6374808698c3340c63051a9877640828d1c51d0a1e124a125c24b1aea3a3411b8ea4a33f1b7c3c9500fa01e0f0a3d2c5510f49463636f90628d5314cc8c644778d5211dc356518d8282073a8c5c06700d60a628c4c2c305822b1a8bdc37305da09da677ccef158e0d1c4fb517985822b528b8c6b1073a31fc13b851105f21b228b2c2c1055e2a923d4c3ad0f5144461ce82e52221455e0a092e0a2930fe48f7804704e93f761ce82051fb9412e2eb904b0d15451605a81cca2870e5421f5137872a3fea898c4610f4944ae1db855322563fc26d4cda9047a363a88dc67f176d2e6e3b58b9a9a3b0e5468e4d21815e3482888c26b06fd43fe1128d70a1ef07940378feaa1c31f047ed8856a18f1b5c1e550c3850a3bd2860c03b01351c9639286b897ff2ffc1238c0aa16719bc18350ad80d20602855c37304e9427e1ca8ffb0e464a9284bc15709da06f2842c7af00d2026a83fc46f0a4941be2a883b710ae05bc895506da0da08fc1198e76a0db35cc1138d708497092c11a82331af5092e749824b1ae518e676c8edb0c723b5a347c5d70d1e412e2c285f2a00b019c8c64f2787663c9a801c069030d0c8e3a583229fbb00ec13a4f6b853e465c14c4f6980d64282793c62b19523f747f84f218a9e3132787c3bd1ff93c0626b90049d0305a41904e2b8aa642da6edc53508721af26ebd13120d6087403a84ca9acb0e2435d4d638cf6250a144c2890d99059680581649aa31b7c7574d458cda320a69fc047092534ee033806f037534c60d881e49a5b417c2654d2983f2335268ac3ab1a2934967f89085181d347629c8d1c9a431bd42444d1d8d7a40bc2444d1b8a124a3a68cc6b504aa0dfa654c553195134563e087cb063231ca688c177234534360b9928085130d74144831e9a17071c1648ffc9a1314e41ca8d03039d341e27981c099b703c466d47558cba138c3aa4d059bb64b447464d03a05e3fd2680cfeb0142329267fc66f061133f6337830a990b15046424cf987520d1458e877299e70c2c615849699df0d0c1a289b099db05fc0f24ceb8bee09da671c37306ca0de46614cdd86e60d941834cdb81de009266cc1e5201a061a66bc259199d1966165865899ab0b240124cd18a820fb46338490999f0a6c65f829e84b710b4217825a999b14442918c1f08a1331e7658e7f04563a3a662c0470855330e80f8dd706fd330602291c0997f01c48504cbd85960dfa654c0db03b131fe1ce8c7e994b07947f5806f01ed326602383f8992710ac8cf8420991301ac10e4c8784a20e74000900304e932161f6844a99070fb427c849698ff09dc63ec2e506fd31ce3af83c28c0309543004c6982de15440eb4c678a36112a632c6072589318629c92e698bf3ffc29c902f25cd315611d920c98a70ec494144c1845e1302628c05723a9313e29f9290989b0ed494a4c4b8aa6494a623c38d24a1311601b909e988704b40c3405d80ba45e2609c3911825250e2a9894290af0ec442b4489872a1222620c03923b930fe032920e987700dc8d84c3780d24442617c5b5041d30b61dd87ce88033dac349869b0d323da2108c5bb04210bbe177840086eb16f41ba4c2b809a3c3a614c39b258d308e026911a98330edc7f08fdb1831306e1dd92f49833154c4a181d70cf6059c2644c158a56115c2b24c138a6e4c225fec55709ee15ca5f6c5370786403c984497f8a5e0e34272856320ba4c0a4a1c3b70d9d22061ca85390e3a3f9c0e7926d1fe921de2988141072a073a42bc54f2469210e29992e68633154c7f08fdb03ae0c64367443f8a6e10fa3f3c54b0ac51f862a487ab8a5e158a3d2d0ad03ad1df61b6836104ed1d9e04f80310ecd1dce2a8816b03ad1cc62a68565214e1e743148fe122121c2e06c81d88e13158c37fd0a30d9d1b1e14d829f014249822e8c3892491122629c81d0888b186c363443f816a0742108c04504e20842192c43f088a1492191c32506b60c8a200c12923f10f8602b8e8086eb012c1f0436f807216b41f4431d80d2049c0d3818683d735941128d6281c3071c0e481ea810316dc89b405380de03f2028c4a115a500060008bf300a2014c03dc06718f9014e02880e1011e31840e381c90ba20dbc0fa9305108e323c1418c4280a331840708ca9038e0724028800521fe033424484330892097403d81f5004a320c02987e080f7014400281c521fa01440028c611952122487f84490392033412e843301c20de40e3836f0532014c03d87730fca1f9c012407b81c232a46308051000a43fc21984490392033412e831d0102105c1ba8d0280a701ec040805280a3318402880e11952146428f806d00d602440338069098e100405d90ff0912112418e800288030dbc1bc8299038a24dc4878925128605ac63f828318810c760e480cd04ba43fc21980e1080202062d6831c80a3014420a80808b97032430e45c582d231ea040c08101c2071c0e4805118c24ce468885c50b9633740fa85d190ae00922e5c5c52376320c62845c580d6019c66e91bb18a112260e482710199100667e8cd52376) (ReplayFast.packedGroup 6 0x4f0e06d93c2a82b40bc858541387521dcaa08c71d091202bc1ce827b06e62202a07c0130012033283cd0790ac94fa62a6871b0e3a3f843cf81d90216159264cc449193137768d684c49ac34fa46b081131bb910362068498a81b0e7c36453d5a7aa1f5a37fc6ff0ac9502e2a592aaa8130dac1b08306a80f10ec6dd540582560572a01c225047636429fcc1f327f1500627c8428a7ff0eac85353fd814e0dfa8dac373199d33d623391b497db0e445f64bff97fe09141248cf4a7f70e1c0e853f983ee09da5a9c52b0a522d4a9fbc6030001471623591c492db4bec4b653f58b6216d418353f3a7e627cc26d8bc8a7e7138426989f4a2f70e748bd53f190820adc4274f03873e19ac36447098a961c226c9c5450895361e7818d93044a361a781c23b045e3c0a9f7c387262d4fb60638024a36b0b248da53eb8b7648428e2c2c923894fa6083810b1aed4f9e5a2843f12ad4f9638e81d0a7c71c74609524d873a493264cc5b919314f061b5836106194ba6164830c9b6300f41864d5da7820d0c19a8a1a820b0d8418241019b6204140808dba941713945054101820235da082c1050212357283cd07903ad36c66ee8db1021e358263ec54d25d2075a505c4d909be282a178c2f118f94f864d28335134d4f7e2de866ea7bb4f746dd810d1aed4f7608881131ab94f6e1b9836506194f660bc84f3098d335680f8cd506fd4f5e14382831d2d4f563bc8564a7a716342c0866ea16707cc0fc859b0b1242ca9e8c5d1071240429e7c54d03b14f3626f89aca79715341d493c98aca41e40ec53c7846230fa9dfc4e5277d4f1658e81d8a7870ecc98553c1943a0cdc52d53bf89be27ca9dec4d913854bae2a683a925d51936184864d19ff47c467f538d8ef2159a73dc0131cf5058e00a800902c549ae195926a90bf0e5438e8fe70912217c057938ca72319849c853bb989a40a463253b98a6e311a9dbd0290d794ed638d8c46a7670b1c9cf445587c243a422a53b18b7e19c29d7c06f03054e9e9d391e0a42b002c90a53ad8016002407a53aba66a400a9d4c03f01354e9e00d801501e549ee167837e8cab04b432a82cea45b0e34299922c9d033a0493d53a58be2490692086ac875b093c1d653a3a1c23ffa9b1c32b076a49aa676c55919d949461cc83b926c545968c4925124e245929d0c38d24011b4e1d886d299530ed465450cf87121af2740c38f051138ae2f190ce8e5338ac394874b1d014e7e127838b0dd93a063408e80a73b1dac5b84e81858e0cb474046bf871e1afa9cdc38b240147a61db91e924f94e668199198888b0e84222539787420dfa812c38d20494e562a083ed08a54e4e2dd861ca7230e3499b9354a71f006c00a80f686430cb4190538d8c0609e2328c6510ce141368268c46a6970e549a5538b8cae11ac16753898742186c9999014a0370eac80d42cd8d660b341bf53878036003406750418036033a692cfe11fb6349216fd04105bd4e1636b9270a7070e0c9bc46d38a9e1b4a144c2c705114dce1c39372a70313b424a5259a6aa40bc92c433b8676403c62342db85b631ca99bc149266d4dfe3158b5aa6fb00ec067536f82da4dba9bdc3bb07320f2a144c6810511488629c9220a6f30eac91d53778eae4dd67ed927ca4031a0490047178ba61c5a944c34f1aa148061d8832f058e154c4a18c4b25861f4c06c824d0e964a2414c42e38292198417151f78bb216728cdc043233647da38fd2010e3d4dce1d59025a04a1d6491dc33d07850b6e1ca82da875b0eb4315854f24754dc60219116a6df0ec4343910710ad41d62db9074a6db16ec9b2536b84a240749b4c27726cf01146175365807e083a9b1c251205a1f443938d24a6c31c8c3e59048a6bf404c9aed02924f94d6e2d885f30b1a19c29acc5b504f14d5e31d86bc9ff74a5428d90b885b71c747f38ffb05b63fd265fc5db197d4d561c685330292073a93ac539029249d29a8c759269f0e941e1502d872a14e438e8fe7205934961db8d24a69b00f40ad534ba28640bc6324c69875e31a2630c65f18c14d0e2c08670a68314e49279226a67f440413a533d825a0b3a99dc71d039d4ce60268f1ca66f41341715335801a005404d533384f609dc998c045239d4cbe28a844ca65b0ef41e4511b8d02446a8f3d1e70ead4c9e004815ca64b4c3c8755323853e0a6c03890fc9efb1a347be431987620c6438d531f8aa60edc0eb531d873e19b42a186c8981f0edc607531b87ee0564838531587da1504229851b09314c4e942803f06094c462d893098cde4c162c685f2a5cf0e5c87952e18c463bc2963c40508514b162da85b106154ade31480d905394a962758465252b0fb4838529180ea0a72947c1f703ea0a6a7efcff1076e154c7ef5285860a47c410649c5938a28dc3b58b0a8da71a1c36947cd8d6a1f32941c46509d649b62a083ed0921498e2d785f324c3162c30f431b9fb60c6c3148ff086370ebc7f08fdb181e0c6c06c874d049a0a7a929d23500ea0a6218dc3b10aa6250c18d81d6997b1acc65e525185820aec54b5235853e088414c50958a8242526b8cd7b1ae608ac6b85215801203da5f4c4e317d1483e38e92e6a41b193481d866ea40b11942758494a4071e3425452018e32068a46ec8dd11be00928fdd1f124020c128fcc7c1249147c618285bf061144c62a884d72261)))) (q (q (q (ReplayFast.packedGroup 6 0x112e69786930d3e34cc25b8d1e836b327c35a866321ea112c61281b50c9234f20dac44b184a198c0da837b06d219f430280af04f61a1401f903304191a16322948c8cfb1ad41bd83710c5a03ec2f082988c0b06d41fd87bb0cfa1a14124824717f618146694685846206d2302c067022a18149d4467d84623082331c643089630943248d4a8c0b06dc21041b5992e112c1e986b50d661ac40f981b5006e198c2d286850b6a1d9421a8acf10aa21441f3859d0ec6170c2ea85d70c7618146aa867d0dc91d9634285b50cc616940da8037026a112c3b2947f08e2468c1f493b10eda33c4381885b083e301242dc05929111d9609a850f0d62147424c885a8d0b198c0da81350896143c358851d0d0a16fc24c87650c8a216e697847915ba181c56547659a46350c21a847915951a1633185a5036a00dc22583d30d6a1acc35881f30eca348c21a8acf10aa21441f386050b3a1d8c31d85c30c66350437290eb0bba337c6a3868522991d96323866388961ad435886632726349a331c663290e06d409a86632346112c1fd84230842309442d4663836a112c4328c0d0c96198c5f885a908f2309469e885b0ec9309635a86b12725303635986b128e121960da81350896143c28e84990b7e4ec443284eb181a305e33f8ad2981b16fc35a86b10c3a34f48b98eee90cb1ad4358863f0c3a353c67b8d4b0dae1a6c8d791b31ddd06d62258c9f036a198e21b8ac8836b327c33191f30a3a143c0da849108961ac44328c0d09ea191436b8d48981b219460691e30b76192c69e4c0da3e62fc44328c0d0e6a305a606ccf70d4234f25f8cd4d0e6a30f2432c47123e6219420f8c250eca1cd42d48d4c8ecb309439a8c0d00b200bc8ac81130ec921962da86b50d661ac40f9843510aa13ac27a859d159a175c33f86d71ab506d664f866323e6112c35a86b117e210d421b81b50b6a219430e885b8b6a1ad435981f31a9a216c2ce85db0baa33843df8d4a90b7216c20f84731a7121962da91f30d6a1acc35881f3184a1cd46a68c0d0b5201640178113010a1bf483083e9268a352c2ea859d0cba2192612c5b50d6a1ac430e8c34836b10dc21a91f3036a305c8f9873519ee51b469e4c17984a30f43508c30836b0fec17b81b508412fc6331844b15962fc460b82f70369305e22586b1159e1974331844b0d6247cc35a8c171a8619149c98d4c982f33ec42a86b50d6607cc2da859d0bb6175c6748d57062e2ae25f8c44b0d622b3c298885507f61ad435985170a3a07cc21085b50b3a175c2628ab90cba2b341d8877e8cc7112c6358c1717e2198c56586b1159e4ec486b4bf198d6305c225850f0a3a12648d185bf18ea2fc46374c17886a10dc6388735182d31d62758acd22e619fc63c4bf18d6a1ac4322861d18e1198e2258c6b0cc61acc358866f18d60fec35a86b306d20ddc0f98309041e004401f80450b3a2fc42128c1723b6175463a466386d2143c35883770a3a16ec2df91f118e231dc24c843515962b3c3318aaca91b0924606548b80b200aca44c19b010d521e2df9486a3c701248f154878d661ac48f991a30cdd521635886d688971484287844d0e6a112a68bc6431a2d52068fb94809aa735543498d52a3ef07cc2da91f68edf1dbc1fe42118606084225bc6b3096d46c635991b0a907192c60244b78bc612dc34453b18d661ac417c93b0a903168c2ef8d410c86348a8fbc6b50d660f6c8fb547f8d661ac4337547d8d4234baa3dc5c10d661ac4a3cc4870cdd51de33f8b3e916f19fc45b5475898e1a32a39cd330d3633c2695c6411a5551c62df866ea8df160434445a38d6a1acc0f983d90b8216721f1c5a308e610d41f1546d8d4235328a8c39b22a151ae13281fea8d3115c303822c9303182c3048980a8cf35c412182371ced1c7e0a0871f0d5150fe1d5852d287d519626f85290fcd518e31590a6a8c30e4c304822ca8bf0e6481647b18e3a3f9c3bc87b11fe9517619a934ea8b7155c1dd81e48f8716b43e1533185f24cc28c1c029045e460a60ec02d183943c62e990f0a8b339e474682291ae9080e01c8202a8af1f447f38beea7ab4f5495554558a7612426c8c2271b21514e2a685652146250aa28c51b0a1a124237fc54b0dfd513e2a084908f871f0c1f5544d80d6088a993c015264d512e0648278a893182c54c544789ca159a676c3bb19d951167008e071c1208ec20f8d66a88705a41d78c7ca2a31b543624fe98a7613a47f44773988e45443b95441858e4dba967c349259d50fe1c487e70e121e7c3d38fe70ebe359434b83c2a87b157436f46698c2a19a4364523b870648eaa1dc55d28731b7c222543789b21ab23a9c24f0ea63132a1ac54909b2158aa19c38d039d50c60388c32895f19fc257542f876a1c22256c5510959451629b91449a8b055c6a24d0d829e34325fec53b17f950b62d89348a6070e34981542b86f20004301836704f54a3e0168e7e8e630edc3984e7d80de39f2068c03901a11b1e94786c68eff153c3bf52c387624b0a13ec06f04f91ce60328738845b14b4116542987ea33d4012542787622ce2a0cc38728310b360e382cc90570ed441550a58a9642942b15423a84603529dec4e527795096272898ea847006c0ae542187220742a0fc3a306fd5076009800901a9506e97d8b00a833403c0e851c5829a4712a0bc5bd07f1) (ReplayFast.packedGroup 6 0x161c0088023099e083473f44cf899e099443e44cf987a16542c3862100463e9498783df8c823eb2145c54b25e5008e00f8c0d11f1007e00f86d508f1007e635858f07b6008c00c859907be007c6ad85090ff61894938937b01fa0f3408e868b036e0604267828a8c4b356c29f853b0b0e1664337853d0b2a00441ec801f0c4a035443c88871ba23e347e68437186223fa3fdcd5b0a7a007c00880cf0a7e14246ed87fb18e9376e00c801f24e203dc85f87f29ab715d42aa858f0b321a2445b8efc8517163c2cc868924e20a2a6abc0c908991fee2c7859918d613c434485950b0e187c3fd8879116e3bba6aac62b11290a2e45b80190b1e088c00f80fd261e3f4473a8df905163d626a9d4031cfd353e81490b090573fc441586d09a9b14bc8524d4b8a9625fa6a4c3b1214d32466489302902303b44084d2ba76e3fc2479c0af023523ae21b84351b811c7e47988eb102a20e4461834502d61c7a472c5950b0e34ac31048878b2a161c30f853d1f5e21e643c88870c162392399c7330001351e75894071d99350e9f2879e916f1a0445b4d41876e429269ec36521e534e68cb88da9a674bbc6094d2f836a0dec1b482769a57151430f4d2787123192691d4131fc64c5a38fc3870e3d347e85783c29a2f4f8c3cf4d1381320472687c54d107133ee79782251ead33de2a0849899e314cc330900699d3073c38e8ce58eb2207a670c6611c1d334e9aa927f08fd33161d5838326ee4de265cc681066e085479d4ca78cfe409c4a14c9f9e1208bc6c54c9b87ba0f6430d80c920a5325e2ac93d8992b02640e14c798a86124a63acc7518f2150c23c4c91a0ba159a63cc023002205747098815028223aa63bc3b5214931d665d8cb9201531c6836945898df11642b24c398d9e3096851856091ab14fc35883dd07be2352602c555098923560e288d490f3181c304887897ff1a4c7194bfb8aaa131a394c3af0e5124261dd91fe92071ac436c48df8c5a0a7246dc3b921b1169e2d3946a91ab155c2924865877a4bd23e1c0390f8521462a683af20f111e623c88fe903717cc2104811877a3faa3fdc53d25f91fde0a08e068f6f2ffc89b46eda82a304a353c1ef03e21bb221ec539087a2fba23cc8110ff61fdc48187b70d4e1adc84f89030b0e166423c866f1da11fde35387f7193a327c4848ed48fef204401180110fee0f6c1ec84230132057421087b70d4e3b24428881b0b1e0f6c7028ebf032638c48df91ab1d9a3a3c2d280650ba613748a08c448fef219461c88110fee236a432c5990d6e20442c3866f0f6e214432e8edc8fef4d2c3fb481190ca1fec40848658ff6219447c47fb8d4e14e43fd88df11aa0f643cf871d1fce12245f780af0c06113a46fc7b711be1e7c38e8fe7091210ec5f748df8d4e14e43fdc5670aca151c2a6854907b60f7c41c88f309ca4f6440a47b78d4e0f6475846a78ff61a9c63583d90f6e237c4818c971d7a3254484c56d0ad6402a46fcc6b0d4e204627a88f88f6f1adc2c3859908e219bc1ec865d1d711a9e63584d10a721a9c610879f184a13cc27588eb23a62052353cc6b0a7220443cf87b70d4e237a42dc3970795204638e8fe707b224223fdcc6b0a720f6460287fb10b6204446f879f0e3a3f9c484c48917de02bc301844f1819237e2688c2509d623aa42dcc6b09ea30e446d48119206237c2a0885a8ff730145fd879f0f6e1a9e4088c6b23a61a9c27988148d4f197463584d10a720f6c1ec8c250ff6242421285eb0cfe1a9a612cc250ac5204663584fb1872474c408481f87560f0a3fdd1d30ff6026440f4c6b87b20f6c2108c3d8b1e161c2f94c398a7a216a3fdd1790ff530d621c8eb49863197446d4c258a9223ca610c39518231c747f38ddb0911303622b88d4980b10dc21a8d1c97ff40bc5f74bfb8e3a3f9c89b84791fe921961ec83df0a7621942498bf18cb604d4684486587b20f7ca2a485b87ba0f6497e844d0c0621560578d1c90a311cc23a8d0887d711e41f54825807633123b2c5810b16188239ccab10282268a10cd18704311b960d690028d3f0e4c304852d0d791a4e3498e2f094a3b1a349c4a3094238ea342c53b0ae119f61e683c907361b5a2d1c23d04723a921bec53f22a106d633e837d1a3e06d42d193390d2633c417c8d2f0d3e1a5434246938d3a1a94342cd330bae348a33ec68506fa19f46914685883206d233ec67d06fa33c4a3e947b036919f61be81b50cfa1064691467d8cfa0df40da8d3326720be43498d2e8cfb06d42d185dd0bae0df46958d228cc70e548088bee86fb192c1be81b5083a329a1bec37d036a168c32594811a26175468b437d8cc606d42d1837d0d6a0f6435985c121d6176c33e8bff0c96192469e8d410e6a476c618467d836a4ce417c837d0b46176c65381b50b460df42f286b507b21acc2e090eb0c7e354a331c1b506fa168c2ed864b18150df60da85a306fa520c3218c0b0baa30421bec649036a168c089864b0c8619f46a08d4b19ca0df4331467d836a168c2e185d51a7a337c39a8c310052439425b46638e6a175c3318d5500521ce2331c7bf18710df61178ce4836b06d48fb8ca70c960df2302c069104906d60da8c9a896f08bc086805723b1112e1188c9086fb06d468791f71a46112c0da8d0f23ee348c1ed86b50a420df428b850f03e616fc71593b128e5)) (q (ReplayFast.packedGroup 6 0x158c82e942084cf0994007801d002e07dc0fc839b06fe001406a85110002180c36485230b12166c33a83ed1b2509962c4859b215e3cbc6e3886b04ca0e5c1e382670ce241dc62b90b51c5204fc8754c57a0ee43643048e0084cf3cbc6e38265072e41dc43590af0b1207d42cd81f3036e19c413390d71d1a125c20e90c884cf16242cd8671001e07cc00e826701320332132c86b215e07dc0fc837f03e60994646486b9b8e07dc00b802103f221ac1a48397100a21cc1bf81c5104e06042e2486b9b8e3cbc2c481f5001e07dc00b859b03f233ec1bf8005234619c408a829910d64394673828318ad33ee2c4859b078e19c48728cfb108141de00780210366056a67dc1f503e633ea6e3c5910b12371c2f981f503e641da6e3cdc703e607d42c38fbb8b2216242f94e0183e638044534dc7a15e1824431426784ce09946e34f2fa15e3eec8a0839723663cba700c13f1c013cbe2c481f50b3607cc3388c9f1082099479751b383ea07cc87290d704ca363c1178f0c9c030994700514187963eee85781f703f23eec1bf81f303ea2fd4646826510813eee1e3914103e607d46384e8d9f76197c746514190c618244204c9fa282327a8d8c0ed053142be000901f215e46962c8858903ea07cc2f990c8a15f21041cb83811092218c29c90af0e461f2c32f86bea15f218c29c85970b1207cc0e8861f215d468e0078017003a0334002519783ee07e41cc93f927ee0dfa8c3c61b07424fe28a8c3bb0736407a8a0c23b044a365a405c149101544c629e92669ae3519c6b88e9304523a0a87cc32910be4d4287ac54f2556217c3e8433b871a0cea875c609114d4396437865f11094366405865f1041435e424865f10c542d63048820a15f099c1318e849f77229c33089049d1b19744504e799cf208947464321858e0c827bbc66d238d3d9e2ec9184930326047b386951eed260634b869d1f7525364c0894d0c0e254a6a1c3571a85428e22e891ca13f115c4fd429f853e376c14c5083a0da48d283cd45f0f3d41de2c38840a0db004c00480cea0a70eec9694ff782de0cbc34183af1fed2c7658e81d6a05f14dc05a94188d333ab475186991d49409e2ab8eb88f9f0ef43e7501182d6136c63e500f877a03b40f0500b8b62419a803c46b02fa1322800c3ab068a3fb693e87210e613f8ea2d8f351859206e1288299203a206c13a4ce9870e33a27e6c3ab070614e419d4faf8e3a3f9c8004fad870e0d14354d00f0d51334e299814919a53e760b5913084df46ac82f842084d709ac137837e9f1b025c04880249f1308bc89d4f57805e015c9944f358142010c0084f1d98564fac22745f78bee177c2ce4f039da637940848d829dfb14a42b14767a26e1d9c2444ed18aaa469275cc53d0ae939d60238c9907f216f43644e2f8bf20294218401180223fb2676c01119d938ae00894289bf300447814d29802234a266ac01119a934460088d1099b7004466d4cc38022330a671c01119c51b1e00886c681c300440704ddb80224caa0bfc01102fd374600890768cd700443354dcd80224a4a13ec01104f9372e00890f89b93004485a459d80221672012c0110049356e0168055010d2e0e28b851d236251d2305c60b0c12181c57a460b9706182c57f471783421c5a6aac5af0c39343e2d7861e983b015c60e4bf7836a08f41248bf699bf1acc35885bd28f1326e11e822519bd20a641188290546209a25bc285005212da545c1b506f614841b4850f0d6211345454c758c562d62637c435157131ae1d483870a5e4fa40e84c3d86e60d941824bcf809a30ac8e58f1c9797004406093ec955738b46ba818f1c0523e647c89a7067a268a47cc341068a2aaa39cc13f0e711fee9f987fa903700442dd932a8877004407080048873206c21c8dcb086a372221cc43908763e1240dcf9d1b9a10dc7c447fb97962f3c26b89f68eff1dfc6bd822f1d251dfe12482311ae50f6e1ac83c287b30cf440d401180221dfc3fd401187b20eac3bf88f9002231ac26884f307b530c62538ec0981b14bc3f3c7e70f3a3f6c95648d58ebe20561c3945c8eff004427d8c6a8e3f02d46dd44798cba14c43bf4011902a23e463584d1002213d4277847911aa1c7a47fc52f0fcd230e2728345103714bc40d489581da0ef48394839877a48a2415c5591021206e3f387f38f4e1d7c398c387103d0f6600888c2803f3a840cd8e0480333bdc3218ed480230f6441c80191036007c47c83d91a1e15943ce87f30032206c00f88f90e6200423f9cfdb1aaa20aa00cc0190022007c3f988f887b30064008801f11f20f643f9cc0d193611e21ecc019003e23e42a5852f0aca1e747ed8c4d07b2225200cc0190fe522c61ab81d0902b2054272852f25f622c2472c79d1fb622de2a58c4c910f1394648401980224c3c443801910f1221e00f88f90a5e225400f88f910fb11742c7c3b528c50066008930f0b1e00641dc8251199d00662c78019044521e61dc903e9037007c3fdc52f11f11ef62a58c6e8ea7309494f462587221aa22ccc67f1f791656907879e8b0f1ef411c823d044a3cd2267c3b50ea50f76692908287b722dc3844011802221f21ecd30f0b1e03b472391f50539004600883dd015e163c2c383db07b2206c268801f11f214bc1c881d10e3a1e7c3f343dd87ba0f6422688e5089d008e27285628023) (ReplayFast.packedGroup 6 0x1fba41dc62f117d20b615c88408ff320a441347f591221fbe29b94188fd313ec2bb462f8b2216240fa81f30c5e1fa42f987ef078a161a3f4c6b10fd218bc36a839b0772097c9fc861b108e218442688530c5614bc22b8d488fdf1ac43f4d19704bd18be3f492570b2e1644317858903ea166c0f9868b0be61fbc3408f311eb208ac7e447ef911618ac7e247e9a4ae165c2c8862f1dee18ac42347dd819e20b435885970b22003c00e839b10761f7445087f90a5e0edc3f4901f0a462294314862f214a429c44684df08ae03343fa90b90fdd22961cd882d03ea07dc64d862b05361f923f4c5970b22166c1dc91050fca1fa4345903c91431b54416839b0d6216440fb859b03f21fa434586811ab20dfc1dc87e504fe165c2c8862b0c5e3bda44ec54d1952117437b482d81fe20b4067488d8772465a442cdd9050a378243fc2c3055e2232435c38d087d0ace9f882bd056621d2133c3351099033e007801d10fe033c133482d905a21aa43fc1f703e621ac13383a104e921ae0fb81f3073609d412f483b838a1ac48a8482d81fe003c00e80cd019f461c067482183620d4a402c3870a6e073a3a0c89f0d130a8c452889d060f2054180d2a10ead0bd63ab8fdb28150a8e00780210d12198c18084e902ba0bd415184e91d1a16242cd866f1c1d0bd618386630d120c04274886b0b12166c3378021001e05740fc81f305ea0c32183c6630d120c04274886b064e20841d5880486031d04180882d10760f04183836111dd21ae2c4800f0042166c0f9815d19f920ee18086630d12162400780210b3620ea416c3010cc61a242c4800f0042166c416883b8ce2056c7f48e8d18c520b6180874119190c063a086630d1220841a2882d060242cc29d8465075615541c383c319421d5a180c6890cc61d044108345105a0e741808884905b20842c4800f0042166c338815b114e3fa409f8e8d1c2d0c061b483670cc620841a28689075615545f686a911c2241429e846506021492402c6a912091d0634488fb07560c9c1c383c310d61d6432d871d1fce44dc09a8fe9248e239a225c65b08950bd61ce82f305ea3fa415c880523a621fa331c689195a1a24450882d0e820c9c27883870b12166c337883b120a14e433183c32832180c3ac80af0e3a073c09a8c5710fe1bb489888d6907716242cd866f0d1222844168741064e0e1c29983c30eb21c740e7813518ae22ec34488a1064e4f443a0c3a325ea1d02416c327195a3a341c3882d120a21ac1d183a925ea20ea416c387105a229c9aa93910e3a0d6c8f6482d870e21ac92c83a307524bd44164cad89e244a2450c8a10d1213c42c4859b0ce216442c485f30f5932868818c19107922864508361073a0f044774c9b83ee07e46568caf06fd32361ce83068fb70b0c3ed4c638546342262bc1f903e645f2477c1f503ee099498c829a860f07e40f9830717e20c1245dc8850562218a45ac55703c922860fc81f3114121ce1d58fec8d13166c2c88689075621cc39887571fb623ba439c3ab03e60cd445d88b50cfe49f487a87d110e61c747448263091123be93e88ee91eb14f48814301801e00841f6929528a20c040ad48b38eae3f847ed882891430c140ab90b29133416ca1a489789de15da444c6850a7648ba441c3a5074e1d041e3888a90df14b46b2486b9ff20f0a42cc4e525f521261c3880a8d530e1c3544829981e4adc7f8481789be3bf2405c54d0a5e0f0ca0c8757015e3f8463181d890133f9c96b474187520e9441746378a5a158a225c1351fd10f1e0fa81f7077a46c2195c54b0da1072e05981ca85c3138477e42a38546202c40b42a3828204fc450426784ce0b0c15c87e284cf1fac15d887484cb099443482b91119099615282ad10e9097e2cd82650b221a2c133825f07720eec1d181f5002e00841708349030220a42a982a3108e1ffc34081691c9a0a0c14292bc854707d40f98681054620240b48e49044a3932151c1f50546085440281691c990b86132859b0b221a2c13383b903ea0b841528cb910810b860fa81f3108e1a0419b8f3b044a3c5a133c26507722164439425f84ca0ee41dd88290aa6097c13283b90746099c434888911160e2c163884703fa0cac17087411fb648c4445426788960f1c13283a304ce21bc151884884cf154c133444b84ca0e8c2a9872703b20ee42cb859103ea18dc9eb43c790e60a8c4264267858e4e7c133425f8cb609941dc83a3078e0df412f886f10e621a4441854b04cf49ac420425f878e166c13285910d16196c1be83b907460d84225825f0d8a149c2a1854b04ce2274450868109be1c22133c38b0cc2225c13388b284bf0ee432d837d08960f1412f8859854a222a12fc54b03e6097c152888884bf1a041c5832f2586097c78b444b854a22621e3c265077243941e3844b0c060eec42c886b0aa6515c919444b8b36164434583b9078e1824225486b8cbe227242cc65f1059208e1c5826688973bbc32f868111390f1e152889a84cf093c96142659f760994133884d0b3616443458681196d099e0fa81f30896326c6644265801e07dc00b81f9003a09941cd837f000200148d1860301aa30a4133931d078e005c00086030a46146428f81c50042364c04c8411083606042638ca1141623d21e3c017000a02bc0e281f503e62fd4411885910c221042a684df0a66))) (q (q (ReplayFast.packedGroup 6 0x1f401791ab1c7601540198e8923ca452c8f98ead00e23be40ca8f030b52020c37e906107ce018621a84371dde1cd46e24033847600cc76991ab1c76015401a8ebb005e12740308de50f763bd40899345091a3b1a030c0351d7600bc2ed8109010a1bf483091dd237e3bba019c0351d7602f48f28e890b5a00e48d58e3b0066360c20f81b31dbe105c763806307fa1dc483083e9099a11c48b08ef880673b4c01a8ebb017a479474485ad007246ac71d805501a2379411d8033022602146138dc50dfa0974050804300c10346769807d01b2042408e823b128102f605e905f1d8d02f665f8ead2386360c1228d8300b200d475d802f1e061dbc042403583fe3ba401a841d1b05027617d8350806b07fc77480d1006a07fc77483e11d1247947568cb50096169c71d91ab1d3608cc02b81ed024e106476f81a103e604d465b83d30b8237940378f350022371404e80a9005248243748717242e1bf437d849d093e1c1c319914d06260c440c5812503be12148f784331da6043c05e8391049e0d7a2e0c3e11d1207fc77480350b4e38ec8d58e9b08323b7c8f28ead0466068462c810724161cf22d3c03503fe3ba420c8edf07c23a248f28ead034201f40b381c10b4e132c3498245135d169e0ff840f1dd115f63518ef887c30a840ff8ee908323b7c2078ec7235638ec349823b032e01643b78d5a805b00b474442a1805a3a6a105c5c123c5022607b81dd27f900d639780d11da600d46f2805f1c22042c1fd841d0832360c76f802b0542067474d80830df6432c1fe91ab0d2500d6708808900de019c03980711c76360c7638e9b005608bc1058034811300d42078ec7083a360c8a58e9b1c220674015822f00ae021c37d90cb1ef500d620c8ede805b00d46c1802d1d8e3b4c32584171dd100d601a8ee907c23aec2d68057044a3b4c08987e51eae309c77a8433086a09740448eee806b00b47638647006a1904777827f0afa3bd21f0c72f005a03462078ec6806b015c11283e10c660342016c02d006a360a016ced3005a1cbc2e98065044a1efc0898ef5183a175437e86fb211e18cc2d3821719163bba397cee903ff192c7694035806a3b4a068c02d0b421bec3978085057607fa01ac0350c963ba201ac2252376379401a8dc50076390408a872f0ec603443f54035844a00d43f5c41d1d751f960898c1d21d20eb23dcc52d0cbe1ee482447e3801a00240c347df838e3734a1547db88ae4ffa3a0c09903811a2619e801c8cc714bc1d4854d09ca158c63e879f0e3a198c334c3870039198e0c88fd4895f153c257426b836a09aa317c4ed1eed18162a592ac8b2f05246784589838a3c3a1f5c03707d5110e02b9182878f0cb4a2043ad80ae3e221c0c03d0c090dee2748ed085e3156480342d98a8a19a2101c5ad040507de1b681f685ab110c71742b38b6a4d92155c1b519910a9e87b8cd882cb1ac40b242a387160eb2140c36b236909960da9110806700cc62a41f9836a0bc20fbc37b19c507d68f98278819f117492a8021a5361e7200ecd1f0ac5005e1d0861b24b5003e15981f703f2003c00b839927f2180c000801d04ca09ca00ec01d1136033c15787fc803b07dc0f9839904ea02bc9fc86031a39005e00782b303ee07cc00e93f904f23f5c1c083a1015e1d0400b862f1199005e3a080af0546008415583a7054e0f1c064801710c602bc0fa81f309121c6c39187cb1fea0b5416c874d050239da1e3c7fd0a720cf4a0c40218c5e226a00ec00f056600741e3826500410f1e301800103ee07e4139802180420ab443f87e484e71ac49cb40218fea0e743a082ad03e6226c413888a803b180c159801d015e00841398603000207dc0fc86b10cc5008668e88cc803b0acc0fb81f304ea0acc30183a1119a0e7444f9259118a2fbc3e486f5226e04d429c8c47101a00742cb85890c3900762c4859b0ce2320a007c2b3001e007401083c68c5f14e49b08488878f1fac160884e803b007415940cf87321fd2010c3c71062033c01088cc819f07dc0fc8688804307d40f9885f0fa21c9c414401d83ea4c6443c400f8566007431783c1019e18bc1e081f703e61f8c29c800f0c062fbc3e486f5091202bc13a839d0e82311c3ed400f83ee0f04151800f004207cc13c8fd7015e056c3a084890e461f2c7fa865b0dc2448a344c6b107424fe430180010cc709941bf462f83ea0e1c31787f9078e07dc0fc81f30cc61ac41d0918727f209d441a8603015e14dc000941f2831198e1c381f3078e20f442f8ce48c5f0afc1a287fe803b0acc3ef82bf0c5e213419a888303ee07cc43183a1230e09d44238852802f003c00b8021003a50643f7852f11b918be0f981f70fbe0f1c0fa86b710be1fd4331872706c20e7414c868901b2209c441862e8fbf0afc16187de904f0e1c87c47e385861ff2159c25f10ea210415982a70fc621a412f887510820f1c1c3882703ea0d0c3fcc8b3262d1fd62cb858903ee07cc13a85cb27f11f767678eb7086a3bb2317c82f279e22e2133c55709f615c2132d1a50c5e1f743fc83c71076099c1d1836103ee07cc132918704ea02bc15687f48ff3469441d87f9230e20b23fcd1a51076221413388d107460d840fa81f703e60e1c3f78bed078602bc3ab82751fc23f6c3fc48858b2e164431681f5002e007407e889310c34f5c4424847815e) (ReplayFast.packedGroup 6 0x7a23a7c38328b911361f6945108990f461e888f68e0303a407280248ae714b444c90488a0f1b5422244ab8a7e1b542b9444b9fce1c7489b844b1fe904962aa812489530f9c01283f709251206336901488f71a3401643d3826a1faa1e8c3d1078211f447883d1078211ec36c857709a20f4a23dc7df0aae19cc1e883c108fa14fc133847b07a511f627780d1222615da1e9c3ab07a50ba634682e887a70f5c1e9867f24fa153c901447b89ba141a21ec3ed0e02196c66894510c06215485c43d18fbe155c1e8867308f610f42a788e911e2138c60d8812887b0f443ef90530aae11ec268929711fa0e5421e447b8fbe0f4482988fd0fbe155c339847a887b19cc21e83d707aa1d443a787c118c911ee3c488e8887b14e4299890687a310f43f684a91066155c33988c72456223c1eb83d50a660f44467853f01a2232c2a7923f1e410f4621e87ed095220cc2ab8673118e14cc1e883d708fa203c27d80990cba491c3e38783090204d423d81bb09aa12aa23ec4a91066155c33988c7028214cc1e883d709c6491c869847c8e0f1c748a1443d89521f94460843d107e516c2ab81670ce6241c2998707095220fc2ab83d707a60f5429e929701a21344485854f0f1612ba383c7e5118210f4471845b0f3110f63ef85570e0e1fc494b843d11a51fc626887898a720f441eb92470cba4352383c7df0aae19cca2d81670a721c1c21e88d88e0f19cc1e9853d252e03442688901095e153c3838788887b0f441ea845b08791f963f288c08fd719b47f447e5a0a61f7e25488368f7f13d42b9479987a20f5447e843d11a512ae0bc88ca895312a43cc86d511821efc25487df0956234c3f88c4f057221ea3efc7df0aaa12a429f84ab0ae11f7e2a988f125321f4429b87068f7f12a425582c311821ef636a85768f3312ac2bb470d9fc21cac3ab87d7262e1a749554507903a135440c44a9895223f42a983d707aa14e43a8870d0f821f442838ff48e9f23641ca83d707aa14c43a891f88a4f02640dd45078d2a250a27fc0d9023912a625488fc837f02640df44a9895213fc8d788f089ff141c1eb83d509fe0344293853d0aa61d3c46c87c924c9141e48084ff8aa613fa21ec607087912ae26884ef09f612ac254881c89ff14c428344a98aa20f5c1e9867f0f7a12a2255c4ef09ea13fc3c0879909a2154425587bda0ae1f4c94c4799920214cc3cc44ff89ea13bc26887890f7a13fc255853312011ef627a84ef0f7a154447847bd8f1213441eb83d5095624048e8879989a20f441eb814108f9141e1e883d707aa197491e850689570f5c1e9816b09551dbe13481f88ec70ff40f4472f89ca27c22e8c5d120ba21aa38bc5350f791c1e1ea83d70e191c0e1ca822c8e0315046848ff5026a1f24690912e8c1f183c1af46eb866a0ce419789d8854314fc3644217842e0a82374c04320820572335c52d249e4a7a188c039062119461d58389287e14b41e1869d0d464914a0545f78a9615922e8c52b0f791736117823b1e15170612b80ac8b4f032468d459d81da0a722cdc1152181164611e8200801f003c3ef457d801e3cd22bdc00f1f19133600785f6896f003c7f1449f801e2f2a008c00f0021122e0078cec890b003c7154443801e37e221bc00f1a210ff60078cda82cb003c0b2417f801e05fa1f3c00f1ba10f86007866a875b003c6e6427d801e09f21b7c00f1b910d7e007859c804b003c012431384d60832188c36f0b5a456a045c08b0d890bf62e684b685d708ec6cd425f845e363a0f5c1eb045e08ec6f4400f84be003a0ffc53f04cd003e00781fe85d31a0c01641ff8b22166c0ff88aa84bf0ba412f400f8572003a174c25d001d0a864758db8842f351c4758c3484231174a3041ff8d1607ce340802c83db19fc01641618ba21f047ed92ae824b119427484c882270ef4139410fa0be3772084c5450d9103462779126811319fc93e84dd2481021e1028d28810301dc20540638246016c371406180b6027c3754055808a4402024c2e90ca100b6016872e806b1b0404040338b261882016c0331d3600b40248d8300c600d470891e500a900d676980491b06105c76380331d3600d475d8f7b0ee241840308e4280ab3ab48f9857c809300cc74d804900aa3a242da83ad219a3bd2024c0331d3600b439e87010e7641840198e9b00923ab401a8ebb23ca384461d8ef92662110c6e2404980663a6c01a8ebb005e012439e87010eea314476f84131ef63b1a024c0331d3608cc02b80351d7600bc02487630eda432c3818c51010e021476f818d032a03fc0878e3b08263b1c878849d1cf9012602a8e8900663a6c1198057006a3aec01780491d8e104c76f914f1da63be4044857b0b4a085c0688eee811300d475d83e7188a10d421b8e111dde08446e2404980aa3a240198e9b0466015c01a8ebb005e32d465b8799187e38ec13f81090eee1c0c628948b010e021476f8e11031a03fc024812709163be42d4915908e2058417582fd0112043e0838de4811301bc04493a6821300cc7bd8e9a81a309fc0198e9b0b9e430a02ac2a10067470c02a8032817b16d49a440559da6044c6c14033a386360c8d58e3b00aa00d475d80bd0066384401b80830dfa418461d942d1df102f68e18d83006638440c791ab1c75018e20f8ede8067176c0198f691b0500ce76980351d76)) (q (ReplayFast.packedGroup 6 0x3582676c0010176339e3018c48918f198454146f784ba0e6437b80f9271e48540e285590776340465788c7079233960fc82748def097448482c10a5e1bda63cc46518f1338e27293cc99b706547314cd98b5e4d62669c4050bae132a664c509227d32e6125906b08511bde22e86f683eb186c0fa9014996f10a421185b3219932d66bb822f1d1d32be1dd8c1b195b0d441e44ca98b0a40ea650c6411d9d238e1a493668def2a8437b88e299374bec59d446988d21a2a64bc5e322ed3236020803d0925322e034806d24dd28e652492d71471320e6f181071b0131563b58b9e8f5f1ebc8368c5498d73b5c633c6411db5318e265846920550156828805504ed316606d8b5c98af4da413d4c55a082060211fce7f047e36741148f32847f08fc6c84c518082505a622ce7f188a09041138f42988b3d7c1158f32987709441cc927920a130d67658ea1046a3a3a0c4c1891ace35d40cf8d788437160410d451d8a3e1472119cea11aee08cc747448b891603e21efcc2707be3e92613c63d0c8e3e9a60ec1c720b12fde90e827897e314b42958a0097d3036c4cd4bcd97ee302a5e5c3b90732442446d8bcb206a40cc3e6932497970ee41289235221200544424b7b9c32368c0c78e6291c7163c50b48e184f616ec13a451d8a3a4e2c1bf46bfa08a1afa3a3c7470f4d2366a27830320e1097612e8977287a117476a47b1872a1ec243bc4570b1d1ec63e887b10fad0b86170905d10ed18be2a1862e91372dec53542f588420104214425da87a226c22282f5058609742798ee10a96137c3e188e30e42262a12ed43d1136111417a82c30a5e2364275825c91a3142c63347c382ae4a9212ec43305a20974770861909be4a0c1f687c32549226e161855d0dbe24c476a488782a24a5240cc465098a01dc89947c386063af43e18e8a8ebb4a7c5d445038aba226a17ac50305ea25da1adcbcd26a90bd61ad85030a5e25941c18f1105ea152c49793170eb21d7438e87791faa159409a92a512610bd6281896506b613ac232854b12fe2474579867b05ea23821adc503130625949aa871d0eb23c441ad923a8a0720645e58503110e29ac2a6852f17d21c743cf88d097d321aca198bbb117704d4952488788ba071440c8bcb0a0622ec5e386b108ca15642a18525074213ac2ae888713e2325c57985e30dbe059245dd013176e1f2445d8bba979b1c743cf88168a072f2c40c8bc10a524d5438e879f119e158c330850319a52f2e5ba881988ba206245dc6f510d52066297854b0aca1e743d38fdb0ebe22ea3ccd24709be20620b2c79902c92ede9418bf12549040e297810296f7036c5a34b698a964f52089c25102252ade1a786eb1d5d298e1fa842692e30d3c3758d508b8f171c48f813f12cd24c622b897c921710a421185b307f1241e1d4923a920b15349e4490181b62d5a47dc5fd11ef02a421846eb91f61bac47b48fd89be2d2247dc6eb068a0cf44eb48f793c60d045b448f1979a2dec32e8b7691df0ce455b48eb89ca246a474c2cf0b1a4282473c4df1305238e26f897091c34e0c4b248dd8a16473246cc6190a96158c3d3875f25f625ac328897291af137c498461989be139448f46138c32184c1af48d5985e4ce4213447f8cba11fa469c3ab076a509a3b1c3bd0ec5234622e856488d7006c235921e91770eac91d929f16d505ee0bd88ba919f137c5e048cd8c2e19d2465c4e509be280a463c36d21ee372a462c559077a3fac0f2817d07f9230622c8bba917f137c53648bb82ea009245cc66111674a7c340832f248522be039802491571a04883929e85d70bac78640338b0a00ca453c55326c522965058be9142122865058ec8913f0fb427a842286b70d6c9c8480f901e0a6240eca0b10390c3e0b8830f000d226e36f8ed4913301d441e48938c2e18441af4891a3ce2052447c681173122364c2888b8d1a00b41608874910b40d4167487f90fe2612441d227173121fe16187f090f70b0415d8a9490eb1a0455e47538a961d4a434d36b237e1f142ed887886470c8c3e94863871a074242fd06d21f9215627d929690a713dc34247f18fe22e62427c6811611213634094768e2f1a045d147078e2e1c1c3cf46f78a9a1bdc65443d182660092031c3d100c501861e880608ecf0f443b3400787a2001a371c3d10dc515fe1e8857e8dcf0f4437348478d022eaa10bc2171a8d210621085e3192520fe314901a907b342c0c3483b98ea3bda41bc7f1176d20363f88bb8822314b4406410398d6040c08893ca906b0ee48634833a05a1e7a418c68114c520be968821d00ea391a416cfdb1ac5209e1de87cf03ca05cc1fe481d89fa3b8240cd38d0f91203e096880e9027492482d8816901f01d40c3480d8e061ffe31e93fe8ffb016c06e87f98e3a3f9c3fc46378eae1e743e083c30c6e1a8c43747f987a20e5429c913703a23194091803123ad1c861c492330e4251723f5d31f0fd6303a3fac6d524e11fc634681f28fdb345c60a43198a6e0edc3f7831927f51fae1e8865f00b648848098d090f92048c0a286f502e2122485e871487e30fc497b43d78a82127c1fb912e87ab23543d341bf89f206fa1e8c3d707aa0f4498087d1253e22ba3f2c0ed1a251f7e17c8fd68aa30e1c0b7855116391e662fc90628f171a5435d4789827e0d048044751894a3e0a0f4c55902fe) (q (ReplayFast.packedGroup 6 0xedc80848e79e4228ea3c5c67f285d19461c483ab0a9650fc32886370eb23f6c7f3878b28150c06180945c81c71174978402381c6008c4fd40e381c62c0c01188eb0a5e152c22e882b00324bc447348eb8046038c581882b11d614bc4b64b03804631542978b028fd7404c3e08fe10fd52c0e42c8a5c8b2b16542b34905876e2412473c8e716051c7e83983ad074240d440d45a1902a26e2011c0230b4231cc011871e98e7008c64e852b18e5327600c894e992323ec64884308047008c2ac881101c50c662ae93848047008c18c899a8b93408c67283508633115c011852b0a9a15942e4879c839b0c644f34023839a327422c80230e3f0064069871e993b1e7c38e8023003232d2414cfdb1fc24c7c41481671a5912fea1284be9923096414d460b81ce03ac01240238c16008c2ae86df18430d4c6ae8eae839b152c60a40238aba14ac36f802306a63abc3ce8fe1181e073406c88f2839b1e743cf8fe10e3a4c7c0c881cc867f23e419f911e95cb4bec530460b8c16038c610852b0a962b9464384e525f61fb45174c878d62152c1dc852b0732094427292fb12fe321c5254ae58a562b945334c219842038a643d2e7184b342c8b886030c2e00046438cbd075a03ac14f4c218a9a0ee4011879d0f3e3f84692871d216e09446098b048047153429580228c171adc071855d0dae49c491c83970d6e188c77892210c15304608d811d00760352572c45711cd1b2e2a58c250d9526b61da93b28fe703ec36b8ef681c7038c5a8852f076a27ec25dc62b1a41038e07184bb0a561fcc5048859175d1fce3f984e518421f4467547f38a9614ac60885628bef139426f89c0897f1d4c51740e38fe634e452084bf1a721fcc25d855d0dae17dc071839709ca26b23f9cd390a5615342b2879f1fce12ec57284e50fe52b9669c852b193528e61428e9c935b159c3cf8fe7147226b41cc8cae935b159c3cf871d182632746488ae48bff17fc21849a3935a05244d14c2782a2056401244bb88ae12ec6134cb59826253a613c0190a56152c613856509ca32d2613c0190ace1e7c38e8c271a7314ac2c74cb58f3e1c74295858f1939309e6098aea8bff17fc1bf45f78a5617243ce85f68b933f6c67544bb8976139429585c8897712ec2b3879d1fc2309c06c852b0b1e303c5204c279d9203ec767811d0c82107c76545c98b1e273225dc4bf01f603fc35881c507761564767890903ca03940bf8027012a35dc61384bb1d92232c2a1846507ea149497f84310bf2010c10b44bb893a12ec25c802d1d7e172486e4c27a5a232d2474c00911d122ae1d888aa8aa30ebc2a8444d8a821132189c5bb06251836161860c926319246134789871a1e222d0c45d126116462d0859085d3127417445a9803222322cdc0670b350fae2d483ea99cb408c12883b928560e646724b1d87522c7263fcd2f18fd34ce1d48c7c8e73063439c4d13818a047a334c52f0cd112fe25f88c31a2531261998c48897f427c25f4c11872a30443cf4d2189ca4292689c4bf1a23115c5dd4cfb8c0e433a676cc1316211c4e091806084a7094c12a8430800f1c4c0034ce78be22b0a639c54b1a651fce93289d4897f12fc3f98b5118e627ea64ecc1313691fce29584bf0b1e27342a58565068a1fca639c3a709ca0d142b387a7070e31ca624c387269d12fe5dd852b097d24de0a08b7691cf13943a9485fa53e26e233cc62b12b5183615782bb15d112fe5cb872f25f512c64be860d129d0e16336849884bb0e341c2401984ba006493884b1003209742ae8ced04ba006425892c9183634441dc83992212236c81990351bb6206c62486788963097400c83b9097e0e642ae88e725ce12c46898251126232740fc827510be420a473c25d00320d448114861a06a23ec854881a8cf30ee4128839920a234bc9c3927a8c330004673942a8963071412e801907720e6467d84b083eb4bec48b40c388023ed200cc25d0032306c07c80c309da375c43040c3897e239c0fa4019818603ec00c448b80820fe2061c0c3091613ac6eb448b897e186425f81f58a9614bc2b188e512b5030e25f89370186122c275855d0dae12fc12e83990efe348416c910b254a17cc98e81f5008619e466940c3897e24dc30c80c30917401443040c3897e09742ae877f1a72106465a89312216113c06580c30916218269cce91045e35e2690c9311969323676582311d1d322e6458c8c926f24dc4878d1f876a18ac2728d4c991b323404d48778a5621da442c62b18ed218625f80fb10c2256a37bc8850c6112fe12e84bf24e21bda68dc24904763caa68bd05f0bb6109267ecda51cd2063c711446988d2132a678ccd30be533ae94f89e6910b095467544bf8aba097437b84bf110a33b6964825127121b5a442c25d0dee33b425f92c918360ee4128855d19e24eb486d8c3b2646221467e44bf897e097437b855d221641440659023118a344e885905104a20ee499180cb073209dc36b903322e2083a688d3ad220230ea25fc25d0dee12fc8118ced077209441cc8cf1275a0d440fc933e897f1bdc67684b184ba242407788c50ab20ee40f282510732157436b86b104e60154684861708ca12fc9c584b122923f7421148e9801a23a202ac25107320152684c6c30c22487a67ec3b904a209cc36b4cfb84a2071446280cb19ca0d42678d1091a72) (ReplayFast.packedGroup 6 0x96612c904297db07f45134be9873e4632229cc232576114a5ebc4f907da4bda3c2c5970f0a0b8a187c13b061d0cee29b833a969b02646834ab78cfe490c79049ff86d60dcc165829e931f1a3488d802c90cb0cf41d58bec907f0f9c0dd421397ae2f14109899d0a6a29fc41bc25113fd14d615c8b228427084c41b8535057e2afa41bc2bf15c520b605f83ad02f602340e0471f958e0aa45a64213978a07344ce882d04261c7c53f482d905a20fc432883705d2263a416c0ff04fe0ae405c8335161502e61c383ab0e621d6435380b8905320b441440b98aa60e1c29b83ab0e62506458e8ce90eae02e40918fe100c20762109c3870aa6084c5d6483f857228da109c213066a20fa171c38d05c52a961c6922d0cc24cda50ad22d24fe165a500d2f9213927fe1de8b028e3f403c1de80ed02e605dc38f44ad8d0612b426a8787254d11de2f88476829b05340a9802493672c8c4d3c2a516b5267615f82ad1549264e1528b40931f0ae45854551866a15420f7c1ef03e21d32488c32f1d0123e65f489cc91c3153c33f92db256511fe29f86d50ae91186230847e8fb31a044f443db8c5634aa18fc681065e1724163925e8427154c1d48681066a312c95580d90fa61f6414e874b0ebe084c1ed831e91230e547d7433193660cc44f640df9e42037a430c67f0a9e3c843c692b28b930e34961426b901e09ca0e6ca0704d607342d086d5131d168636a9256839b07342d085c913760a944e445c98b420ae415689b48b4327c44fc8861057216841c387570eb23f8438e8537182620140e880310b91218615c82c31221037e98f8c0f1286048c06f8681061d07360e689f1055a27321f0d15503a1091e3408890839b27ec13583e10a7e073423e888d048e185c2f985d703d9091e1a9899313563b2c1238ea0839b14fc0e686170be6175c8c7802c839b11f4915853f133a15ac27a825111c21ccc4ff86c106a6073420a811d023e03ac24680af018a1cd4430877f28120e8c4d388f90fdd073612888e10e6627fc3588425012a023c430868d1402073407382931a1200942f4846d1125280614b81cd839a046a430c25107421ac4139886120e6039c68481310049218681a88610a4a04c423749ff842e073605781cc933b094429f8353133a23844f986c10f5927ce1d086c9263a4cca4cec421192621042ef85e7133a30d432589bd8c863b924d2d17b266507364cd81cd13e1185e1d086170b621b22470c3a1229239d4470499d934e269419a869893333a9c3238ea4931f03ec4038ef687c309ac29f898f07c1264e22d891c931f3b54321864b1dee175477543e18742418c30886c507c22ada401c9f3029227623d4c42b0bb2108a3a2c9e3066e269a390c9c90586244a135c72104d61b5a390c26b13fe285430392e104d64594390937b133a28544ff92510e8909ae3908a0904d6188c3d489bd10060aec48d48038c122fbc3e08803054a272a401cfdb2456200c4cc47a98e42282413587a890073fc43218ecc8f531bb44df45c9900603fc13f922b131e4c7c3898c0e84d727ec504826b0b92264c9a592650f823f6c3d4891693274d2c48948078c5627322e4ca090c0e347405785c884d727ec504826b24ca1f047ed89cd0f52279a3a2c5530c0e0e549328d1d27761f043e480b9100e3f8437a931f181e1c4c89b426b8c0e00041cc83b904a248ac811832724a20e549328d1d0f8e02bc3a2905119ca09d44c981fb04d6197c818476782461d9a4fcc2b9137926360b381248e431c844c689ff13de27e4161891a93f348ac15689ca931b263467d8a0105860afc487498d8e4226344fc8a1524560ab44ea498d8e4227c493287cb0ebe1cc41568cef24562732390c98d0e4133ee4fc82c3124528069a58918931b28044cb82bf131928064f38a0913e214d629a83891a2a33ea390ca0113de27944cc85530e41353634187b894bb05b40b58a5c92b311744ac4d49827e05045bf4d4789b6152c1d88687087e14043844d3d804606944b68bd49a7319fc3654d2d8a961c6c38e87231fb61e7c3e58ff126ae15923d2c3af0d061e9221fc85702da10fa690c257004932d60219422993b05b40b58a5a990f05b43438f008c1b18349a34c73857228aa62ad469162d24a60b6816b125120762ae881c988f3f9c1c486bd003a180c1939410834b230c0d24a6f8ae62d3a21fc687254506960d28457097e10fc2a584db0a5615843ce8fdb0b1f215c4b7443f8a96136c29585610f3a3f6c3cf871d087d12fe011888c887f10fc1ab927c834b163c25f81a509b6152429585630f3a3f6c42b8b96834b0eec26d85490a56008c2b187a10e3229bc076900f11d6059c3f18e7b01aa045c03e81a516060c9c69e4a6f8a5615242b1879d1fb622dc44cc8571675163e25f852b0046152c53784570fda15942c78b150f3e2d2c38e83bd01da20448078251188e145c14c889916f129be25f80230a9614ac22b8c150b1e1e7c38e8b5911d6304c59048eb8776220e1288b02897f008c2a5852b097e34442b2879d1fb6220c475885714b5220e4418a6e897f31542a584db0a5623ac22b85610f3a3f6c42b879f0e3a163c6398a3b1826321c25f4c7389b614ac2b0879d1fb6215c3cf8fe711d649945334c55804614ac2728a7d28862eaa473c85711cd2c0e0769253201d25b634681ec91d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2459e83a9066a02644244a11803218323b0c8150ec1272e51e8a490c5e290c26f89cb147e115c2b389d18f4e1d7c40a8a3a939728f42ae871f18e51bc65a7852d0de21a7c57447618ec22ce24d0c9cd09ca25c62978c9a92274bec51d476185722b9a121cb3b15424a7c19b93a4818f031c121876112262cc460d899c922746a45a34761818e090c3b08b330d962d1c1cb83bb0aba431c1dd855d14ca244c4d082b51369244e1dd855d14ca25c42978913190d25c64ce86b1038a2842489c4e50a5e152c2b1879f0e3a189497d8b3c8ec3031c3b046cb804634f44e589d10a56115c26c867f100e1b2a3b0c9711226152c22e852f25e215944da879d0b523f6c403876092e333bc4b88caf18a616a46a382c1153932be6578c5299df33bc629c52f18a533be2728019195f152c29792f3190f21645734c5390b2255261dc58d2685031e06382a9155d30e627289b6986b006460ec96d1119303626c84f91f790b3e32b82ce8aff1cfc2bf4c078b0e3bfc1254ad195ae491c56844998a361262145cc070516271a603cc070f3311743cc4c0798be270224cc54107da12625f6c4d124d92e964c491d31305254e4a891d312a526ae9798b1e818f090c4d58ba52352031a506c2a91579031e2ae86df01f6031c3468753911e18ac7e840c78ec6283426880930a5e1d4c0638d1097d311ec447c67f111d1d4e3a98b96974b26ac12191a917492ece297878a974b2d844bb4b9b8b522dc629783d096c314bc43e4a798cfe30e24fdc9fb216226fa538c3392539299680a861b16c2512a12dc52104b526ae68f82a9135528462ac88e9121205640a8870093ef215c4f149df90b22c124eac3b5097526961da852f0c564292121c2ad04862cca47fc4d91a711e2e26c878a889b02bc22643d781d2039468683e707ae1c02121c243055a14bc47f899d0ec6134464d499d8d1a2134016497189ca13644e848ff8782157436f89710f262d5c26f88fe92e314bc461865113a923fe47f87a70ebe27346248b3a91d31514336931d08ca0c9483448938a9228123b1ca0d02a628340bc80930375090e1568b33055a1d8c12188931186244a449c3c10a5e23a4449887e91d314bc317895d09be4bec4aa4243855a1d8c121895e8ec70ab43b182b715d51f9e26c87e69127224ca1a47e78a9230323b1c3c1003221fc2a4852f0ec61f9a449c79d1fb618123b1c3c109b221fa38fc5450c362fa2254c03b222d0f46a1a93750f39090e2968650848315042544237812606cc1e842298452362c79482371e1108ae0068009031508a6114822b0486365a114cf4f0452369a11ac71f046a09041138f4a846b3c9411a8f068e3f3db4789822b1e6d1b0e76c8d7d033a382a29ac06f2136014a1e3ce071bf6065c6b3431b97da28da144c00b180d084e04a808f0049044e18d811311d21c7a089c31b07421ac41448213038a0f1c128883901da0ef40898cbd10360a6468580c5075a178403a88930ec62694284940c878f084c1e3882f26fe03ec74b85350d851b4e4ef878d0da5084e144831b07421ac438f821304a24b9c1dc8c248427084c361876b1422291a38fc213031a33bc1a98d50878f267438f432d87561aa2144c31b05120cb412881c51072044c807903526790cb610983c7065a2dc21e3c21312e20a241dc831b04a20f1c3948a7e878f2e9453285371a4a4ed2144c28917110cb63b58a5685130c6c4b8821307420f1c657832d051227dc523428994e20e3414487290e364ee453c4a71974a29c453243c784262f8c1e38bac92e3084c0c6897094e33fcc3e8871d277112ce0e082fb0375084e1098a7109652d8617c867c94e30c6c474c61b019209e480a8f1b079e047a259c31b042612cc9388a708967084c0e684b3259229c2361cb4105522afa259c31b0742084c0e688e9018a12cc3618251077209dc1078ac78b0240cc66746c389660c6c06280bf015e0e8436192e5086e391c0f2811525a2142436491cf158d1b0e5d68a7f07624dfc34086cd0fa21c742a98ad50be20cdc629865b0d92150c3618b37245a2d82361c55326c62e22259c31b017e02bc1d086b10c0609b436186c1000229c441b83b921e609cc5e58327058a03ac08a83ad026230740968d090376156c2599205005a1a045b88aa517652b1e60d868d223603ec9bf8ad50b9a36ba4f9c54313e523a618d8213285623a4538cb5b05522b52508c2a9144d084e18d9439042523a612883b9187609cc00688e9059e40d443c4a0d83c6471438040c7818e047a4f5c3ab1f59277e2a78c8693a74c4c0dc49c5876e19fc7ce49b3a83a03541f38d3e934f2acc1638abe932738fc8d5859c86831d948df432d865a0d0218dc31b164514d65ad821515a90c6e18d8535134d263e2f880888a6b20ac4c7431b9646264c18d853513664b2415a8ac69327264c15a8a269327269c4c983b9138a0ad455949c587160ad49008abe932714d45e246f989f2334218dc9c514fe1be44c983b913be274c5cd89eb072241bc18d8a110e361ed461186810722283429981cf136211de19b847693a72e6c0e6499393a61dac4c949df8df2277c5384b9b8ed62eb24efc9df273a1ca45d649df8772277c9cd89ea94e3274c15289f693a70a944e949f796821ca459b434186822dc237cc53513ee2e6c538435986b21be2611c66d2505) (ReplayFast.packedGroup 6 0xa4414691171db63a4417e8dbc8a073e2c2538e5683470e5c1458549093a0b4426783bd0aba1c5c281832723aa391c28986d70d1a059c3f18e7b275619b498e848105b20334965865917da0a7c08083730a5e0c342b1813521321e8403a8719053a068c71f877f121d1c5e145849d05a2133c1de855d09fa282c7238ca327561c5c41e88908e2f01d403b8cb70539140e16884cf072e4cb225fc373101d0a2e28182d1099e0a2c415868d11d600b442782b510e90a2e25f888d0b520b4426788a5108a03bc078874111961c5c2b3879f0e3a3f9c145889d0582235a44ec9530d3e18944c547178e2e428a3a0c4eb254a1d0444e428b8516233a46bc8cb0ace1e7c7f38ad0919f248c923891e87970e5c1de83ca914b07142ac82d1099e140c2d4890901de03c445288c391962242452c6b1184e23a244ec151004922462a5887d8a5e1d742b148459212140a234c469098d1d763cf871d0f3a3f6c675875d0a5218944ef46f1921e0aec4cf45038a06211437845df853240d481985df03ed219e07683bd038a09441ce8895019232f440d484585a220ac267482d84a20e748fe47a58a060b44267882b03491bc65e188c31409140e37890a30a051d06232931a8e2f11745d246f18aba1b7c76a845d118625da2afc8f912391406634816f1fc21e7492a94350a02157c3d242c5858a2a0a267c0dd17661be2226d06f17690b1634f8a34834b157436f882c81bb1be4063860d0de2157416280dd06920f3436b85a920420db400b868d005a21dc38b40dd8e82153422680dd0866069450984570c0e1c0a06ec44d0e82204c2d480ff10ce2f9447680dc889b113421981a514091136409887d18ea14bc63b42c58df221dc06386f90c1a1bc43a0844d16420d241cb83910a5e153431588b7099e44ac3e882c502ce1c7492589d2889b031c37c86f10e82204c2268b21108a219e2ae84d1114a10f42728a12908b14bc2a685630f3e3f9c34f8be4889b2c84297855d116e22143e884d1114a1c74336844d284120b63c9881c8e830aa451246f18de221dc37c472f8f3e5192378c60d108a1bc437c872f069214bc44284d10c5644ac0b387408e5f1bc437c872f0a5e22744be47c38dce075a397c6f90de2211441687c30a5e219c2a6889d0e5e2622416c6f1108a1be4317852f105a137c433c89d1305211637886f900462114296886709a2232c2328541116e22443e848819a5a073a433c52d0a9a23942b148458046219c4d2884510fb12044654867934a21142688023116e232c3e884650cda14bc38e9181026a073c1c889d5137d21162728a08905b4f0c33c8d408de3183437c80c7105a1bc442247f38d6e18ac3f946f18692269426886f10132154408e88518afa0702422ca750f8614bc442887d11ad20b637c80c71a3e266a409cd3d13f91fe606d89888f63137c51a47998236497408f476788ae29d2397c7b11fe50f6e304839307b5183637c860d055a2f0a06ec52f0766153463e930b0ac6016c06e879f1fce1d9a392cd3d13e9183637c87250c1a1cbc156854d0f322f1c1ca84df28d22f045db8bba8f331be41d9854d01fe14bc63e930b0ac6016c06e879f1fce2f1c45e87679ffe1fe2397c72f055a1be2397c6f9134a1cbc31788ce8e4b031c37c82ad14d51c5622e892e8277153409d88168df305c459945518132047a102c45712b1051e32186491a5504ee29783a90a9a1e743cf8fe10e3a3f4c0ec8fd527f6051c09d806082e326842a88349072e05c429680c71482153437c871502ae1d9c810836b07460c14184899d040a196c8e284ed105a06f478d81670c061c940eb47678692055c1cb9021133a0dac27693130c691c562a68349072e40841b583951102204c3e8922716791be60638171148214b437c85a900430084a1a46f9818e26840b88a410a9a14b40c686f908e21c544338947072a11742b2879d0f3e3f8438e8ae7075e214437381d88ec3136444647158422256a37cc6f915da1e644a346f98726204c108895c8de313cc64a46e780b61d9c0e74551818e26840b885510dce153429686f10ca223f43b08395176e51a45a246f181fe153429685630f3e3f9c37886f90752311a37cd265248e2fbc7fa8b451692180c32d86f88de3153429685630f3e3f9c34f871d0d6e1bc4433838925d634cc0e8805b013e1fe22a8c6e70aa21364306c5a90c1915462a6852d0ac61e747f0860d0b5231a400c855116711b9e2968651147905c64d080c702e20d24373854d0e2a2d0c4ce929f0d021f5c896877902ce205c84b8b628e2b25c44ce84df0c5e2d5a373ca490dce1c54522852f286a1e747ed88e68e2b18bc521852912251b9e52484d909be29143178a428aa3154443f430f8722508405881cf00620c3a0b8c9a1018e05c43738715108a13645b248458a9a13643b084df16be35145aa8b3f07aa30523b0c4d916951c5606381710dce153438a83a90a5e158c3d3875f16e2205459f4715969600843f04551820615444aa46e7947a291426c89d10fc105c64d080c7139605c45a782bf154d05c64d081710c5e28420b8c9a10ec215343178b530ac61e9c3af879f0e3a1e747f0849d031a2d1c9758fd3057e016c7ea93fb102a048c018809f02e21c5442286e68ec3157438f8b470a9a1eac3d3875f0ec1284651d8a108233032408c4a3b89be)) (q (ReplayFast.packedGroup 6 0x153405885651a8a3442058c79f0e3a1e747f0854d08e20b44078818d0722304c0e881cf016e02c40b783af1a8a2e520b7c1d903ae016c091814b0e1e1b8c454816f11910e4e16880f105624b240c6862f07260ae437a45e581e2055c38e87230eb21f2c9f7886f064e179237ac3870752153429786e11fa61a5c2a683a908e21c7c3ab86f50eb11c7e15f83188deb1c743734697857e2a621c9c0f105624b24317854d02ae11c434b871f07261a7c3e087c90dea0b4407892c90a5e15347f0818d0e5a1b9c0eb472d875e2e5a373cfe103b207bc373471f8fda4a945df46978a9a2c5c1ca8c550d2d1c66a1a8bd08ca31e7c3288fe70d3e2f440b78b9c8a032c042808b148dc33f843ab83870c6e205458646db8fda2eea34bd2a5161d19462a6879d0f3e3f847f38fd303ae0ebc5ce8fff160117de58b894b22862c3a1ead43d0f250c3e3288a668563054c18782b10a5e1ec434b42b1861e0f543708247061e0f5415880f087ab0c3c2fb854d0a5e158c3cf871d1faa4fec018879d1fc23f4c091810304fe0f5443887168bef0c3c29785f728350c3e15c8153061e03c436d830f02a614bc07892fb2592296a187c2b9061e03c49648bc0861f137c29780f1031a0edc97d83d10a9a14bc2b1879f0e3a0e449858c7d00b61a9c18742b1a5920ac238bd31f00c2303a370c4df160d1b6e96488be8d2f4bec51745f7a59203c22f2c65b19e5109e82f90a10bb610a217fc4df14450bb682f85e521410a460379290848b1a6c750415381e217dc0a981b1a01e05dc0b980ed077a024c148415381e217dc807817702e60ef497a8153034b06c480780ed077a045c1488993020e011c213415381e217dc807817702e603b41de81a50386054c14841a5834a0e7c2fb80f1201e0ef407681ab24a6091408b41a581e206942ae86db1d5e0ef497a868d005a0bb434e8ee085db03c42fb81a50aba1b6c07683bd25ea1a34016900f03561a5c1768c3d16050bb617f82ed23f6045a34bceaf0d2e3bea2fbc1a5077a03c497a833192da21fa18cca8f102a2a32158c4df162506961de902101e3069418c855d0dc203c41a9852f1d5e1d143288330834b0c6415882d1099e167412880170046069218cc2b10b3a0b44267831925ce0ee41ce82510d6230922cecc35056103c6078855d05a2133c1588d3d0b3a1b5c938839d06a63abc1a284e50a5e1534a21856310662e72078c55d05a2133c1588d3d0b3a1b5c16884cf01e20ac49388c208b3b094438f90150c361f7c97344fd8a5a0e5444044eb8e4e1c740c842b1856234f4011831185fa1a340f989e88563167418882d1099e02b4960865909d613441588467110d0ac62fb93bf0562338a275c2d1099e0c4405686590b3a3b84078855d09d613f40c28cf489d73b8427588908c5b1ea421585f30b6216bc668459d8c5a0b442678311015a03c42ce818519ea1962056c25701ce10bc06080ac8cb3084c08e811f01d6127a316c8cb0c5917962f284ca8c5b03c4316854d10f918b62a5862d0eba3bf2316c52f15c9177e2b4862c8623230c23882d10bbe196426884d9111a119494183ed254a3af446c82fb1d163abc11c83108cb3177c32c8ee08de3436c9d74659918613ac60e45df983a1676461855d18461b5a2c4c929124112fe99d879e89330fb4210440d8572270a1e5c72d23090e1668d8da8868300fc6d841f7853a0a642ea81f685fb12744b642919a4248d2145ce63094e3e3a122c37323f50786035809a834708f47654191872214bc0e74107891a177c14e40f18522068c145849d05a2133c08380ed103a03c471e8cf507fa056470983531d5e06448518ed481e3068c145849d05220b44267810701da32ec07880ef077a20f41a993ab0fc63abc6c28011048a384c0cd86f0820f0b4426783bd03c2041c17e829103460a2c2a4849d05a2133c1de881d070a220c1a04385902214541de83ed2172332408e873506a62c0c18e8c3c868334f45f8909f0aca1e7c7f389fb1a7a2822083c29103460a2c24e82d1099e0ef46f381e106a64eac7578d85048a041c86242fd8f4a0a460d182d10796133a0efc45708ba246a0d1c55d0dae157436f81a305a2133c17e8d3d213e0a2c24e83bd0d1a077c016866d263a150c14881e51c6233d428984a7094a0ff475f8ec902b21032148c2d1099e0bf407880ef01da068c69e855d290a0a2c24e83bd038a20f414893ab0de20d04146877e83bf15740ef42fd8aba1b7c1cb86d703465214145849d05a2133c1de81c51c8e12fc3e6858905fa4c743b291f511bd0bf62ae828b093a068c69e909f03bf13f445041a38aba1b7c16884cf0aba068c0ef83bd05fa150467a83fd02b20fdc0f28513070a1b5a17ec28b093a282c2ae84fd05a2133c0ef80f103461a34719802d094e3b0478f8f6718d5077e72381a385a2133c0d180ed03bd068e1cb828b093a0b4426783bd0aba068c43386d70fc612fc17e866d263a4b2c186831d02390bf616884cf077a0a2c24e84bf0fc62c0c4c9855d09fa282c85d8ed705fa0a3c63342fd9dae0e5c2ce9033041a191c18691391db10a461cb87e319a9077e16884cf034603c40ef8397051612741de855d079242649d5818705221b5c2a086b10cda12648064291851612743f182d1099e03c40778397077a07142ae84fd141635e46518cd5107a) (ReplayFast.packedGroup 6 0x1c5888123000e0a945a340b78a9a14bc2b18885016d048e0df800702462c442a686da8247098400381cf015a048c268801c824713643f840b78f3a3f8498f879f0e3a14bc1c88191284202dc0914261800e09840df412382460972130c52f0a9a158c3cf871d0f3a09fc07f80b116ea0e344319433006204e412ecfe1076e07bc38b41bf800e018e06b8a6a800f001c15c806282cb07240b24063855a2baa02dc33d1015001e12181cf000e0ae41c3854d00b61e743cf87a71fc21c743af8fd31faa4c5c0b381be80b7305458c4007800e073c05684d105721364590801d81320fb49528423080e0f9a003c05b039e14bc031854d0ac61e7c38e83a918fa059c9758471031a0ae40038383003a3f540dfc327026a06fa031c0b101ae05e415c8a3108ae159c3d3875f0e9e28ba02dc1cf048614bc21984710a9a158c3d3875f0f3e1c741d48c7d25d6063415c80070e9e3f549fd8145013e4c34382887100c5001e02d80b110da3f549fd80310246052c04f8006849f02bc27c8ffa84870ae40f1c0d71465073e0e780d71782137c2978a6b178215342b1879f0e3a02c49aa8b74839f090c0f181cf057218dc58f41cf839e02c415c84df15f1073e1c3852f075215343348c7d0ac60c9c0b3879f0e3a46840e7424381ae090c06b863714f5078e26881e30a5e152c2b1879f0e3a093c9aa8bc0849f02c45ba41e389a20f6426880d70486153429785630f3e1c740f14243816205e20f1c8f327f505e615c8a2c809f0fd424b9225009d05de6768bba82cb1504292842f0481035e0b282fd02ee0d6c17e816510fe15640bc913501ae078c121824f08b2230415b8b18849f14bc33d854b0aca2da43cf871d25e217da121c0d706b60bf40b2887f03c614bc058825d0ab205e489a867b0a964bd41d189890d9e1f447f384b10d79078e1ad82fd02ca21fc12180d781ae059417e81779836223206bc35b02ca0bf4058887f03c6035c12784ed08ca15640bc84c700e603dc941842f014241d49ca40d789da11942ac8179098e0ef406b807301de05da127c4ed08ca15640bc84c7226a178c0e286b1212a10b41b79282848715640bc9135038a13b423284c70a861ac425e85e30d16164c21880a903c508561c583ab04c2207a0d8c45d12c905de1f3929482e3399c7d184a31f2105960d8817102ee05941ad81ab17461bb458441b18fca031c2b9817682e305dc0b8866b018d05c60d8817702ca0d6c0d580b11022403c2a3816702e2069457d4171834a05c45c041b182ee1f9428080c682ef0d6c0d581b1042a090c0bb8b09054a2cfa0bbcbb902ee2e62121c16506b606ac10a81b101622e8c5b78865161108560d8835b03561f9c10a8b3b054a2c1210acb9702ee2eba0d8c35b035602c4174854b060e06c406385c91642093c5ac41b1a01e059c0d28b9102ee2de20d5c1e301d203941f3817909da149a0d2c32f058e22aa0bbd00f02e605dc0d8839b034a43ca0b2c35b016206ac063816507ae08543358baa842b0d6c05883d702ca06ac063899d0bca3c820b2c0b106b606ac0638165048608541eb854b07a90f5e2ac817909da11942638af3192e4a0a10ac35b016206ac063816504861274346855d055a03ec34b882f042a2eba121c0c716860cbc340929f0fa61bcc04c83ed09f210ac1eb85eb286e2d920b2c1650485114e447802c82cb02c41ad81ab018e157407d84530d5a152c1da8165183631d419587d1141a26b49b18a9482cb1b7c0b286968d5b02c41ad81ab01f61274346862b0cfe303210ac8570fa226b4343862b1eaa085454946978d1a1b7c3a9445381620d6c0d580fb018e15741e086df198a20ec0b2c6b10a8207140b2424381620d6c0d5855d08a6090c34b8c1b15de0ad455146978d6215040e28b4b0dbe0592121c35b016206ac59d80b106b606ac34384d90485114e3588541038a15741e086df08a62d640b2c55925ea05e42768465098e2bcc84a83610bc60592229c49d133906ae2a08811201e06c405686970a2a05dc0b984370356127c1fb8453009d0f5e97a81e306d60f5a34bc811201e02b4289817702e609022f2c8090fa10d6e34b8c1b06b617945e082b7163d179634b8c1b0bca0d6c4a882b912f11a5e1ad86970a962f7c26c89aa8d2f1794328c96d13090d6e2f286510a960d6c34b80b118362dd234bc0b112ca2e1c2a580b109a619669798af68ca31794294865102920cf46744651870e02c432882b706022bc2328c38701620c044b045e58ca21792049c54b25ea0e8c1b5817903c614bc6748669026a134496a8093037519463f280c70c6f4d5438e872e8127024c380450189b214022f2c7e5163e148e1528b568a030cbc6a643d59772208c5964393a8ee090a191c2c7065e1e1218cc22b283a421c06a430f8646215a158c0ad0cb1096e94f87d30de617c434086ac82e3353c919416f8a46096a058c52f05a202c406e878b02e1054e29783b307a102c618c816f070e02c40a983010a5e0c3a0b7c0b101e2054c9648a6a816302c415c80b105a203c41588319070e0ea4964854d08e2063429786970dc205bc7e984d10bca0ea42a686e70c6d0c6607882b125920f520b7c54d0f561e9c3af831906864fba058c39301e20ac4964854d0a0214bc05886510ac61c6426886ed087a50d45de40b181e24b2415883930a02))) (q (q (ReplayFast.packedGroup 6 0x4b2404f83b9012620dc128855d0262018c02d8b7c80c7001c128863727422e8402dc45701bd005e049852f002e016c5cb83af000e02643408c4b0dfe036408c8d1080b7024c04c83a910920cd41a180631581005e003806104a2005c049854d0a5e016c68885650f3a3f6c94f8b9680b7026404980610752212419a805b04fe03fc456813b1751016e02d8093013215748cf8b750752212419a83431551016e04980990c6e016c5e08099000e0184049805b04a2005c1d0855d0a861b7c362865b071a15342978d110aca1e7c38e874303a202bc13a81fb25722e5a049c0070132018409192c9106e06ac8118327073248e42ae86d70262024c5258a1914a6137c12d40938a96297c163809314f5048e0038061106e29ac0038061106e0e1c1808a5e81bb0e343cf82db0f4d027e064855081274ad43a382e280c3018404986f90766026429783d101ba2dac34084ff1895024e03086f9076a152c0038191013214bc315832b0fae1de40d5856109b203741548a1880c301841db854d0132024c7f987d70e561c2c08e40938a9a0e342978007167619ac961868116ba0934a29801708ae2d42030c54b0126018404c809f076a048c315832b0fa61d2c154831f143506ae946876682470ed42a58c1b18ea0cac3e9874b05520c7c55e409f948203ec60d882f0d1a31d44268aa31eaa08bc6d74093831a03fc26c809f09b2127404983b507620e4a049c67f000e01841c680990a5e03fc93e87d10fa61c743c086f30b2e047408f80af018a02fc0e98145026a02bc24e868d09b2152416880070732063407d83dd037606e427c832707ce1aac0df92d10cb60b741dd81e50a121b241388f0b1e5a13046c640618126018437c802101ba0ab45ba406181260edc09180610aba1b7c00383b70a5e12c42228d11214e05e63158b4680c30e342a6818d01fe241c19e82410eae1d6458e871d00c1048e0108093800e024c37c812317661832091c191055a2932049c8d3024605e404982e90aba1b7c07d8ef70c6e2f040d58c7485d328f453982e92025024e091809302f305e49ae9013178d05e61c6852f02f1048e25e83a302460eac1da8b5925ea28f2091c4bd000e157436f844509b218dc2ae86df07120e9c0918b56897b157436f8007088a12f431b852f0126152c68885650f3a3f6c3688bc10c5631d40d58a3c81270cf491d87571fb6152c3688c7501260bf225ec38d0a5e05e425e438989b2152424e852f1a2215843ce8fdb071112f626c85490a5e344453c44b1917a08245e343e789b2285433f87b917c10f7621b8052848315341d4824084b7001c811832704b5037e2a5852f07b9027e2a5852f076e31f498585630f3a1e7c38e8061110a1be2030cfdb1fc214bc1c68863286607bc04f80310272037c0304389968e3c845e14241867a4f12116c4f9107d04c61288017077249c4964854313e6180c360800104e62f2c09880e701d60b7c1f393810ab5018e1c4852d0a9a018c3ff822c82cb0594120430f8d0e0c3a24bc0230e4911862988460887f153c21f41df83be0732235c023102511662999156884f153c96e43e1a13e07321ecc0c510590f5e37c8b36859f0b4426740dd85a20372098c131059d0f560c68d3c85bf1ac468441fd838e11aa045c6b30115064641b80c6800f07f400381910a5e2c6422b94530d022c12010c52f004107f606b8007146506460fe819101ae001c05882df15ee0e2e519854d0a5e253c22e85650f3e1c745908307917650ca16fc00701ae14bca1a879d1fb64a645194209a6821faa0fec1470321001e003854d01c607f415a894083fb064427c81470132001c2a687ed0a5e0edc1e8839117aa0b7c1528b50803b026427c83ed003a108c7b3842a828f026427c83ed0c59048e27c8ee0800f001c06b854b01c624ba027c0e3124d001e0c880d70162157404c84f9000e1b5c091804f1d1607f40a3843d0715013e10491212436013a003c0070322035c1cd8307056a0e2e2a587ed143d048e091843d14b10d6e4c08eee860f026427c82ff85b20fb4130c7a90be610aa0c8c191163e064413086370a9a02c440b879d1fb64a7c57842e9a05222da130c0d7032202c431b8a2c837f06fc529421184222e320c8c0d705d229ec130819105d2260a17ec62b14810ba6174845d0a52137c2ca42e985d2137c05b42e98322035c49742618a9a038a127d21b1dfe070a121c8510385085604c8851192906461278261048608540c884d101320e2c29182df8a5e20a438d83e084c3090c10a819101ae093c04c838b09a209845a681bb064e04d453082ff058e4a7c0fe82de84c3059c0d28a60849f137c0c842438322136426f868d03e62ec210ac1910162137c5c241e380e2109a0e7c54d097e158a0c8c1910162035c2978a5115ca22e452f41bf9446290c9b18a60832303fc05b41798a921364344414794b207f451440638a5a051a003c52f02f2001c06c806303223444482419180c614bc0bc800701b202c45ba8b11181e1c9c275871d026a0524a10824f1781018e0318179800e090c2a680d90752076429792eb070e1534386410381322f5a003c0070206152c58880e312ed040e003817902060ae44a741798a5e035c058871502f2152c2b2879f0f4e1c743af8fd527f608540f1405b870e0eac02d4123945a293c3768a58800f) (ReplayFast.packedGroup 6 0x152c01185630f3e1c7489b811101ba001c2e392f315f20b844db4111818e14b42a585630f3e3f9c7fa80230362044435b82c311e10446063854b004604444b140c78a96008c063806112ce038c57c84d90b51018601184e109a601842d4819101c626da067c96705862dda063c52f0a96008c2b1879f0f02031c1ea8b8b024616a46a380ce824714bc2a585630f3e1c740118659129218944b340cfa02a196c22c8b6c818f031c297854b0ac61e747ed80230322038c4db85a910ae275a063c52f0a96158c3ce8fdb00c2215c5b580238306008c01080c709a210f40c181bf018e008c92c9303039e3f3439187cb17de180c09f8021019e013c5e0882b024613f416241cf89b649645ef41bf8306008c01080c709a210f40c192590046005c50141838046033c06384e5002e28220a9c4d1087a1274297854b009e1574161845d0ff604e683c856482533c7c2104023819e031c09c802309ca18dc26c85a9111a04a45db81e4825306fc48f8c611381008e0118760819f031c2728153009e008406781cf018e060c1cd83b909a20b6405686b1254a4a0c17f86650426071c0938129198633c42028498839f054c00b83108307005c46541538272033c02783b9018e136446584e50a9616a40c1846502a6151429786b109a2013c0e781c50ab21494851842d085e15943cf871d286604d463c849507ee0dbc0f483fd02fe0bc42f1926e839f152c48e85a902a6428c978838a8307261407193bc82a70f5401181df130a4bc44e140cf828a005c067414581ae033e37580ce8273031c26c8060818f14bc2a585630f3e1c74981879d071a04e40638017009e05141d882c7214a1d34314824d1072054a0a2c99510560c4209cc0c701fe1534027827f0a5e0e340e78563028a04e43ce879f04ba060a091c0c920a1031e06381230a9614bc2b1879f0e3a3f9c98190490a9614bc2b1879d1fb6248c4f692f310ae16a44e34123809e157400380610a5e1f843ce879f1fb61c7443180af10ae07d406e905112e6048c0e941f580c215cc03087e10f3a3f6c42b87a70ebe4e0c5ce4123a21649c206ec04f0b520e6441987e0818f152c06380d70a5e158c3ce879f1fb61c749818863015e07d497985d110be013c2d4905110ae186c4f240d7800e006600c868d03da0182063c54b018e14bc2b1879d0f3e1e9c7ed871d0ebe4c0c06b92f30ba203740fd874f137103762d488572876279206bc9190e9e245a067c55d2511031e0038061018e1f843ce879f1fb61c7442b943b05860902063c0610a9614bc2b1879d1fb6215c302896a809f152c13580cf009e2734030c007002e16a2027c0cf139a048c0278061019e1c840278061040a152406780c7000e50ec06b83ab04b6117429780dd16b9096e067895a81af013c03080cf01ae255a102c0cf040a256a06bc205009e033c06b943b14de031a06bc0d7136a0adc4e442058a5e03fc2a580cf009e031c10285650f3e1c74161825a819f033c2a5826b809e25fc06340cf96c2033a091c04f183625b2067c0cf024624742a588b70fa21f5c38e87790a5e013c01080c70ac613444319433015e04d47fd4123809e031c06780fb05a2057c31581231c19033e1da8007002e2e6a027c04f002e033c13586f91a962642135cd1f019e013c0a9c0171335033e06786f90a9a25fc067804f002e2732067c04f019e054c29783b30975054e0a9852f002e0b3c0108a05116e27743e8871d060d033e00b82cf0a5e09ac15180cf17090a8e98192cd0e3509ae45b89dd1406340c9aa40cf89c22212027c54b054616a413580cf16c2013c51542a384d6033c22e852f05fa23fa135c54b019e249c62687d70ef209ac2d48007121a1c54a23426b819e2ecc49340cf8a5e033c2d4826b08ba0a8c2a685650f3e1c7400386f92606038c4da40cf819e09aa151cf2704d7256c0a985a9054a253a06ec0dd0ac906ae49981ab1491052662c814884b70e349f3424190d62e52011c0230032001a0fdc00725e626ea0f2c0071411074e4358ba683a319845da41bf8c6e283a0d5c0db150106961a883cc8323167448a41838e3a218a0a4c7f912bd04ee15782bb05822a22098c0690305048e09f814914050466401813f126d03b630d91c880c3005c03080c713ba008443380b080c315cc03040df8192024e30d83a12039018626c80171412008400b89e7034a22cc0b3865b201e40544e682a3137d0086030801700460f54010846b0a560edc22b87d90dfd00860108061802e0f544cd80df0126018206fc01707aa266c00b852f01e20f5408c80df13b2276c22b82b9136e225431493fe81bf005c1ea80df13de125c2a48c150f3a3f6c4fb40df802e008c1ea80df081a005c06f83d513f2005c297802307aa50d43cf871d182603b206fc8950c52005c29780df0fb611aa06fc01701e2008c2ae80de82330f5400b811913de21dc4e44119802e14bc1ea83e1100e4ffa076ccc51385024e00b855d01261b5c96081188127403c07681c50772005c011855d012619f4058835082330ee41a8867c80c3005c1ea83e100461b2c502852f00c1037e36f834f0dd619fc7be409384a209aa031c0e91c8e01a408e406189b20ed401183d5112615843ce8fdb1bfa1b3a02dcfe70e3a0e545f781d30c0602bc78d4017800e01842ae8017073220d40038061002e)) (q (ReplayFast.packedGroup 6 0x48ac8d789ce827313bc9158139235e2cf209cc8f5075648ac0ea8c490eb21c745ab813908960cec4028b5d07a62cca16ec13706520d6416e818303990b7616e922b07562cec19986a886b348ac5ac432985ba04dc915900113990b7609b922b13922ce40bc86d308fa2d2a0ffc33905b504de2ab8855026e075409c4137a4562cec91582dd06b22d1c09b8b5909e21d8c5998329058e49d40ff4137a4560b741ac8b47026e1f447f38d2703ff07fc5ae4359a8b6306c829816716b20c8e4708b5c85bb48ac2ab867316ad00c6303803085b71a041d8865d14e21d541ac87b4858b14ec3df402380462ca2135cc850a2a19ca115c58124c1081e0d9916282b742042ef40bb929a30a405b407b8456071c0e280bb0c1603ac03d80050086127c0e691e10197316c5f9818f18f502ee1b383b907920004301822b06f2071c1b383b901761864a1582770196166c998843b0d8e01c40ad8207219a1cca0add42b01960004301837906ce09dc0e3851f26d64ce40ad826b19ee0b1439c89a2858b00043238c6c817707240e280f5038a071c11591e10002180c0388067281e2fcc1628c29017600043018ccd12990b16162822f191d0b160e282dd058a171415b426b97ea0e0c004843a845b001421d837906ce00043018277183d08ae1b383b90792071c0e4857b064e0d241e8860b01d6001421d80af0086011c1158bf51a2e4282115c1c7039215ec0e2839104564bdc11684fb04d60b6415b832305b50e4628880d125fe0b641c88aa504d50f461a480010c06071c0e4857b06f20d9c06c8801004a01c4039838307a209dc88b80bb199624d21e8c349064e071c0e4857b038a235427984fb040a0f54446438397ea30bc3d98c0904622fe20f7d2230d71076626e859883373a9c6be819b1c15006600c8382810f0e741bf8cd5010e03141e84031872a49943db8d1d0f8200c47f081ef03ae1c4c0ec43dd92620f7c321864b1f810f5616c9287056d0f461b190aa846f06b411b43b3805a1a5477943a78b3e413c1b7439b9dae128c7614393870e33e2003c00726fd0e4600389a68637001c18d4113800e044a0e6c00703990e360038a468717001c5b34389800e117a1c1c00712f50dbe00384e6867b001c5a0432b800e2caa18fc00717c50c1e0038afc8603001c5c942ff800e2c2a178c007165d0ba60038a3685c7001c59142e1800e2c9a16ec00713610b6e0038ade85b3001c55942cf800e2a5a162c007144d0ade0038abe8547001c571426b800e2b6a12ec00717cd096e0038bac848f001c56a4241800e2d6a108c007140d08160038a7e83f7001c5c441f5800e2a1a0e5c391039507a61db855308961f44393894303ae19ec4c641e59e9e3ca41138f7083bf01dc034842483a708f411d8c0a839f3bac3258ed4837f384c71e818f1b0906c6050811526f90646005800907b203f20c1c4ef0aaa4a5a0b0c5af2331054e05980b5152105160039178827b001c7518d751c5a07040cb81cc82732d449158a74826f3c8444c4123848e2ec206fc2b901bd04460398f1e81e31a4c618802c81c714f46ab40df81be03c40038cc526e62fac071922b055a2d92071c3ab150a091c07140f1800e037c1d5818d01e22e3c4518b9315fa19fc2a7927d02c21f443eb871d0e56048c52b8837055a0f5a078c0df026e044452a922b01e104de36c8b8b070e0eac93e87d10d4e1f5c3958fe70e3a153c33f818d02c249945f781230c0604dc8138bfd16fd04de5278a2d0b4e3ae2091c3950a720eac3e18c4a81c740945dc40df81be038c00381130a7e099c4b68a550223091c5b740f1855a2cd2071c0e3000e044c09184f7189e0e0c19e8cc514fa154c088827f01fe03c2091c00707060e84089853f067a331427d8099189e15c42a38111023a047c0758e7525ed044663a901a81e3091c05c8ba281c7001c0ff811281bf2bdc6628b2081bb0fb464286c10921035e06b8a530cba296206bc65f118d033e6c08ee71dba115474c40c3819e030c2008f710d3a3f1a067c65b0f2a10047db86a31ee5031e0638add0cbe2ac2063c65d0cc22ad205bc007130d02c652c8b8d156a2dcc2f884ac80c3155c413404f89aa1aba019d0e10d75008e304860716350086019846e8033001c8c44017978a001e00380b101e2005c00c4007809e001c010882b00c2008c5c38d4716d50086010802314a1008603080c7009e02dc928854b05c20e542978007004203fc011804f04fe13f46968135027a04dc244825d015e1e743e085630d3e13447fd8af8816f018427280cf000e03fc01180b715ed033e00380210046013c06f8b8a818f008c0308a510046198c5ba40618046001c00b89dc800f035c06380610e0e152c29680070046117462f85650e06033c57a40d7818e018438380d7028a008c2d480dd01c6054c4ed40e38b52136c06e40cf8f3e180c38e8fe7226e12247fa8135015e196c98a40c78046035c2a580c712d227840718aff0b52351c5b940c78a96035c0118061018e033c0718c38819f035c03080c70a9614bc01192f3136e216457840c780c205141cd854b01ae14bc02785a9018e186c26c867f203a158c38480af1a85031e297802307aa50d44ed879f016a1c7445883d080c3008c4b240078046013c2a580c70d6e14b4003806112ce033c108845d02722be2003c0c70a5a) (ReplayFast.packedGroup 6 0xb3a1e5c13f02822be21c6c67f13090e2e698835286ef2f3c13c434386ee0d1c1a1833713c50dde22593e085eb02a4457428d8aa60edc7f08fdb263e1b3c94c81670cf6049443f426f878e07320c0c16b02d22af20bfce510c96393a03ac075214205fc1bb91ab258d05fe1bb8075035a32248fa817f021e145c28c85550ab242b4640907d20f609bc1a883530226006c2c083b9072e342c1bf9211051a4f6c9e983ed182105fe0d68075025e06041bb846523ea1604644905f23560bd4137817f03c202b41fc4377891a46ac21481ad0dca32240c29335067b48ac0034301831218d40e641f583ea0d8a0fdc39910d107d608986d7028a02dc1cc811326f648e41e6834903ea0f5c1c6833d26820e2a0fac25b079a0d249bd811303f607d418088a7054507ee29c891103f50d8e0a280b685df14e41ed8496859b13c40dd4087801e021a055c0ab06fd09ae826878884af0f0406f42378cba135495f410789de061204fc41f07b90126811825107724b4c563809f06a2012467286b50b9634ba04fc3b904a22b1c1cc803d259213ec2a88099013e031408e91490c16083c0f18423059a09dc266829a80930ee41288ac7204600f496983511a160f64672815d0c1603243638f6b24a607348cc80cb18fd00f601e82510772012427b8ac7235e023404c9401196e4d2443c4049807a408c128839907724b4c29d84f50ce6115428b851906fe012424982ef111101261f983f50f2e012424a410387da038a046c3cb020d00f627a803d04ae023408e811f01d646bc97b83f507da0352046d1af245602341dc803d06ca0f2412b8102828f38c43258e34820706141a88cf5042502368d783b9007a0d941e4825706e614ec27b84550206023411b410384ae047408f80eb020626ca01ec03d0a760ee49698147259213dc22a8495092630ec2de8671206a333a0a3d1af007a0ee49158185028e33d494083631959051e0a3811f0236039c1094147a35e48ac0c28147039a0ee401e941d246a045427a83c6828f46bc91581472592061467a82b0828f051c15891af2456061425d803d07724b4c0e3928108ce0ddc1359075230233dc2b58324807b0ee49698135007a46bc346826b0c0600b43db867f1019123e33f883082fb3bbc08bc63d02f900f61dc84bd007a03ac8c58116807b12f41dc92d30a7612fc08d91af023e0f2c346803d0c16054409584f506a21244247841d01851246248935b084112fe0a781550c1648d225ec3b90086507406a80e7246912ee3f483b9027112c60b5816d14bd0f7e1ef8a5d17450a662c2946e84b30a6412c829c842b13ec2a88099042a0472257c5b522d512b609f814117190bae29f811284bf0bac112825e89330edc4c743f78b46000a1d3c3a728922b3a1d3c6090c0e2a42045c6c520c6022c466431f88ea0e9a16ec6150c1d006600c8007863e044c1fb800705b90fde1fb8499106e0afc167449985720fde00b831f8226097435b86d726f60b8c12d831f054a090218fc82b27460c7a018c39507ee00c205cc2ad0171125e3158ff322563f7c3fe87d08063154c01844899ec212247ba86451edd12267b084890c7e3db2244c63b1ec111ae7278d9d032e3d7222fc62b154111462fe845087131dec1c442dd81f60b7222ecedb1afe065c71c44599c723b6c0cc8ea888af125481c82a088ab142c8b7444b868a23ba222c4a1094639ba200ce37080235f2206c487282d10060c78e0a87fb38e40c78e0c87ef154c9dd43e78d1a0f8660b802c87bf29740b48a76860b0d4c18243d5834238ca1e3c3c707aa063c0ce8e3287ab35e40c98d6a80ef103c03b92f687a718ac5a843d18e0243ba1c8c50d21f50e0e46e92d886f314f4997929683ff138c0ff435993d60732104cca704110cce3c684ae80670e5429c865f00650c8e2aa84f109550b7636e8ef685b70aa415282ce834b15dc889857082fb19247d841738cfe211a09cc85b034904de0be8139245603ec1949053026e306c06884ef0a7a0734311817309c618ac7dc86491f3d05f609c832928b6059c09b817310c205f20ecc047023d05f61528b2082e70a9458f4139a45603ec1948c2d01ca03a4a2d816720a60eec09b8557038a0e641e483270272099c0688571188613440be80c9023e05cc10980950836107c2908127089e0dfc1a8831327b6196c0ec862b0d1a0b7433f82da85bb0aa44d742db9f86192c7d841d9956e2f945ef82db175505f60e283bb0732516c61680e90792099c0688c431a32155c2b8937b065203942188173075a12dc8068351036a34bc01a830c82e7047c109841b201a2a2c6974139a6f648ac07d8329185a0394829945b026e14f42b681390132166c1098095039a05f434681d902e6086c84991bf192505ce13c91ef02e5076631581d905522b320b9c43909c613745ef4139a6f615b429e850f07760e641e48329185a03a4a2d922b038a047c1d680c5096e04b40be817306fe4bdc1a880a304d2505c9264137865204dc16e81cd027248ac5ab84e306450b76199853d24560b740688b5e866723d42688139026e48ac4e68323a48e19743e386f314e22cea09cc13920a648ac5ae42dd85ba04e4829945b02ce48ac19142dda4562d5a09cc13724560b7409c8329139e2d248008b5e8653155c339413985ba48ac09c91af169104e609b82dd0272)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc05885770d1a32a436a818306ae041c3458593206a18741ee40b1853202640578349035a0c040db832728b615dc17c86d5111a189c05884d50cba3ed20f7d45b064e105c2bb84550daa2fec44686270162135432e81ef0c923e8214cc099060206b40db81b306fe1a3414c888d048a10748dc4299882246e20a8cab10582259a057c099012e0c04057806102a20c12057c36d060206dc0d681b305320c7c04c818306ae0c9c0c68303015e0e0c1d582bd0fde24b215ec2bd205e287a1c1c92b05822872181c49d03060c0c1c1892b016a29a21c1c2bf14410db604c8330863f0c040d681b70132105c22a8bfb10fe1a3c07843039b6636f46df831f1b710a6614c809906da0e0c43f4299836e02641b6887f035a19fc016839b053245ac67383028737104420b884087070c9c439436d860206dc193836d07060e3e1608ac287071554398875708aa30621b6c3010132060c193836d127e02e449e436d81320c040c182bf12ea0edc018836d178d0dfe29d92ff06af1554208835686db14fc96c435788aa131a19fc60b0b810c262818f7e860b0c1449e82a912ad0c1616082af153d0c0e1cd8e348603051404c80b684e307d4809830682cb13b40b2424584e209120fec4d503f906e624881b885f313c41c140bb8c0602ea175c11509510b5e1b18442826f04dc00342a18b42044a149c363281909f600483f084e70e3c35f4263815232420d5c4f508aa4a520a4c14903550576144801502b9022e045846a82eb098c16b416588ca2064899817502c909c62228e6b094e3eda078c0f117fd09b67cc8f951cc2132c252888c84a709441cc83b906fd091672e8f93094a3e5a121c5ff0a49081e51080db154107f623c84610cba14c41ab878324e504ae2bc80d080f3179c03c85550815042e0858d5e825339fc11d8d9c81db070c0c481cc81bf06ec137409d87fa35fa007c00f0132044c007809d025203b412889f306a6037c360812b111210743d6412b8256027206fc09d01be044a076c113013a13d408980fb025202748d780ed039a003c17584550322107430b93490926222410391f30cda0cfc73c83e6834303ec0c841298226027436a80df89ea15da04ec00f05d6044c1d080df20a61b541be847f04864b4c95883cf0a260dac1b68275030a023c1d6809d0265037e08982eb034215c42aa80df05d6064430b85f30bae00b41f382bf111d037e089800f01da40cc24581a105d615c42aa8e3f01be4c9c09440df822603b40e682eb220615c42aa80de8343044c00784ef083e06820dccf6f0c863d7a0d0c191206e00b41a981a106863a920d0c64b0489064623383da81db003c0898c4f083603b209ec0a90235041e66992ec81bf044c175857708aa1b5424980df01ce0afc56c91e91445037e0738ac51792037c53640e789c61fda06fc3470931031632486431ee9022e1eb81a119b500465bd8495032606746b6400f801e0bac062842b0c2e00442ec85f280230314211800f823a044c68984fb0022037c0898049067a0314076800f069e041c0dc400f81be03ac07380250022022c007811307420124128833d018a03b417586b119aa34a414b813d03fa06141a983050612073417c827c827b037c09580e704a20cf406280ed02260e842c1858b0c220a8413b860104a606142f983d88023022c09580df01d6003c0738251067a0314076811305d60e84358813d02be064469480250022501429284310bf20a841298276827b13ec089408b8256037c075800f02260e840248251067a0bac28985550ad6418c362811f075a09c40458273052604f409984fb22c631c41f3413d89f60612045c3a106d60b24045412b89ea044a06fc11309ea0314076811305d60e8435880df002a04ac09e83010d921b1430186110ad60004218811f0a4a09b4139865701a211ba180c0c501be04ac09e80fd00e6044c969842509de45cc016888f05bf0ab44ce413d817e047a095c0df02260bac1df86d525621a3407d802d0cfe20ea00ac01b002a03f206fc0c501da044c17583a10d620714829855701ca03a408f8575075a037c09e836b03ba0c04364827105be04ac18681b909f60d3a0dcc1b9039a1bac555430185d60e8435886c104ee16fc12985250c9e04ac33a82f90372073413ec3431555094e28d843102660c0c8f5413d838a044c139812d1169037e1b68253201903160628483090e04f2062c0df0486031408e424382261b541e640c5818a04f608f82eb0742032473a40c5818a037c1218481023e0c042be83430279031608980df04860bac88183a12672031408f80c9039a46bc0c4833f04fa04f2062c0c508ad090e121811e81bf037c08f4457a1220a220a8c2bf055a2a8206fc2eb092e40541d08e75018a120c089837d023a115422b80df0c16053c0a8834e81bf125c1d08483202a0314175811308aa115c36480d104da39d4881860300020df425c815701be2b0c1548b4689731e5c1df827289070bac1d086c90c0600043629015022615ac08f80bf1cea120c16f449785d60e8424b8487251a39d408f449785d60e8408f80c91cea19b41a687bd0225125670c8dff032e35a2248c64b0c823d8a233c64b1941112e766864b1dc50fce3248eca87db3a943258ea087b726f476543d9897210921ebcda3033235b21b1c2eb0a7e0d8a167c2bb0582) (ReplayFast.packedGroup 6 0x113625b8006888b409c00344438f9e001a1fec685000d0fd67f4800687e3516c003437d86fa001a1f2d2d3000d0f6e616800687b34b6400343d79852001a1ead11d000d0efe8778006876346bc00343af8af2001a0f3c1e7000d0eb68818006874319cc003439ba0ca001a1c7c555000d0e0e2b5800686ff13a4003437b89ee001a1bbc4f5000d0db62788006865f13bc003432b8a76001a18dc4fb000d0c1e2ab800685ff1b5400342f18aee001a174c575000d0b8e2b8800685c315bc00342db8ada001a16cc53d000d0b1e3b2800f04350ade20a811182220472151c0070bc214f46ed845106bd09ce8c2848d053909c6003811f023a10a494b842b00e615542248f1f07b90976003853d0baa173c2b48630849b0f9414e415b800e14f42ea815a848f001c08f841f083a0de2120c007039a14f40688310840b301400341f5800e010c0939003235e42ea0ebc031128905a61c68242816f02dc43f414580da3c7a089c64b02a902de05b868d030a19fc72982c3193902de33f89291ca5005e44f8007802e051405b800702264e1205bc2410fe60514089825c800f001c0a280b703ea05a412381130aa60edc0eb87271fce2fbc12e4007800e0812123c1450226097430482e28423123421241f5842205140898017259e001c00b814503ea044c16d83b904e60bc4174908b05fe0c1c1ca82710cbe0ebc163832f0f824a2c3a692751fc21d2409a824d05c23fdc195908909da091c0b392df24a509ce13982b505b109ce13982b5056d09ce00b82a3058e0cbc29c865f0c1209cc0fa800726820c6a151c14502260ad415142db802e09040fa82da86cf470c65f811c86cb175437b4357872e0c3214dc5fb05350c8610d91be863f047c0648cc0860b36241178f06848f051429380b6802f005c15f824686070a5c08d43019b1a08946cc41d980820762003c145000e02da0fec16d02d6299c0fe8a6085eb137444642dd80fa07bc0ca83d485a702a40509064859f16e424541ffa1c6035c32e890082b30b74149403192fa0e5463287c10e923f6c167867902b200c4497415982b2163c4c24159816e516c0b38c1b118a07344b78681076207fc19084ef13062594232815907ea46f2167c96f0d020ec43664031876e00c215ec0b501662c6214cc93b12724d044a2415180ca0542121c0bb0c463bba055c0ab04850a2e15f830480af08bc02b9352850f18f4767428589f63d9c211426d9cbe39b42508e7082e71a340b9802c821f155482f810f17f502ae055852484c71a340168d71182d096e73d87e301a9044e08980b682d3001c102816904b5093e92889cc847304dc0c241f9830a39ec1dd81370aae32920d4c3b904a20e64884932300f64eb480e827503f249da0bac17524e2247416189f082eb03e42af8de682e30d848b4416586ee113a0aac171051612942508e5a827746b4176410d868635d2085c10b1ad9033e161838e811b02340a2826d019e00b409d8323021a05540929311029d05560a28323003203fc1a480af0c4e0a140aa413b819e07b444540cf811a0514136868d1952412c19180cf20ce04ec3d68349078a0a1477d413b82760e6400c80ff20420f2414280af02ab03e464140cfa35e1a32046c14504da0ee481092d3011a0f241b2836706d2033c29d82990aaa119429281551952412c88a87ac82ab11942aa837b02ca132482f826324a5053e80c8eab0d3a3b72092c02d0d321a7434d8ed6819f05141dc92d32042189c04683c906ca408c13680ff049e0a641428eab1d0e08e4067919b1b86060c0a940cf9d56093c7438239037a070c92982eb1c1e05d46e1408d828a0ee4969902104fe09b4057808d073209440fd82990aaa14740868627024a06ec087877f018e033c7074125873209441dc851d0352058c26492350e6e2e0c03d8252821b0af40a2408d828a0af404680af028a0ee496990210c4e0a1c136801901fe3604641810d1a7643f46e1408d815e05141dc92d3204203fc167808d0c4e3604641810d26e2370a046c1a9015e05141dc92d3204209b40a78155053215540928ca917064454658808d19050b3e0a283b9050e0af68d7829981fe3072143c14525a64084142c2c1018d09b627d814480c319fc44640338ca607b200cc061003200ca077cd79021a36f2046c53b08ca49bc17a8524806703fc16183048033006407f9053183622348d48061055e0b0454d8aa700662a72030c06100330b0c00c81f5059d01861de92f504da0ef48108061001a1f3c077855725ea03fc27d88550af60234141c0d327b90236128839903f60234563842514c64522136c0ff066103de07c80f700de516a10fcea91afe065471c420984120a1c1418e4a8413374c1428dd483df35d475181971c5906de61591b70e6a41920d6d06b043e3224212415185a60ffa058d1e9130902be18080af02a217c414c80b101320d240d681b703de1a342f8945b0aee1b54446862704120b041c68fc71ce63efc20b84a304d9082606b86610cbe11320f7c301015e024404b8349035a06dc176845505f22fec6548417041e43220a8c0b1013206b418080af28b606dc0d9832702a2286c16383b10f7a28a493a935f14460dfc446415181620c0405781b70f7a2b5c9a0884b041102c60578349016217c455740b1813202bc1a481ad060206dc14c81510a66)) (q (ReplayFast.packedGroup 6 0x82608e841708aa129c20e8cf5209606cc136827b04122d6213dc7dd07bd09b60fe826c8367115425383088153107c22a841d094a02a49888356815302bc1a840a787320f243be807b8b5e0ae200ac0a9237e02a403d80f9014e0284029811501fa01cc06480151a5e38fc2f9827b0b0a160c2d98431054e108a054c07b01f2029c14480a100a6300408a80fd00e602a406480150b1a16042c585d70baa10c40d98d2f04f60a9c06f826119e20fe40ab824106121172153c37707060b6c0a5832f06364c9c065907e84f70bc413784a902964c9c2008cfd0c7602720d9c0c9058d02a60648399185e02a40d982c718ad06ce05485d70b0216341cc8365001e028c33880c1036609d613a817d182e19246a942759dde305c12acd870d2a327a054c0c90152028c2f980c122bd02a6054800f0732355462b40a9873209548df8c5680f7029c1cc8049077201ec128932301521f149b540a984a20ee497387c518fd029e1cc80a7009209449d6827519ca30ba053c39901f21e6466c811f0152029c13d82a705730b1c2f942a7883a038a143c18d030a24a41c686791ce1095e6209055040506ee1c7832f05c101c603880f4833705044c54121860e0ba2060c0c10c9203041438e3f0c8e3b2a041c0ff0826020a060c19b029603040dd86d91de10306090832f063604dc06041bb8296066c1eb831b06ee003c08c8e0a83370c6c1bb815e82970c6c120411982320ae41e54121883e112a060c1850801020e7628135024210cc04180c1033606ec0a5824083770c6c0dd419b863e0482060c31f01061bec86586330866052c16c811f023a060c060824106360eb48d580530d1a09fc77791471e92361c61f414b8dfa41840a584191d6a3104742408380b200ac09a808504ae020a090cec500b200ac09a8121039a066c0428257880208bc8d58e94833707340a5832f026a1bec319811f023a10040cd8ecd195646ac3218e951dda08bc61f88fb04fe14d418381dd054e0b6c12d937b1041052e09a86c282433b1402c802b026a063418d8551073e06ec0418423023a01bc37e85b3008e009438883f902f610dc09084710d1a45fc0a58eef007a0b4412b888e861303c463a426f86ee0bc20d7c1af0a4a12d40979002827b0b5409e92e284870c2412184a109463962121c7511ca908d676b84a11d85089e293826e827718d49e940bb81860e3c1b6809908c211ac05780fb0cf2075c2f88f6f066e25ba048c0c3071e0db42358461015e024404c90230c46023405d81d70be204ec7b68fb30d3a090a09dc13b1952484411a41e5871e0b8c22a8421075e32a426240c3812e0fec1b6838f08aa030a0d3cc63094d025e04b85eb024a02bc4cc836d034e1a9476441a786da049435286451db1025e25f80971d660db422a838f034e105c25784c4834f105c1b6838f05c60d8c22a84bf076202bc26284c71eb63c648d6900b034e3cf47c0830b044e031a04bc36d071e12fc22a8097082e030e82584c4812f07941b68421012e0e3c17183630a22143c09282f1076202bc18a81bd09860c5c06185bf239e19dc9088fef1ff90c5e07d83dc862b0db40f291f3015e1eb20f2c125099a0db4210838f05c60d8c1c8849708aa0ec4057849d031a043c18b84c3062a079421a847306de1e3c83083e907c600e479244358722125c1c782e306c6115408783151eca3c8c7a3822709810c567d28f5f188a3d0c73283151572181c56041e5891213040f282351e0a391421a8315173d12267b88691091107962608227046a0794348863b1e9913062608ac8862f0db422a810f024a13341c782e3015e12740c688dd034e132418b8e0908ea133a18bcf651e463d1c7db8fb3044e0c5c63744cf806e0fa43b4876d0f221bbc1b78f651e463d1c11387a2899b16b42d28f2489933d7c7cd8c451e863eac70d831708ea2aea260c4351dc512fe1d884bf082202bc74f44bf883a104476186a5071e0db4208841d1f26118462886a11f2911a61c78468897b37ac6f9869d1bdd12ee1b684b8860b0c1411d82251b2912de2d9812a89570b640e49016859f2eec22d897685330a6449241b399a64b1a092c3d906c60b6419083d907620494255836d05e210ac0d981a705f2454c1b687ac824b0f6416c836306420b3c1b682f1076212dc057915302490b3e25b80af06da06f41ec82d907620b3c1b183210842130c06144b7896e0f641b682d906c6188c2dc83b1193247bc25c839917ed12e61c781a4896f0db41ec82d906c60c8421544ab8096424a1cfc55101420472169c00f073e4a12003c2d3000d043e0878006859b0b340034285850a001a254c7e9000d06de0db8006894f2fec00344a5a37a001a0fcc1f9000d03de07b80068933141c003407980f2001a0d5c1ab000d060e0c18006851b0a340034497a36e001a024c049000d00f601e8006842b085400344958976001a249d053000d040e081800685f30be400343238646001a1e8c3d1000d0de61bc8006825704ac0034491912e001a22ac455000d0e461c88006858b0b1400343298652001a0d2c1a5000d122e9348006890f22d4003448390a6001a0f4c1e9000d120647a800681c7038c003447f88fe001a23ec7f5000d11e642a800688d712ac003446788fa001a230d297000d0346068800688af44c4003426784ce001a228c889000d) (ReplayFast.packedGroup 6 0xb0487140478012057c6a9877f0086030432486c28087029c8df928d0455007600e8009039a01fc567922115590076021800901fe011c183801d1b09011e00481cd05822b3c5568a1f0a7249641db8773159607a4566404380860b04556404385fe00240e682c124422b3a00ec1cd266a0b149a68d491c25004e18d800907aa0c6c04c8551002620941cf800f04e20352009c31b01320e7c22a811d0aa20024009832b003a0f5400789b280270c6c04c839f023a08542a880090026149c02180470966053417980730846242c64c810907a9004e00484bb0636026408e81670bd60bc406c8215064e016c32d80130d8245b48ba836304ce0b8c2a3807707560e1c1e183ab0eae1d6c7f086f303b629ec0278a7c80ef0024447817c80b7026408e8551008e016c1498c990509016e18d800907a9011e10a834d00130c6c0044013808e4d6c2d880dd0cdd0026009800901320234328401380b601dc009800901024ce413140818012004c246842880b70d2402d4077802610aa025c2c10719011e2c29304802701dc04082f105fe002409d80a9219a4d2405c90210026005c1309339008e15442248274808f40841309339001209f423c83070be616349a490cd05e20bfc09d80470456115c0be9117182e07dc05d4047801207ec0484013815201dc04082f105fe002419080130656242c13081d9008e013413c804a802701dc04082f1015202e4810934905c60c1c13093390026030c2a8807b03b20352061c0090162354c1f040138012004c00d839f031622340588154817300241e28152815301dc8af4091811a02a2040c0090d1901de2ec800900ee02040e04077801201dc207826d027611441c885d9237e125c1a4800901be058c205404b850605a2004c3b10122030c0c1832306da306c00480ff042a0e7c2a8811d024a0d2447181e31c7e412c50082f900f605ec013804b193e361c34a817c8097031c1d38fcb1ea2015c6d540098122030c02583490012060c0538a010646306c07980c701b6005488083a7017103ce04880c300960d240798009185e28041918c9f011a438a079c5db235642840b182cc8013024402583491402030c0c1832306da306c00480f324324eb406d810f23560bb2087ca01017638fc14e40f38012002c048804b06922804061818306460db460d81fb1bae03cc71f80db011a438c33c8f53045e36b206dc0c71906075a05dc1eb193e07fc0a440b98172373a025c36d0122030c0e08183038602c422a804b0bb202ec26181250646306c71f813b03ae0d6c1d39023002a081c0ab8df0817717cc08785b5047d024606d808d012202ea06dc08d01b60d240a7933906460db460d838f09061154313810f037a438c0d541bd86da10a40a7818318360e7c2a8811d03b2101c06a804901f906ae114829882af0f4c315860716b9053e1b6842a81b70db4215818306da070c1ba87ac80b74b9c1a4821500b6023433c405b811a0d2410a805b0cf6036a02dc349042a40841d1836b235203e41e682ff01f60e5c06e814f241a193409a805b1bda37dc3518df480b70f3417f81490d9a1f444ad8539054a016c4a7414fa0420dac1a483cd05fe03ec1cb80dd1f7a3de435286a31f863f3c9fa930881b7053c33c8157183603e417e81ab01b61a0459d41ab8692060c05884bc82af040c0a7c061069203ec1ec82d901623d8c34e8f9e820719fc63a40dd81ba0d2419583d90d1a054a06ec37b02ae06ac06f832b01ba040c133855107aa003c18c410381ba0cc206fc0df015e06f206ec32b091618bc36c40c58962459a01ac1ef08aa00d41c784c7082e0fb201ac27b05e2040c0168ea101ba1a640a79175006a031213dc3b11d42040c3218ea92066433434c41039d42190c81b8ea881bb060c17884610a2a09ec16c851301ba321498382f5190a040c7508643208e3aa213dc461060e060c716827b09ae05ac53d427b89c62f7a0b4c2ff02d1054e10a815281530e340544277883e1182097c31b065e04bc101c377193104be0c28047038a0c1c08e80a100de15f43808d29040604bc22080d5081a4932101c369040508260c681848407337c18641ed85ce057a0ddc5ad211a080a091c1231791054e0f6888c8173054c4d4404b8852108c02584b6816309dc13d81bb08b602e40e6820901620a261b180d084ef06ec22d80b9039a082424982cf04ee25941d5834520023eb429b8985130633a4336813507e909de1d5833a837708240dd8a75092609dc16741bb817208240e68363051206ec8f48bd48513073417f91e908ce223205cc209063609b41678363075a09ec13b845b01720cd44b7427b925e116c53a426d85fe0bc2104c27b04da082213dc277059e2f6413d830707e20eec1d0816717a60e5492491d30f8207343c392f5084e223213dc97d17b229d462f8b191e4e49445a84277858625f2104c2cf057e0822136c45b00622622104cac908b625020d9c3bb030904ee9ad909d069204ea054c67921c63f3a053d1bf04364be41be407b802a0e64024811d023600ec06480bf00f606d42da936704d2029c20f82f0814f105c8b58e3f0be6026420f808f22ba073422a820519aa06141e281b308b101ee00a811d0236032420e80bf0092003c1cc8365014e02bc0e6807b083e023c109827718660dcc054813503ea08249ad845102bd))) (q (q (ReplayFast.packedGroup 6 0x9421440078006009401f8425000600fc02d807900d6010c1f78377008e012c03090ed264e436c110821d077244241f2800707b90186001803f00c201ac03482ff070901a6001832f008601e403583110d1a0ddc01f804700b6012c030912506a20fbc16c888d0cde01a49e093db00ee06a491b9323000e464c03840779bb60a8c1108fd7281d01860358079000600fc1978043008e016c0258185062230ac99c888d0d1a018417280690772032c7fe406981f203ec6b0828680c30cbc346888d00f20c44001807725ce01fc07d828680970ddc0e2830707e20f6c87387bb064a0f72023c003007e1dfa021c03f00064a3408e8c2b023e11246b887bb07b900fe03c803f065e10640308377000601e418880430d1a38fc023804b1a2e06b48a58cbf237e42740ac828105220f6c4468357026a07f40be838d00fe042a025c04b00d1011e0308003251a047465f804724c60bfc12f40698b9a0c02023c00300d2354a021c377000628041be804700860302023c08103f60ddc5008079065e0c4403085eb09a2000c0af8047286235842e3944480ef22341a3809080c3018403b85b50be6175c86680bd0832000c39a808d023e0e6c217832f000601e4035888d062221e407b83db02020a1a046c7350102000c08f40618c0616d420c85f3219a113c19785d71982045c22780c900c101de2da832f0832113c8b58cc11dde0324025406b80f200fe1a9803e80d31924182403f80f20d0c0018077007e000c012801700f232dc03487c5219a03042d885b5221e50249628cdd18e24c9c14a923480d3000c0128425224a092c1f78c2b01920a8a01fc03f00d601a40dc406b8c8608ca034c0bd0c8604a201fcd9f049208ec1178f6f1e2a02f479c40059fde40fa001c2d900f2000c01f9335000a40140689003077d00fe001800500f2009416c83ad065e025420f841b007e3224034812d00d60d4c8d383db07761a3407d859b0bd2113c1cd861302dd01ae16c83ad065e025401f812d063a106c20f858700d6166c06481e72626301a035c1c50236113c0ee831280d311141f883bf0db20d4c2cd800f1e3a161a01fd00307a1000e00281a1083a107c1bc80790306061403c8025000a060c20e825d083e00fc8b582410006019e18484588007009403c80050306107412e841f0b360bc416c82e3007e45ac03380c919921cd40018433237e08ac17f86c106aa0b440348c7507663b6a034c0990485019e99a888d026203c201fc41f083a00fa002c079011a06440028067015a084c03c808f044202348648c2b00d203241814069836a4ce46858c2a80cf019c0028041004a01e404681e10136477c20d806903060a7443f919102260912033c0050082009403c808d0772019c0f0809b23be106c1f788db00d2083412c84cb000608f4122887b1309019e1dc800500f20234150804918560fbc047800707ba08848644007a21a187c1158cd6800b009403c808d08420cbc002806700d6001c9d583f080d7019c002807901020ee412891090732462c860881a80cf00140128079011a10841978067089e166c860844303be0d4c1a1887f019e16240bf4067800a01e4046806b0126019c9d483530b0d024e03c835300d60a740b88005004a01e40468421065e161c9f587352752024c40d81df06861a3436c83bd016e05d2035c079000a029c0548079004a0234210800500d60d5419793a907ed02a6035849b27520d4c1858c3d0b6e0a7c4ff8104814f01e404687bb06a60d0c0dc4005804a01e40468421065e0cf40c2808f000a02b4109809506ee10cc05483b9015e0d441688d290172234422784970266166c29082f703da000c053828f07b902e60128079011a1084057835105a20124150809508664b2c1158f692102331c0538446815f012415092e70182301c1158f688153009403c808d08420cbc5f48079004a02342108343067a0cbc1bb838702960cb453d8d230245029e11e8225056a095c79f4099856a095a046c41d02b602348e1829c811b166c1cd851504ed01e6009800900ef033c15f8976800f001c7f2402580ee0094046841508c201e4864408d804a0234197848d1ae1023603b802508c201e46b8408185820ad44a740778bb217cc209840f007f16bc6648460804b0094046841120be1dfa012c08d00ee02042c084050812478c01287350736146c2178099085602bc01f809b04264db424082c9030a04ca04cc5e7082a1dfa012d1e305b2113c664849711a2011417180e1085e083c106831b004a0b943b78133012f06cc1a940818102023403b82d906be16ec66482e306361054197840b230a025c246809911b60d4a04cc5bb089e0474a074097811a02041af85bb010218c41ee408185b20202046c2d90bb2103c2da835f010310b42b48735073501de0468081012e032403b8cb908220de204bc391036d01de0408013011a03240b286130bce092c1c880768103023404083fb05b2026403684112752025c1d6848d028a0a2c14e800701e9026682f824a812319fc6d040818102023620a832f091a092a040c00908c20e4403c824b00ef06dc036841101c64ea2002c1c7000a127c116405b83a62f3412482aa809f197c004815f0cc204fc0278bb514f607141f8813718ba438c15d82af16522d8c34082530caa00b2027c72903a1011e1be8c9f008e) (ReplayFast.packedGroup 6 0x9e00b806b000e047c08e857d0d86192400fc017023e04740038ec91aee01ac0cb819d1c6215f47024017802e105c0088e3f003d001e0038017802e112a003c4130022007c20f84130022001c010c6491af9001e20f811d023e0284006800708260044324841f023e047420c8413029603fc75a8e951d8a020c017822f00ca382c042857d0df601a471b401f8c861924776400d801a060c19e82df001a060c346813708a5003609b800d003e0b6c025811d023e00842be81dd01d2039419783630a1e004c19e8329038a096c0c3812d005203041ce808704d203ec97493d3004d00a6051919c8043121c0098021069e007c197800d05b6012c08e80e9023e073419e832901f606fc65a82f70efa0b1c013c223133a28e477b4021801a007c16d804b065e1a3408e80d9067a004c1a1810d1a0a00b41178c16803f0c1c0d2400d801a004c194815f0242073400f800f05fe0d3c37581191c05007e09b86d8801b048418381c5003e006c00682c90042047c06a800f073a009c36c83bb1fb211348068d190ede45f49548d2e804f007c006801b0042047c06a839d001e0b240908307038a146c29080ab07761b62010c01f00360eb420f8021027a10c42fe83dc8043008400682c906520c1c0e28013090e0fc41b0837106a61494a02846d05a633fa010c3ad01a20cf4644841f060e07140d781b500b5007e068802102421b640688021003e009c1d68013039a0cf4194800f01f6017c072870111ee084c2c5811f230a1f8c65a80110c921002013c0d1004204841948307038a1b6435882930a4a199c237401f8242007c00786d88043004c1f88063030d007e09e80d106520c1c0e286230d620084292401180d600a475f84550022059c253801f084201640cc84a3006a064c702820b1cfe068c569401f805201347644011804e38c401480111d7e01d40288da31e8202542e9806f00e23e8c00f8f9b046205443418ad2803f014401480130022368c04a806f2006049c70c8ebf00ea3d0403285d307fe1ddc39f877120c201ac00f841d012e3e1401b802b022a017473f8225008901767c283cf00c20acc1328fa108720faa015c11b1bde00ac990805c80a300a403a82f10022007c75f8d771d1e02540378071005a1284028811b008e2b4c1e28c8d044a00ac73f40519d7e014401480111aee0254038802d094201bc03a8e8f026a115400f8013022a2b4c6468225083a091c73f8097094a3ac403082b304ca11d410b8bda80e31a34037c455040a412c0f240518022014408e811f0afa35a2028c0290722004c04a8051024e07d4109900302360cfc07283b102b9014601480751c2a014411282311cfe386c2da83cf22d6387c34a8e2080a33afc01480751c2a01942e983ff0eee1cfc22a8c3f227609fc70e913d040a014471040279c6201ac014802700e201bc7504071812a004c0388329217501c60938013215901be764819f1c0901869098c2b084501660148ec880af004c1a9404d804e012c04a804d1cfe16d4106800f0db204dc03d404da096015c75f804d00ca174c20187770e7e00a4112913b08aa38fc1028c171f61015e26e806a809b3a3c8e18026805300446bb80290096015c026838302960ddc19780131d4238c41a9818107e211fc53d8a251452305c11b404d809a015e0a5832f0d1a00b41a38c16809b3a8420f81a31d96323473f9195079e4342014c0291d42004c1978239068500ae0159366808b16b4830908f02860fa2014c32f0026025c013804b030a0e0c09b838a804f00446bb401f8392071c1098c0280233afc03e801f00d600a4026811d023e00440228425004e080c0e281dd018204bc3b78c2a808b01f408e806f023e004c8d58057008a47049b3843b0ede0f141a9405780fa3a3c2e9805901fe4a3c6a990de80230044718404d802238c400f807500fa10a4211804d1aa64a3c2d980ff196e45ac0ec812b182e3b3c02b8f44809b16cc009804d075e0eb4068818480530bc400f8011005201f408e8e3103ba004c09c83528053007c008801300520d4a015c76f198100a6197807d1c62047424a80130a69009e1978208803f004c12080111c6201f408e811f0afa007a008c01100d60654750401180220ddc013823b1cfe052c0c780708023009c11d8e7f02ce01f4009842923ca004418f81cc804f059c03e801300c2009c9478029005601dc21491e5238236d400880c9039901de1bb80718026481c702406180c201ae009824080c3065c0308ec880d3432c31985d3043101860c78ebf1c0a0ddc02c80ff010a1bf4847801302be0b4417d82f71cfe164410085ad0b563ea420c8f8680bf046c08e804b083e0e0c02f80bf00c211fc31183dc80c30ddc08e805f0036046c05f80a50392012c1c182db00c2149423785850b1a164c31080c105ae1b62030c11d1206012a02fc11b023a00ec06a800f00c2086c39a805f0092513408e841f00b5018604f811c80bf003c08e86d90095016e34690c907c1012e178841f039d011e56982bf1785010e0048310807f017c1c44025806225ca00bc64707e5001e14a8c00800701ac00382d9075a01e40c18003000e009401f801705e20c4421182ff196e4f7c0c284230b6617cc2c5934922d60f1c016804323ca0952021c02d08ba0bfc04582dd020618ec43c80c51a1e35ba01fc003000e)) (q (ReplayFast.packedGroup 6 0x11402c80291631001e002800105fe09ba002c005000200240088007002e012401c87230f96491c50489c509c601ac0c1832f006a36f200bc9bf23a62c92003cb1f008a2f82002c00100220a240218007138a0504002807b1641001e000804323d22f7a002c5530002010c38d8fe1216e27145d54001804e0044000802102ee1c7401b4001802e00440028083000236ea002c0170306013402380170022075403e8027000e00144f84017802200d416c8025120607540c18047003e018c01f805b007600c400d8033010900460288011039a005c1e083a9070e0d140328fad07862f4c03c8756802f00740288011039a07543b5805301f6005c17f8ef70c562cea00bc179002d014e0288011039a1dac00e847d172d00760288011039a00745dd8059178d00de00487d112861a045cb4011804e00245cb800900a2004402c8bc7006e14dc340906f128601ac3e887d30e3a1bcc431805316ea18bc5e084771585014601580510636022401389f081130cbc035837700a227141c98bc080a31264028801d81120072028c009141201441274089a4a2021e3b58bae803b01445ae91e923a62d640f48b56800f00e45884003800e000a007c01d001d021600384aa800300040584083857a003a040c0ef001d006600c800e80ff000407b407d80021bc203dc1cb001d01e6000828c80ef000424d40738002477a02ac00100a901c6000908480df00043d7406b80022232034c0010dd1019e000838080cb40bc00740638002503a030d3dd001d017e000933480bb00049d4405b9ac2003a02cd34b001d015e00390f680a7451400740519e4e003a026d0bf001d012e00080071a010126421800e808b317c007403f800243f201ec001013500e6059800e806f02d400740358002034a018c001019900b615d800e804f0b0c0074025800e0ba200bc001001e03e407d889b1bc1003e000800f004e00c40008027001e00240e6801709c600d417f801f1315005e00383a10002003c0138031002e0004007803505fe009c01681f3004900b6000800f006a0bfc0138009039a009419c8ea30002003c0138ca9006a0bfc00481cd005a0f148b589450be20aa469b8d351c4a257c040825103d900d61788017865e005a007c001001e25da017c007005d00b6000819a801f00044b7800700020f04007887f005a0dfc1fe402d800200b44c1400f804e00d400781cc805b00d4016400f82da13741d28345087e4dbc044927d001e0c3c282846306ba07c42f685ef0faa0ab43208647278e17d42bf4035800e0f04017c31b034900b601383588057001c230402986ee10f2013c00103061942010c00708f1007e00383a0802f00043284015807206ea009c32f020d00460048bba801f0ccc957400d801a0b4491084ad0c4e00240af8ce0801b48845ee8537001a09ac5da400d85a2013a003c38f001a001c021830714fa1dac5d5400d871e25b2003c001071e0cc2002c16b1b6d000e000832b08ca322a000c0010322000c0008015000e16bc1268115048e0ae2001c01f0003004c120800f0042004400b801504fe001400386030002003407f87c5206640d48408d7b1d86376c2e185dd058e000c04a8e93005a10cc1588c3f00ca00fc39d873d1bbe1dd414b879b0806051c11a8c37025a106c70483131d6600dc0228e82802f005c3258010802f003c00280210c9635dc2088016804305140884017802a003c246829d04e6001c20a811506f20b1a00ac013001e00340c28013000e00840d08241082e16bc8b5841f01f600540078066802b001c301800100ae005c1e28021012a005400191bf289a43249f5826524ed005607d8013001e0c44193800d08be3b3c00a8a25142e0ed43258088802b015c00a8013001e0c4407f802702d62a8c570885d05dd009e22f912a804303ec00fc0051aee190c6bf4017800a012c6c24015801e0bfc02583e7000a001c006811d023e028439a8c0121fe35ca001c58d00060b1a007c32f0762060c003800d0026003c00a811d002e05741134015800e060c163800f22320cbc22a8191065e16bc20b916b0409003e197800701a20d8c0c18623009212e2002c007001a004c03e811d023e007c01080270b5e003c197818301a212441d8822706c632d40ae91990009003e013807d023a3d9c014802700fa0474003800f01d6173c00a83770026090400f800d02ba0272014c643002100560098241000e009c03e811d001e03ac2e7801f1ece0044321845c801f001c03e811f003e00a40a58203002a001c01385af001e162c2f9400f804e01f408e8f670022001c2d7801f023e0b54015800f0c42056c321821e80571874071861e802b001c013807d023a0084006811f014203f402b85af001a0a8400a83b9208e0a6c687402980fa0474006811f014203f400992f7193200a41204027803e01f408f811d0142001c0068013004e10a421580730892326407e81cd005300f4242834b05b9009e03e811f000e080c1978425056e0642010c07d023e001c1b38021065e080c1084021823e10a42158825091a16e4095401f80fa001c0068013002e0cbc0c24017823a047c050800d00a615f41788017030603441d880ed06c6326403a842b02c200143114017801a004c0c24007802e001c00f86491db1005e013806b002e065c00f86491c6d005e00b8021003d) (q (ReplayFast.packedGroup 4 0x40fc9cc8054800f00040038003031a002c1978183076229ec03484e30101002e0058007800a11340308003800e063400683770006002a006c18d00be001c006800b215a0cbc008400d802a0004002801b000e29ec271800d06fa0cbc00980d70282389a009c18d00be001c002800d215a0e5c00b804106820b2c009868a802f412c003818d00be42b4197803d00da11a42ee802b0002001c53d84e3000a00341be8016803700040038a7b09c60634002800d06fa019c03b806d00160cbc265818308d2069c8258017843618e2006c18d002a0cbc001800d241a0054197826d00090056346800d800e002c197800d00232374068400d800e0634038400b88f600042474007800e00141dd805707e2124c0e2818d001a007c0c18187025a002c008825303f100461688627000a013c659400b8016003600280070926007c0064007800e003e0c1817280170014249802b0836107c1ed82eb089e08ac8408190800f007c00283db036206341f8806700e60eec02b805d0082001c3f1832f0016001424980e7005a008a005c0050926188c76c8eb51d0a370427180390029001e005800507b6001c672807e800f00142498b8b00b2003a002c00512da011a002c289004e2f1c02c8bbb23a600a45e04001800e00140008009010e2822002c011000a) (ReplayFast.packedGroup 2 0x600640004003801e000c0e64001800600040028027005e265a002c00300860cbc001800900560732001c003065e05ca001c007031a001400183c7005601bc0304005805600141dd83db04da000c00383c70312018403a80350096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30069 : (runProg 6 (evenMask 217) (s30069,get4 s30069 0) p30069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h39 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4060 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,Z5027,Z907,Z907⟩,⟨(R Z1789 u36 36),Z5990,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2731,(R (R Z7188 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z162,Z4348,Z162,Z162⟩,⟨(R u24 Z1149 24),(R (R Z5290 u39 39) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2161,Z6250,Z2161,Z2161⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7404 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z354,Z4651,Z354,Z354⟩,⟨Z1352,(R Z5443 u91 91),Z1352,Z1352⟩,⟨(R u45 Z2298 45),Z6542,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z7492,Z3357,Z3357⟩⟩,⟨⟨(R Z559 u91 91),Z4874,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1500,Z5619,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3708,Z7738,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5200 u39 39) u84 84) u103 103),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6052,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2783 u120 120),(R Z7270 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5332 u39 39) u84 84) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,(R (R Z6322 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3067 60),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z406,Z4745,Z406,Z406⟩,⟨Z1383,(R (R Z5482 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z6606 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩,⟨⟨Z585,(R Z4938 u84 84),Z585,Z585⟩,⟨(R u93 Z1535 93),(R Z5673 u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z6837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3760,(R Z7800 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4254 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z5227 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7310,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z277,(R (R Z4523 u39 39) u103 103),Z277,Z277⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5361 u84 84) u91 91),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨Z3195,(R (R Z7454 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z472 14),(R (R (R Z4791 u39 39) u84 84) u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1429 60),(R Z5527 u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2360 109),Z6660,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R Z7605 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z616 u80 80),Z4959,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1606,(R (R Z5725 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3873,Z7833,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4294 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1098 24),(R Z5251 u91 91),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),Z7367,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z323 u39 39),Z4614,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1329,(R Z5406 u84 84),Z1329,Z1329⟩,⟨Z2255,Z6432,Z2255,Z2255⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z509,(R Z4826 u91 91),Z509,Z509⟩,⟨(R u93 Z1484 93),Z5567,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),(R (R Z6733 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3620,(R Z7707 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z771 u80 80),Z4989,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,(R (R Z5821 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u84 84),(R (R Z5034 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1801 100),Z6006,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u56 Z2749 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z166 u36 36),Z4370,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1161,(R Z5313 u84 84),Z1161,Z1161⟩,⟨Z2177,Z6270,Z2177,Z2177⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z360,Z4676,Z360,Z360⟩,⟨Z1356,(R Z5448 u91 91),Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z6558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,Z7498,Z3375,Z3375⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4881 u39 39) u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1504 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3718,Z7749,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4198,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R Z5206 u84 84),Z992,Z992⟩,⟨(R (R u100 Z1869 100) u104 104),Z6066,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2787,(R Z7291 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4469 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5340 u84 84) u91 91),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2210,(R (R Z6330 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4772 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R Z6614 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,Z7554,Z3463,Z3463⟩⟩,⟨⟨Z594,(R Z4943 u84 84),Z594,Z594⟩,⟨(R u29 Z1556 29),(R (R (R Z5680 u39 39) u91 91) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3765,(R Z7805 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4262 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1008 24),Z5233,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7318,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z289,Z4529,Z289,Z289⟩,⟨(R u93 Z1286 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z6380,Z2238,Z2238⟩,⟨Z3209,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u14 Z478 14),Z4800,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1451,Z5535,Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R Z6672 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4968,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5732,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6994,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3878,(R Z7842 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z5259,Z1127,Z1127⟩,⟨(R u109 Z2121 109),(R Z6202 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,(R (R Z7376 u64 64) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z331,(R (R Z4623 u39 39) u103 103),Z331,Z331⟩,⟨Z1337,Z5420,Z1337,Z1337⟩,⟨Z2269,Z6440,Z2269,Z2269⟩,⟨Z3320,(R (R Z7477 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z518,Z4836,Z518,Z518⟩,⟨(R u93 Z1488 93),(R Z5587 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6756 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3637,Z7715,Z3637,Z3637⟩⟩,⟨⟨Z776,(R Z4996 u91 91),Z776,Z776⟩,⟨(R Z1736 u36 36),Z5838,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2626,Z7082,Z2626,Z2626⟩,(R Z4002 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z5042,Z934,Z934⟩,⟨(R u100 Z1848 100),Z6016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2769,(R (R Z7200 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u100 Z176 100),Z4386,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1190,(R Z5318 u84 84),Z1190,Z1190⟩,⟨Z2183,(R (R Z6300 u16 16) u80 80),Z2183,Z2183⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7416 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4736,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1362,(R (R Z5456 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6578,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,Z7516,Z3413,Z3413⟩⟩,⟨⟨Z568,Z4923,Z568,Z568⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5641,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2514 113),(R Z6810 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3729,(R Z7774 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4210,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z996 24),Z5213,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1920 u103 103),Z6080,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z255 14),(R (R (R Z4484 u39 39) u91 91) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u24 Z1212 24),(R Z5345 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2219,(R (R Z6338 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z4777,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1418,Z5510,Z1418,Z1418⟩,⟨(R u45 Z2335 45),(R Z6622 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,(R Z7566 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z601,(R Z4947 u84 84),Z601,Z601⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5687 u91 91),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2550 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3830,(R Z7813 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4277 u84 84),Z88,Z88⟩,⟨(R u93 Z1070 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),Z6146,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2928 113),Z7347,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z296,(R (R Z4590 u39 39) u103 103),Z296,Z296⟩,⟨Z1307,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1307,Z1307⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z495,Z4806,Z495,Z495⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R Z5551 u39 39) u103 103),(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u45 Z2395 45),Z6690,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3595,Z7624,Z3595,Z3595⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4973,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5741,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7030 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3882,(R Z7851 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4321 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨(R Z2994 u124 124),Z7393,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z343,(R (R Z4627 u39 39) u103 103),Z343,Z343⟩,⟨Z1344,(R Z5431 u91 91),Z1344,Z1344⟩,⟨Z2275,(R Z6504 u104 104),Z2275,Z2275⟩,⟨Z3331,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z536,(R Z4842 u91 91),Z536,Z536⟩,⟨(R u93 Z1492 93),(R Z5593 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6779 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3644,Z7720,Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5004 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1751 100),Z5964,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7148 u104 104),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,(R (R Z4019 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z5195 u84 84),Z960,Z960⟩,⟨(R u100 Z1858 100),Z6038,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2779,(R Z7265 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u100 Z185 100),Z4402,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1195 u88 88),(R Z5325 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2187,(R (R Z6314 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u60 Z3060 60),(R (R Z7420 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4740,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1370,(R (R Z5473 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z6590,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩,⟨⟨Z575,Z4928,Z575,Z575⟩,⟨(R u93 Z1528 93),(R Z5657 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6816,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3739,Z7794,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4224 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1000 24),Z5222,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1940,Z6088,Z1940,Z1940⟩,⟨(R u56 Z2841 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4494 u91 91),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5354 u84 84) u91 91),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2224,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2224,Z2224⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4786 u84 84),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1423 60),(R Z5521 u91 91),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6636,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3498,Z7584,Z3498,Z3498⟩⟩,⟨⟨(R Z612 u80 80),(R Z4954 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5696 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3860,Z7823,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4286 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2045,Z6170,Z2045,Z2045⟩,⟨Z2942,Z7360,Z2942,Z2942⟩⟩,⟨⟨Z300,Z4595,Z300,Z300⟩,⟨Z1322,(R Z5397 u84 84),Z1322,Z1322⟩,⟨(R u60 Z2248 60),(R Z6418 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7469 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z505,Z4817,Z505,Z505⟩,⟨(R u29 Z1469 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),(R Z6710 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3615,(R Z7632 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4980,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5794 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z5280,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨(R Z2998 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4632 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨(R u100 Z2283 100),Z6518,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3341,(R (R Z7486 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z545,Z4852,Z545,Z545⟩,⟨(R u93 Z1496 93),Z5602,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6786 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3677,Z7728,Z3677,Z3677⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5010,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨(R u113 Z2713 113),(R Z7172 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4061,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R (R Z5029 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1791 u39 39),(R Z5998 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R (R Z7191 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z163 u36 36),Z4350,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1154 24),Z5296,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2164,Z6254,Z2164,Z2164⟩,⟨(R u60 Z3009 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4656,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1353,(R Z5445 u91 91),Z1353,Z1353⟩,⟨(R u45 Z2302 45),Z6546,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,Z7494,Z3359,Z3359⟩⟩,⟨⟨Z560,(R (R Z4876 u39 39) u103 103),Z560,Z560⟩,⟨(R u29 Z1501 29),Z5623,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3710,Z7739,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4190 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u91 91),(R Z5201 u84 84),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6058,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2784 u120 120),(R (R Z7271 u64 64) u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4449,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1202 24),(R Z5334 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2198,(R (R Z6324 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z3068 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4749,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z5483 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2326 109),(R Z6608 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,Z7546,Z3458,Z3458⟩⟩,⟨⟨(R Z588 u16 16),(R Z4939 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,(R Z5674 u91 91),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z6856 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3762,(R Z7801 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4256 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z5228,Z1005,Z1005⟩,⟨Z1960,(R (R Z6110 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7313,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z283,(R (R Z4524 u39 39) u103 103),Z283,Z283⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨Z3198,(R (R Z7455 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z475,(R Z4793 u84 84),Z475,Z475⟩,⟨(R u60 Z1431 60),(R Z5530 u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2361 109),Z6664,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3564,(R Z7606 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z617 u80 80),Z4960,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5726 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,(R (R Z6943 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3874,Z7838,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4306 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),(R Z5252 u91 91),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2095 45),Z6190,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2965,(R Z7370 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z325 u39 39),Z4615,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1330,(R Z5410 u84 84),Z1330,Z1330⟩,⟨(R u60 Z2258 60),Z6434,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3317,(R (R Z7474 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z510 u78 78),Z4827,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1485 93),Z5570,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6734,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3632,(R Z7708 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z772 u80 80),(R Z4991 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1733 u36 36),(R (R Z5823 u39 39) u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2615 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4070,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u84 84),Z5036,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),Z6008,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2750 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4374 u91 91),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1167,(R Z5314 u84 84),Z1167,Z1167⟩,⟨Z2178,Z6282,Z2178,Z2178⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z363 24),Z4687,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1357,(R Z5449 u91 91),Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,Z7499,Z3385,Z3385⟩⟩,⟨⟨(R Z564 u91 91),Z4887,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1505 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3719,Z7752,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z5208,Z993,Z993⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6070 u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7293 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4470 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1209 24),(R Z5341 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2211,(R (R Z6332 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4773,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,Z5494,Z1415,Z1415⟩,⟨(R u45 Z2331 45),(R Z6616 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R Z7556 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z595,(R (R (R Z4944 u39 39) u84 84) u103 103),Z595,Z595⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5681 u39 39) u91 91) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),Z6875,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3774,(R Z7806 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4265 u84 84) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R Z5235 u91 91),Z1009,Z1009⟩,⟨(R Z1971 u104 104),Z6130,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7328,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨(R u93 Z1287 93),(R Z5383 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,Z4802,Z483,Z483⟩,⟨(R (R Z1460 u84 84) u91 91),Z5536,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6676,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3575,Z7618,Z3575,Z3575⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4970,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5733,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R Z7009 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3879,Z7843,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4316,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R (R Z5260 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z6204 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z7377,Z2990,Z2990⟩⟩,⟨⟨Z332,(R (R Z4624 u39 39) u103 103),Z332,Z332⟩,⟨Z1341,(R (R Z5423 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u100 Z2270 100),Z6442,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3321,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4838 u91 91),Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R (R Z5590 u39 39) u91 91) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,(R (R Z6764 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3639,Z7716,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4997 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5855,Z1737,Z1737⟩,⟨Z2628,(R Z7120 u104 104),Z2628,Z2628⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4091 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5045,Z936,Z936⟩,⟨(R u100 Z1852 100),Z6030,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2770,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z178,(R (R Z4390 u39 39) u103 103),Z178,Z178⟩,⟨Z1191,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1191,Z1191⟩,⟨Z2184,(R (R Z6306 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u60 Z3054 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u24 Z372 24),Z4737,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1365,Z5457,Z1365,Z1365⟩,⟨(R u109 Z2318 109),Z6580,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩,⟨⟨Z569,Z4924,Z569,Z569⟩,⟨(R u29 Z1509 29),Z5645,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6811,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3733,Z7776,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R (R Z5214 u39 39) u103 103),Z997,Z997⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7300 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4486 u91 91),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u24 Z1213 24),(R Z5347 u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2221,(R (R Z6340 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z455,Z4782,Z455,Z455⟩,⟨Z1419,(R (R Z5513 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6624 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3491,(R Z7580 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z605,(R Z4950 u84 84),Z605,Z605⟩,⟨(R u29 Z1567 29),(R Z5688 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3854,Z7818,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4278 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6154,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7351,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4591 u39 39) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1310,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1310,Z1310⟩,⟨Z2243,Z6408,Z2243,Z2243⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),Z5552,(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6692,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3596,Z7627,Z3596,Z3596⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4974,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5789 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z7055,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4322 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5266,Z1141,Z1141⟩,⟨Z2150,Z6218,Z2150,Z2150⟩,⟨(R Z2995 u124 124),Z7395,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z347,(R (R Z4628 u39 39) u103 103),Z347,Z347⟩,⟨Z1345,Z5432,Z1345,Z1345⟩,⟨(R u100 Z2277 100),Z6510,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3333,(R (R Z7483 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z539,(R Z4847 u91 91),Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z5596 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2484 u80 80),(R (R Z6780 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3645,Z7721,Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5005,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1752 100),(R (R Z5970 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7150 u104 104),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(R (R Z4020 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R Z5196 u84 84) u91 91),Z962,Z962⟩,⟨(R u100 Z1859 100),(R (R Z6042 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2780,(R Z7266 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z188 u84 84),Z4414,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1196 u88 88),(R Z5327 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2188,(R (R Z6316 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4742,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1376,Z5474,Z1376,Z1376⟩,⟨(R u109 Z2322 109),Z6594,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7525,Z3451,Z3451⟩⟩,⟨⟨Z579,(R (R Z4929 u39 39) u103 103),Z579,Z579⟩,⟨(R u93 Z1530 93),(R Z5658 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),(R Z6817 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3756,(R Z7797 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4226,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),(R Z5223 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,Z6090,Z1943,Z1943⟩,⟨(R u56 Z2843 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4506 u91 91),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5356 u84 84) u91 91),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2225,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2225,Z2225⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4787 u84 84) u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1425,(R (R (R Z5524 u39 39) u91 91) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2356 109),Z6638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z7586,Z3500,Z3500⟩⟩,⟨⟨(R Z613 u80 80),Z4955,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3861,Z7824,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4288 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,(R Z5247 u91 91),Z1091,Z1091⟩,⟨(R u56 Z2046 56),(R (R Z6174 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2946,(R Z7362 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z308,Z4596,Z308,Z308⟩,⟨Z1323,(R Z5398 u84 84),Z1323,Z1323⟩,⟨Z2249,Z6422,Z2249,Z2249⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4818 u39 39) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1473 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6712 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3616,Z7688,Z3616,Z3616⟩⟩,⟨⟨(R Z750 u13 13),Z4982,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5796,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3974⟩⟩,⟨⟨⟨Z139,(R (R Z4339 u39 39) u103 103),Z139,Z139⟩,⟨(R Z1145 u88 88),(R (R Z5285 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,(R (R Z6234 u16 16) u80 80),Z2157,Z2157⟩,⟨Z2999,(R (R Z7401 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4642 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1349,Z5437,Z1349,Z1349⟩,⟨(R u100 Z2286 100),Z6524,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3351,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z547,Z4854,Z547,Z547⟩,⟨(R u93 Z1497 93),Z5606,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3689,Z7730,Z3689,Z3689⟩⟩,⟨⟨Z883,(R (R Z5021 u39 39) u103 103),Z883,Z883⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4062,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R (R Z5030 u39 39) u103 103),Z926,Z926⟩,⟨(R u100 Z1799 100),(R Z6000 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u56 Z2736 56),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z164 u36 36),Z4362,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1155 24),Z5301,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2171,Z6258,Z2171,Z2171⟩,⟨(R u63 Z3012 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z357,Z4666,Z357,Z357⟩,⟨Z1354,(R (R (R Z5446 u39 39) u91 91) u103 103),Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z6550,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,Z7495,Z3372,Z3372⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4877 u39 39) u103 103),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1502 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3715,(R Z7741 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4192 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z990 24),(R Z5202 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6060,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2785,Z7272,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),Z4450,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5335 u84 84),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2199,(R (R Z6326 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3072 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4768 u84 84),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1385,(R (R Z5486 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2328 109),(R Z6610 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7552,Z3460,Z3460⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4940 u84 84) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5675 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3763,(R Z7803 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4257 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1006 24),Z5229,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1967,Z6114,Z1967,Z1967⟩,⟨(R u56 Z2852 56),Z7314,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z285,Z4526,Z285,Z285⟩,⟨Z1254,(R Z5366 u84 84),Z1254,Z1254⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨Z3207,(R (R Z7456 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u14 Z476 14),(R Z4797 u84 84),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1432 60),Z5533,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2363 109),Z6666,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3566,(R Z7610 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4961,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1639,(R (R Z5727 u39 39) u103 103),Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3875,(R Z7839 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4308 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),(R Z5253 u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2110 109),Z6194,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z7371 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z328,Z4616,Z328,Z328⟩,⟨Z1335,Z5418,Z1335,Z1335⟩,⟨(R u60 Z2261 60),Z6436,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3318,(R (R Z7475 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4830 u39 39) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1486 93),Z5575,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6735,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3633,Z7712,Z3633,Z3633⟩⟩,⟨⟨(R Z773 u80 80),(R Z4993 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u36 36),(R (R Z5826 u39 39) u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2616 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u84 84),Z5037,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1846 100),Z6012,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2754,(R (R Z7198 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z172,Z4378,Z172,Z172⟩,⟨Z1186,(R (R Z5315 u84 84) u91 91),Z1186,Z1186⟩,⟨Z2180,(R (R Z6294 u16 16) u80 80),Z2180,Z2180⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4734,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1358,(R Z5452 u91 91),Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R Z6570 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3408,(R Z7500 u64 64),Z3408,Z3408⟩⟩,⟨⟨Z565,(R Z4921 u84 84),Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5636,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2512 113),Z6804,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3722,(R Z7762 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4202,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z994 24),Z5209,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1905 109),Z6074,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7296 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z244,(R (R (R Z4481 u39 39) u91 91) u103 103),Z244,Z244⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5343 u84 84),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2212,(R (R Z6334 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4775,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,Z5497,Z1416,Z1416⟩,⟨(R u45 Z2332 45),(R Z6618 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3467,Z7562,Z3467,Z3467⟩⟩,⟨⟨Z599,(R Z4945 u84 84),Z599,Z599⟩,⟨(R u29 Z1564 29),(R (R (R Z5682 u39 39) u91 91) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6878,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3806,(R Z7808 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4266 u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5236,Z1042,Z1042⟩,⟨(R Z1972 u104 104),Z6134,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2921 113),Z7330,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4546,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),(R Z5384 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z6386,Z2240,Z2240⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z488,Z4804,Z488,Z488⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z5537,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u45 Z2386 45),Z6680,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,Z7619,Z3589,Z3589⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4971 u39 39) u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5736,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7017,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3880,(R Z7847 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4317,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,Z5261,Z1131,Z1131⟩,⟨(R u109 Z2128 109),Z6210,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,Z7379,Z2991,Z2991⟩⟩,⟨⟨Z334,(R (R Z4625 u39 39) u103 103),Z334,Z334⟩,⟨Z1342,Z5424,Z1342,Z1342⟩,⟨Z2272,Z6494,Z2272,Z2272⟩,⟨Z3323,(R (R Z7479 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z522,(R Z4840 u91 91),Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z5591 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,(R Z6771 u104 104),Z2473,Z2473⟩,⟨Z3641,Z7718,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5000 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1749 100),Z5954,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7124,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4092 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5049,Z941,Z941⟩,⟨(R u100 Z1853 100),Z6034,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2777,(R Z7219 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4392 u39 39) u103 103),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1193,(R Z5321 u84 84),Z1193,Z1193⟩,⟨Z2185,(R (R Z6310 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u60 Z3055 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z380,Z4738,Z380,Z380⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩,⟨⟨Z573,(R Z4925 u91 91),Z573,Z573⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5654 u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2516 113),Z6813,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3735,Z7779,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z5215,Z998,Z998⟩,⟨Z1936,Z6084,Z1936,Z1936⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7301 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4490 u91 91),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5350 u84 84),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2222,(R (R Z6342 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,(R Z4784 u84 84),Z459,Z459⟩,⟨(R u60 Z1420 60),Z5515,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),Z6630,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,Z7582,Z3495,Z3495⟩⟩,⟨⟨Z607,Z4952,Z607,Z607⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5691 u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2552 113),(R Z6909 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3858,Z7820,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4280 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5241,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u104 104),Z6156,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2934 113),Z7353,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4592 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1311,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1311,Z1311⟩,⟨(R u60 Z2245 60),Z6410,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3306,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z500,(R Z4814 u91 91),Z500,Z500⟩,⟨(R (R Z1465 u84 84) u124 124),Z5553,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z6696,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,Z7628,Z3613,Z3613⟩⟩,⟨⟨Z724,Z4977,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5790 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z7064,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R (R Z5277 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,⟨(R Z2996 u124 124),(R Z7397 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4630 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1346,Z5434,Z1346,Z1346⟩,⟨(R u100 Z2279 100),Z6512,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3337,(R (R Z7484 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z542,Z4850,Z542,Z542⟩,⟨(R u93 Z1494 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6782 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3649,Z7723,Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1753 100),Z5974,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2705 u61 61),Z7154,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4099,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z5197 u84 84),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u100 Z1860 100),Z6046,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2781 u120 120),(R Z7268 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z194,(R Z4422 u91 91),Z194,Z194⟩,⟨(R Z1197 u88 88),(R (R Z5328 u84 84) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2189,Z2189⟩,⟨(R u60 Z3062 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4743 u39 39) u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1380,Z5475,Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z6602 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7532,Z3452,Z3452⟩⟩,⟨⟨Z580,Z4932,Z580,Z580⟩,⟨(R u93 Z1531 93),(R Z5661 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R Z6831 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3758,(R Z7798 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1002 24),Z5224,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1945,Z6092,Z1945,Z1945⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z270,(R (R Z4521 u39 39) u103 103),Z270,Z270⟩,⟨(R u24 Z1218 24),(R (R Z5357 u84 84) u91 91),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2229,Z6350,Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4788 u84 84),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u60 Z1426 60),(R Z5525 u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),Z6656,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩,⟨⟨(R Z614 u80 80),Z4957,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),Z5719,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3866,Z7828,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4289 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z5249 u91 91),Z1095,Z1095⟩,⟨(R u56 Z2050 56),(R (R Z6176 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z2958 60),Z7364,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z314,Z4602,Z314,Z314⟩,⟨Z1327,(R Z5401 u84 84),Z1327,Z1327⟩,⟨(R u60 Z2252 60),Z6426,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4819,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R Z6716 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3618,(R Z7705 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z767,(R (R Z4983 u39 39) u103 103),Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5800,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3982⟩⟩,⟨⟨⟨Z141,(R (R Z4340 u39 39) u103 103),Z141,Z141⟩,⟨(R Z1147 u88 88),(R (R Z5286 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2158,Z6238,Z2158,Z2158⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4643 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,Z5438,Z1350,Z1350⟩,⟨(R Z2291 u124 124),Z6534,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3352,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R Z4868 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3691,(R Z7732 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z894,Z5023,Z894,Z894⟩,⟨(R (R Z1787 u36 36) u39 39),Z5986,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2719 113),Z7174,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4065,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R (R Z5031 u39 39) u103 103),Z927,Z927⟩,⟨(R u100 Z1800 100),Z6002,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u56 Z2748 56),(R (R Z7195 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z165 u36 36),Z4364,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1158 24),Z5305,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2176,(R Z6262 u104 104),Z2176,Z2176⟩,⟨(R u63 Z3018 63),(R (R Z7408 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4667,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1355,(R Z5447 u91 91),Z1355,Z1355⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6554,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3373,Z7496,Z3373,Z3373⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4878 u39 39) u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5626 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2509 113),Z6799,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3716,(R Z7745 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4194,Z35,Z35⟩,⟨Z991,(R Z5203 u84 84),Z991,Z991⟩,⟨(R u100 Z1868 100),Z6062,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2786 u120 120),Z7275,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4462,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1206 24),(R Z5338 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2209,(R (R Z6328 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4770,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨Z2329,(R Z6612 u104 104),Z2329,Z2329⟩,⟨Z3462,Z7553,Z3462,Z3462⟩⟩,⟨⟨Z593,(R Z4941 u84 84),Z593,Z593⟩,⟨(R u29 Z1555 29),(R Z5678 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z6871,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3764,(R Z7804 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4258 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1007 24),Z5230,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7317,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z286,Z4527,Z286,Z286⟩,⟨(R u29 Z1255 29),(R Z5368 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,⟨Z3208,(R (R Z7459 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z477 14),Z4799,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u60 Z1433 60),(R (R Z5534 u39 39) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2382,Z6668,Z2382,Z2382⟩,⟨Z3570,Z7612,Z3570,Z3570⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4964,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R (R Z5730 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2579 49),Z6956,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3876,Z7840,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4313,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R Z5256 u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2116 109),Z6198,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,(R Z7375 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z329,(R (R Z4622 u39 39) u103 103),Z329,Z329⟩,⟨Z1336,(R Z5419 u91 91),Z1336,Z1336⟩,⟨(R Z2264 u36 36),Z6438,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3319,(R (R Z7476 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4831,Z512,Z512⟩,⟨(R u93 Z1487 93),Z5579,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3635,Z7713,Z3635,Z3635⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4994 u39 39) u91 91) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u36 36),(R (R Z5830 u39 39) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2617 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z933 u84 84),Z5040,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1847 100),Z6014,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2768,(R (R Z7199 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u100 Z174 100),Z4379,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1187,(R Z5316 u84 84),Z1187,Z1187⟩,⟨Z2182,(R (R Z6298 u16 16) u80 80),Z2182,Z2182⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z366,(R Z4735 u84 84),Z366,Z366⟩,⟨Z1359,Z5455,Z1359,Z1359⟩,⟨(R u109 Z2316 109),(R Z6572 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,Z7513,Z3412,Z3412⟩⟩,⟨⟨Z567,Z4922,Z567,Z567⟩,⟨(R u29 Z1507 29),Z5638,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3726,(R Z7769 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4206 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z995 24),(R Z5210 u91 91),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1906 109),Z6078,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7298 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R (R Z4483 u39 39) u91 91) u103 103),Z247,Z247⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2214,(R (R Z6336 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4776 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1417 60),Z5501,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6620 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3488,(R Z7565 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z600,(R Z4946 u84 84),Z600,Z600⟩,⟨(R u29 Z1565 29),(R (R (R Z5685 u39 39) u91 91) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z6879,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3823,(R (R Z7811 u64 64) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R Z4270 u84 84),Z87,Z87⟩,⟨(R u29 Z1044 29),Z5238,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1973 u104 104),(R Z6138 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2927 113),(R Z7345 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4547,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1304 u91 91),(R Z5388 u84 84),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2241,Z6394,Z2241,Z2241⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4805 u39 39) u103 103),Z489,Z489⟩,⟨(R (R Z1462 u91 91) u124 124),Z5540,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6688 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3591,Z7620,Z3591,Z3591⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4972,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5738,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7028,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3881,Z7849,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z5262,Z1139,Z1139⟩,⟨Z2133,Z6212,Z2133,Z2133⟩,⟨(R Z2993 u124 124),Z7386,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z340,(R (R Z4626 u39 39) u103 103),Z340,Z340⟩,⟨Z1343,Z5425,Z1343,Z1343⟩,⟨(R u100 Z2273 100),(R Z6502 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3328,(R (R Z7481 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z531,(R (R (R Z4841 u39 39) u91 91) u103 103),Z531,Z531⟩,⟨(R u93 Z1491 93),(R Z5592 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),Z6774,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3642,Z7719,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5003,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1750 100),Z5962,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7145 u104 104),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R Z5194 u84 84),Z959,Z959⟩,⟨(R u100 Z1854 100),Z6036,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2778,Z7245,Z2778,Z2778⟩⟩,⟨⟨(R u100 Z182 100),Z4394,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1194,(R Z5322 u84 84),Z1194,Z1194⟩,⟨Z2186,(R (R Z6312 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z3056 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4739 u91 91),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6588,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z7520,Z3427,Z3427⟩⟩,⟨⟨Z574,Z4926,Z574,Z574⟩,⟨(R u93 Z1527 93),(R (R (R Z5655 u39 39) u91 91) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z6815,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3737,Z7785,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4223 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,Z5217,Z999,Z999⟩,⟨Z1937,Z6086,Z1937,Z1937⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7302 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4492 u91 91),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u24 Z1215 24),(R (R Z5352 u84 84) u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2223,(R (R Z6344 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3158,(R (R Z7449 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z460 14),(R Z4785 u84 84),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1422 60),Z5516,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6632,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3496,Z7583,Z3496,Z3496⟩⟩,⟨⟨Z611,Z4953,Z611,Z611⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5693 u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2553 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3859,Z7821,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2044 56),Z6158,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2939 113),Z7355,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4594,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1321,Z1321⟩,⟨Z2246,Z6414,Z2246,Z2246⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7468 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z501,Z4815,Z501,Z501⟩,⟨(R u29 Z1468 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),Z6704,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3614,(R Z7631 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4979 u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5791 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z5279,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,Z6224,Z2152,Z2152⟩,⟨Z2997,(R (R Z7398 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4631 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1347,(R (R Z5435 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2281,Z6516,Z2281,Z2281⟩,⟨Z3339,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z543,(R (R Z4851 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1495 93),Z5601,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3651,Z7724,Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,⟨(R u113 Z2708 113),Z7167,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z5199 u84 84),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u100 Z1864 100),Z6050,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2782 u120 120),(R Z7269 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4426,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R Z5329 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2191,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2191,Z2191⟩,⟨(R u60 Z3066 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4744,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1382,(R (R Z5481 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z6604 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩,⟨⟨Z581,(R Z4937 u84 84),Z581,Z581⟩,⟨(R u93 Z1533 93),(R (R (R Z5672 u39 39) u91 91) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),Z6835,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3759,(R Z7799 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z5226,Z1003,Z1003⟩,⟨Z1956,Z6102,Z1956,Z1956⟩,⟨(R u56 Z2846 56),Z7307,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z276,(R (R Z4522 u39 39) u103 103),Z276,Z276⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5358 u84 84) u91 91),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2230,Z6362,Z2230,Z2230⟩,⟨(R Z3183 u61 61),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4790 u84 84),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1427,(R Z5526 u91 91),Z1427,Z1427⟩,⟨(R u109 Z2358 109),Z6658,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3506,Z7591,Z3506,Z3506⟩⟩,⟨⟨Z615,(R (R Z4958 u39 39) u103 103),Z615,Z615⟩,⟨(R (R Z1604 u91 91) u127 127),Z5723,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2557 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3868,Z7830,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4292 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z5250 u39 39) u91 91) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6178,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u60 Z2959 60),Z7366,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z317,Z4604,Z317,Z317⟩,⟨Z1328,(R Z5403 u84 84),Z1328,Z1328⟩,⟨(R u60 Z2254 60),Z6428,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7472 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4824,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5566,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2446,Z6732,Z2446,Z2446⟩,⟨Z3619,(R Z7706 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z768,Z4986,Z768,Z768⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5817 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3986 u84 84)⟩⟩,⟨⟨⟨Z158,Z4342,Z158,Z158⟩,⟨Z1148,(R (R Z5287 u39 39) u103 103),Z1148,Z1148⟩,⟨Z2159,Z6242,Z2159,Z2159⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z353,(R (R Z4644 u39 39) u103 103),Z353,Z353⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨(R u45 Z2297 45),(R Z6538 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩,⟨⟨Z556,Z4869,Z556,Z556⟩,⟨(R u93 Z1499 93),Z5618,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3707,Z7734,Z3707,Z3707⟩⟩,⟨⟨Z906,Z5024,Z906,Z906⟩,⟨(R (R Z1788 u36 36) u39 39),Z5988,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2726 113),(R Z7180 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4058 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30069 ok30069)
