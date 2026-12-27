import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 118757322850326) (lf 57349)) (node (lf 22542605918217) (lf 900799095143464976) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 130852286480432) (lf 15906709733) (lf 15906709733))) (node (node (lf 7305658333200028598407) (lf 3441023) (lf 135253218738246) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 864777994169057310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 882790748243132424) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 1130537662861443182) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 109964249595948) (lf 891813885987192880) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1008901980485435432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 972862741193359374) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872483031964266987576) (lf 1044909887320358920) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 5972860937) (lf 1008911876090257472) (lf 5972860937) (lf 5972860937)) (node (lf 2056347) (lf 954875276826345516) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 15973179502) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 9529851918) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3375457) (lf 118758262374436) (lf 1335435)) (node (lf 57727649128457) (lf 6641611572038928285712) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736546106405347394) (lf 7822320312737077985344) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7986864231) (lf 1130537659237564472) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 1008885487810928656) (lf 17181868148) (lf 1138699)) (node (lf 11215908654132547092496) (lf 7527082316872943042590) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1062970472097415308) (lf 698136016963354636) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577896691) (lf 8559928836122088685576) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948680) (lf 819750793317302307) (lf 140751984590896) (lf 9731948680)) (node (lf 9076653869361651925142) (lf 105558351282216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 747682760227078164) (lf 14966907031) (lf 14966907031)) (node (lf 9445872513900345000124) (lf 8707754990291166740488) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288063580368977934) (lf 1135017068199903304) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 7379517380278345973806) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1130512369127571492) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 828740400520232974) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 17181229094) (lf 9463472261)) (node (lf 59926403964965) (lf 7379517363785671557136) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973286981) (lf 9298077857433082495048) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 140750642962500) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 86866653634590) (lf 7231952429390097743908) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 9298023791147809767454) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510157841) (lf 891797947766325260) (lf 6510157841) (lf 6510157841)) (node (lf 139104664576213) (lf 9127198728) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 696341) (lf 1135014320159031342) (lf 8560262128882793775160) (lf 696341)) (node (lf 466997) (lf 1135030259721961512) (lf 466997) (lf 466997)) (node (lf 794713) (lf 16845553686) (lf 794713) (lf 794713)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 954858784151945262) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 137999849750566) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 9932505108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3375481) (lf 134152767569976) (lf 1543626759)) (node (lf 61026049777679) (lf 9298077826646756917264) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 9298167936022699835476) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484331) (lf 1071975468972752984) (lf 16980484331) (lf 16980484331))) (node (node (lf 43432789794823) (lf 105564055535656) (lf 828753594659766310) (lf 43432789794823)) (node (lf 134702322458773) (lf 95660598984744) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 698139315632504846) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 8707601867903835865096) (lf 974903) (lf 974903))) (node (node (lf 3691175943) (lf 954863187500105782) (lf 1153056757691367492) (lf 3691175943)) (node (lf 417835) (lf 900819985864507436) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 16845668388) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 891789696731316236) (lf 3326217) (lf 3326217))) (node (node (lf 25841275035655) (lf 1135030264486920288) (lf 25841275035655) (lf 25841275035655)) (node (lf 565315) (lf 900818886755680308) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 9002839851673342902292) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 9076536757075279380502) (lf 548871)) (node (lf 57727649128487) (lf 1008885487810969616) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 17181138992) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899086345) (lf 711647910458277904) (lf 130856380121176) (lf 4899086345)) (node (lf 26941189365777) (lf 954849988058644510) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 972862740790706184) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936169) (lf 1130538762775740532) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175854089) (lf 10939383852) (lf 140749836845104) (lf 26939175854089)) (node (lf 101717107957927) (lf 918833285130780712) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 1130533258372415502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 7231952413996934955016) (lf 2056435) (lf 2056435))) (node (node (lf 1261056277933637652) (lf 918844280247222307) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362575917) (lf 123151745400876) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 16846340214) (lf 1024093) (lf 1024093)) (node (lf 3440927) (lf 118756785979406) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 135250937036836) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7822203192758487072784) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 7822338327135587500096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 1135014318145765392) (lf 7969741127546529169444) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 9297969747952281223198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556239) (lf 10403020812) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 6789068426640514777096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422740499) (lf 900815593925050414) (lf 140753461166128) (lf 3422740499)) (node (lf 1515577) (lf 918844280247222312) (lf 1515577) (lf 1515577)) (node (lf 1108007568621060246) (lf 828747553519894548) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 210014640652350) (lf 1153040260990173192) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10551960982613777367054) (lf 112161125417036) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 15101321375) (lf 1130531060825522212) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 7305739393590442262542) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 14496235568) (lf 10000375941)) (node (lf 59926672416781) (lf 7379562399781945344016) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 8265096218100487585864) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 1130531063107223622) (lf 15638241481) (lf 15638241481))) (node (node (lf 918813498284261508) (lf 954849988058832926) (lf 7305793448880598712356) (lf 918813498284261508)) (node (lf 101716973740197) (lf 8265042151815214858270) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256589701136) (lf 1044920335097200652) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 139104664461493) (lf 118756383326216) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 107214463942708) (lf 9003056044246666379320) (lf 117110136283269)) (node (lf 466985) (lf 95662746484780) (lf 466985) (lf 466985)) (node (lf 15101272265) (lf 85222217875478) (lf 15101272265) (lf 15101272265)) (node (lf 3326211) (lf 107761535320076) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 116561319460942) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9298113871936450363438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 118757188632596) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 118760409858116) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 8265096187314162008080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044953874296258756) (lf 1130481580922486792) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676941) (lf 140751985139800) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 13086867496) (lf 1107976775717486630) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 109955994976296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 738675560569667598) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 6789149491433807593480) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488007) (lf 1008906378532118582) (lf 1153049061244076102) (lf 100615985488007)) (node (lf 1548459) (lf 1135007169977434156) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 2056240) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 140746883989516) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 6641539514444890226704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 918833285265195060) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 140754334040102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 9002902902068126203924) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 8560117995003019984918) (lf 1204357)) (node (lf 31339370061861) (lf 819734300642869264) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 891813891691561016) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 864780748316999696) (lf 134155988795496) (lf 110510650499207)) (node (lf 35737416605737) (lf 6715398556030482104350) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629957) (lf 1130533257969762312) (lf 130306960629957) (lf 130306960629957)) (node (lf 17181819112) (lf 76974940848136) (lf 17181819112) (lf 17181819112))) (node (node (lf 1140957193) (lf 123151745122339) (lf 140750642249776) (lf 1140957193)) (node (lf 105015777091735) (lf 1135006070465789992) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 1130537656418992142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711436585662906428) (lf 7305793433487435923464) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269907) (lf 109962102161480) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 6715425586424339398702) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 1130494776941264932) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 135249460641806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 107763280150566) (lf 2483101701)) (node (lf 11745452171) (lf 7084360451406527102992) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1008911876090347584) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1062957274601717828) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 783715955963707422) (lf 1153012775078117412) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 7822239229252087496734) (lf 16308953267) (lf 16308953267)) (node (lf 6510207053) (lf 747682759690207244) (lf 6510207053) (lf 6510207053)) (node (lf 68727329415253) (lf 9002677715489687502856) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 107214061289518) (lf 7969876246530466807864) (lf 12013723795)) (node (lf 4362543159) (lf 1135017065582231592) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 972862741596012564) (lf 1777753) (lf 1777753)) (node (lf 17249050849) (lf 1153052355618258952) (lf 17249050849) (lf 17249050849))) (node (node (lf 999903581552459926) (lf 954875282128011340) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 9298023799943902789678) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 1130534359360454692) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178801) (lf 82473304375316) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 16375513136) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 8265006115321614434320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028745) (lf 1008918473160114252) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 1130534361642156102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112159850864772) (lf 1134996726899245086) (lf 8707755005684329529380) (lf 112159850864772)) (node (lf 103916265447589) (lf 8265060166213724373022) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470512450370236071954) (lf 1071941932861472780) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 1135041812513980596) (lf 135249057988616) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 9076689904751377694788) (lf 954862087049461892)) (node (lf 12416630964) (lf 864790088797028396) (lf 12416630964) (lf 12416630964)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 17181016076) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 138551552344142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744825) (lf 8264961099116549947444) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1130522264866586662) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 17181081620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 134153572876356) (lf 11208302727)) (node (lf 131403384971431) (lf 783713199668396062) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296242312) (lf 738675560167014408) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 1099005862830047336) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 123158389325864) (lf 7305793449980110340134) (lf 96217938911371)) (node (lf 31339772796967) (lf 123151745122344) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 85221681004558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986815033) (lf 8560036922513145774088) (lf 7986815033) (lf 7986815033))) (node (node (lf 819742003734659206) (lf 1135007169977540662) (lf 9076843038133824847960) (lf 819742003734659206)) (node (lf 1564843) (lf 1008911876090232876) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 16845930564) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 8707754992490189996044) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 7822131135164449013776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1135006070466002996) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 138001863180336) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 8707908119275567382548) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 91270471270436) (lf 1204359)) (node (lf 57728185999397) (lf 79170072051728) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 1135007169977630774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1130533261190987832) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 79170071978000) (lf 17181802604) (lf 900799099506311300)) (node (lf 11215908654132681343016) (lf 8264925058224903012382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 990904631520952460) (lf 1130537656016338952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 78074452492296) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 138549404860460) (lf 140750776483888) (lf 79724190736521)) (node (lf 135802102669463) (lf 100060793061416) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054487) (lf 698140415546802196) (lf 14967054487) (lf 14967054487)) (node (lf 141304224653533) (lf 8781532959386884407304) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 156136825651220) (lf 954873085252239432) (lf 156136825651220) (lf 156136825651220)) (node (lf 1024061) (lf 810743595673223214) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 1130504672546062372) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8781388847497343172622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 129753513033766) (lf 4630618117)) (node (lf 26941055131685) (lf 7822230214356251344912) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286983) (lf 9298167925027583557696) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 1098986071620747332) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957189) (lf 864777994370547742) (lf 1044925280483147812) (lf 1140957189)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510206993) (lf 828747552983023628) (lf 6510206993) (lf 6510206993)) (node (lf 8389566517) (lf 7969669054559328321544) (lf 8389566517) (lf 8389566517))) (node (node (lf 172051) (lf 1008901980485607470) (lf 7969885253729721565240) (lf 172051)) (node (lf 4362543157) (lf 1135019264605519912) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1071941933398343700) (lf 5973385289) (lf 5973385289)) (node (lf 141304157438144) (lf 1152999579327774732) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 1008918473160097859) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 918829986730311726) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 1130538757407031332) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326257) (lf 7969669061156398088212) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 108863999754296) (lf 1006706695)) (node (lf 61026184060967) (lf 9298059812248247402512) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 9298167931624653324364) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 140750777180230) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 43433863553039) (lf 13086588968) (lf 8707908128071660404772) (lf 43433863553039)) (node (lf 134702591025317) (lf 1134993975838097438) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 1107970729880502284) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 7231862342004387381256) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 864791194952532022) (lf 8781623064364780814404) (lf 2080563219)) (node (lf 499763) (lf 954862082686615596) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 8781388846397831544844) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 1135023662652096579) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151800) (lf 7822284277342989189172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 1062930883168043028) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 127556637229126) (lf 13355835527)) (node (lf 855780147877691534) (lf 1008893184392364062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 85221278351368) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 140754334580840) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 98966985670700) (lf 8707836071577133973542) (lf 783705509597364358)) (node (lf 65424767508503) (lf 900815587817930792) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 882790748645785614) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852466233) (lf 828737101985349640) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825393673) (lf 105558351282211) (lf 9076897090125446414440) (lf 3825393673)) (node (lf 1466523) (lf 954873077803057196) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 16846094424) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8781713105571002810380) (lf 3375389) (lf 3375389))) (node (node (lf 1035927981061849222) (lf 783705503087001616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943860034904130) (lf 7379562420672666271798) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 127553751547952) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 1153055654958497812) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 129752439291926) (lf 90117)) (node (lf 57727112241189) (lf 918813493921382416) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 9298023804341949300790) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 138004682096688) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3473791) (lf 17181491270) (lf 1122313)) (node (lf 8781505959233624260750) (lf 900806791724892190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315497029) (lf 1130511267736879112) (lf 7315497029) (lf 7315497029)) (node (lf 131407344877742) (lf 1108016360619688046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 112155286667299) (lf 972878680487821360) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 1135002771930857512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1044920335231418382) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693418338057388088) (lf 1071931485487235080) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5973155861) (lf 1008913531800387648) (lf 5973155861) (lf 5973155861)) (node (lf 9224227824150015983770) (lf 1008918473160097836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 16846274670) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 101164599672846) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3408225) (lf 127554355527716) (lf 1597579)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027628456416746422278) (lf 8265042170506912530496) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 1008885487811190800) (lf 17181884534) (lf 1006739467)) (node (lf 1466419) (lf 810734799580200990) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 698139315498287116) (lf 7449731143) (lf 7449731143)) (node (lf 16443662547) (lf 1152999579059339272) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731932296) (lf 819750800632234030) (lf 1062977062656868400) (lf 9731932296)) (node (lf 9076626847213796245654) (lf 954868679756480552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 1130494775867523092) (lf 16577519767) (lf 16577519767)) (node (lf 9445872513899808129212) (lf 1153030365385375752) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1288081172555022350) (lf 1135017065582231619) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592311) (lf 7527091332868290822190) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 972867689868099620) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 1044913185855242254) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 12348489776) (lf 10000343173)) (node (lf 59926403964941) (lf 7527091316375616405520) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028805) (lf 954873077803106376) (lf 7047028805) (lf 7047028805)) (node (lf 7047028777) (lf 140754334285892) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787531) (lf 107212987547678) (lf 8560118002699601379364) (lf 112709673787531)) (node (lf 93089501971846011145191444) (lf 7527172388865490616350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644405983100600336) (lf 1130512367516958732) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 139104664576181) (lf 101164197019656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704687637) (lf 819754099167117364) (lf 8707836081472738623544) (lf 5704687637)) (node (lf 4362543145) (lf 864786790262095916) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 738675561106538518) (lf 729161) (lf 729161)) (node (lf 3227907) (lf 91268860657676) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 116553870327843) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1008901980485697582) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 828753601303609382) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 101165002326036) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 135252279214136) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 954842291477528592) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 698134917183275016) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 1130534362850115672) (lf 15906726093) (lf 15906726093))) (node (node (lf 43433863667727) (lf 109964249595944) (lf 972868784883105830) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 98959536521256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 698140415144149006) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 9002749773083725561864) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985488019) (lf 954863182198366262) (lf 8560262136579375169606) (lf 100615985488019)) (node (lf 1414164371881738282) (lf 918834384642424876) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 11141341222) (lf 1827019) (lf 1827019)) (node (lf 3457291) (lf 1071933684510490636) (lf 3457291) (lf 3457291))) (node (node (lf 56628003282983) (lf 711647908646338576) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 7822320306140008218676) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1107976778201088038) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 8707745989688981749780) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 9076545764274534137878) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1134986279256391696) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 17181925424) (lf 15906676933) (lf 15906676933))) (node (node (lf 40134926016521) (lf 89619861667856) (lf 134154915053656) (lf 40134926016521)) (node (lf 35737416622121) (lf 1008893184392396830) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939107644646129676) (lf 1130522262853320712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919785) (lf 140753864188020) (lf 17248919785) (lf 17248919785))) (node (node (lf 1140973577) (lf 13086867500) (lf 891820483057057840) (lf 1140973577)) (node (lf 101717107957911) (lf 98961281417256) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 1071941932995690510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 7969822176946659196936) (lf 2056427) (lf 2056427))) (node (node (lf 1261056277933637640) (lf 918844286085726280) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 532541) (lf 138546787237932) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 2097307) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 127552879132686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3539297) (lf 17181212708) (lf 1089541)) (node (lf 3154485291) (lf 8264925050528321617936) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 8265060184905422045248) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 972885282054144068) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 89620801191966) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 12282405043) (lf 7379517371482252951582) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 16845471756) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 7305577260705321746440) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 140753863868464) (lf 10134659219)) (node (lf 35737953558581) (lf 109956397858856) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004269683425430) (lf 1130504671472320532) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 210014640521278) (lf 8707908112678497615880) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 105014031999119) (lf 112155421147203) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 7527136368864564609070) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1062939682415673380) (lf 1826975) (lf 1826975)) (node (lf 3359023) (lf 8781478919489890746382) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3342701) (lf 15570108464) (lf 11074117765)) (node (lf 59926403915789) (lf 7527136352371890192400) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 9298113886230101524552) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 1062958374113345606) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918813498284261508) (lf 1008895937332641822) (lf 8560172045895129923620) (lf 918813498284261508)) (node (lf 101716973740181) (lf 9298059819944828796958) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256455483408) (lf 1130531059214909452) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 139104664330421) (lf 127552476479496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 98966046916740) (lf 954862082686615587) (lf 9076843020541638803512) (lf 98966046916740)) (node (lf 106115288719541) (lf 954858784151683116) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 137998776008726) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 118756651761676) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 123151745400899) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702576) (lf 9298167915131978907694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 129752305074196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 127556503011396) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 9298113855443775946768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 972888033719779464) (lf 698139315229851656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484301) (lf 1130533264412213352) (lf 16980484301) (lf 16980484301))) (node (node (lf 87420906365063) (lf 116559171977256) (lf 140748628820006) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 112155286667304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130493675953225742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913369) (lf 7231871349203642138632) (lf 7986913369) (lf 7986913369))) (node (node (lf 10671546503) (lf 1008913531129298998) (lf 1153056757825585222) (lf 10671546503)) (node (lf 1548443) (lf 918839882200645676) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 12349300792) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 7231952416195958210572) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120682653817520134) (lf 7084261372214724771856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 8265060178308352278580) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 101165472088112) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8781623037976501747732) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 8707745990788493377558) (lf 1335429)) (node (lf 26940786647049) (lf 864770297587662864) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 9298077847537477845046) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1130522266074546232) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499205) (lf 878307490117713936) (lf 135255500439656) (lf 110510650499205)) (node (lf 26941055115281) (lf 7084333437505344225310) (lf 26941055115281) (lf 26941055115281)) (node (lf 121509793800333) (lf 1071941932593037320) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181802728) (lf 6789032397843495747592) (lf 17181802728) (lf 17181802728))) (node (node (lf 3288473613) (lf 123156241842220) (lf 972886377069330480) (lf 3288473613)) (node (lf 135802505339063) (lf 864791188308672552) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352199) (lf 1107970730014720014) (lf 14564352199) (lf 14564352199)) (node (lf 1711436585126035516) (lf 7969876220142187741192) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1269899) (lf 109964249645128) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 90170355744804) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 17181032462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 108862791794726) (lf 4630585349)) (node (lf 15772016811) (lf 7379508356586416799760) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 1135012667535769664) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 810737553727979550) (lf 828752495148138532) (lf 1155085)) (node (lf 8929043885775664726162) (lf 8264961087021922041886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5302231057) (lf 1130494775330652172) (lf 5302231057) (lf 5302231057)) (node (lf 64329148440629) (lf 1153002877594271752) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14161207443) (lf 954858789453594670) (lf 8560172056890246201400) (lf 14161207443)) (node (lf 4362543159) (lf 112155421147176) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1044920335634071572) (lf 6510288981) (lf 6510288981)) (node (lf 17249050817) (lf 1153055654153191432) (lf 17249050817) (lf 17249050817))) (node (node (lf 999903581552459918) (lf 954875276826345539) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516143) (lf 7527172397661583638574) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 1098968479434702884) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 16509747248) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 9298023783451228373008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 1135019264605536332) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1098987171132375110) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 8560262117887677497380) (lf 1171471)) (node (lf 103916265447573) (lf 9298077834343338311710) (lf 103916265447573) (lf 103916265447573)) (node (lf 1745107) (lf 1130534357749841932) (lf 1745107) (lf 1745107)) (node (lf 1135041812513849524) (lf 17180983304) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 1008905279020490804) (lf 1153030369411907652) (lf 954862087049461892)) (node (lf 12886417590) (lf 900818886352863276) (lf 12886417590) (lf 12886417590)) (node (lf 778323) (lf 1044920335768289302) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 738667307924226060) (lf 3514795) (lf 3514795))) (node (node (lf 98967120789636) (lf 1008922871206674499) (lf 98967120789636) (lf 98967120789636)) (node (lf 141300197728441) (lf 9297978767246163886132) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 738671705970737172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 135253084520516) (lf 13355786375)) (node (lf 131403384971407) (lf 864777994169024542) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 1130537662458789992) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911367) (lf 138549404860456) (lf 8560172046994641551398) (lf 96217938911367)) (node (lf 31339772796951) (lf 138546786959400) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400518164) (lf 137998239137806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986683961) (lf 8707610875103090622472) (lf 7986683961) (lf 7986683961))) (node (node (lf 1543675913) (lf 900825483422752832) (lf 1153049062452035672) (lf 1543675913)) (node (lf 1564827) (lf 1135012667535654956) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 13288824902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 9076689873965052117004) (lf 3375385) (lf 3375385))) (node (node (lf 819750800901554310) (lf 8264852992934283558928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 108862053597232) (lf 7047258149) (lf 7047258149)) (node (lf 3211591) (lf 9003056024455457079316) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 11006246948) (lf 1335431)) (node (lf 57727112224777) (lf 954842291477250064) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1071957876786708536) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 107212048023568) (lf 135255903092846) (lf 109960357789828)) (node (lf 11215841098488869093392) (lf 9297942726354516951070) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1062962225558880396) (lf 1107970729612066824) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896979) (lf 6051171642093026263048) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724123619464) (lf 138551552344108) (lf 1044953867785797680) (lf 79724123619464)) (node (lf 135801968320663) (lf 1008906378532012072) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577667271) (lf 10403086356) (lf 16577667271) (lf 16577667271)) (node (lf 141304224653501) (lf 1153029265873731592) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 156136825651212) (lf 1008916274136809507) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 882795697320525860) (lf 6510338127) (lf 6510338127)) (node (lf 3211559) (lf 747675606690611214) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 130853024677926) (lf 2483200005)) (node (lf 26941055131661) (lf 8264952072126085890064) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028807) (lf 918844280381472840) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020038157) (lf 900806791725080606) (lf 1098968476816900132) (lf 3020038157)) (node (lf 31339638464533) (lf 864777995108745246) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510190665) (lf 1130504670935449612) (lf 6510190665) (lf 6510190665)) (node (lf 7852433461) (lf 8707538817509052563464) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704425491) (lf 1008913530592428078) (lf 8560181064089500958776) (lf 5704425491)) (node (lf 4362543157) (lf 123151745400872) (lf 4362543157) (lf 4362543157)) (node (lf 729173) (lf 1130534358286712852) (lf 729173) (lf 729173)) (node (lf 3162371) (lf 81373255860236) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 7822338317239982850094) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 140748495478820) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277107) (lf 8559964871516177481748) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3506547) (lf 118759604551736) (lf 1543577607)) (node (lf 61026184060943) (lf 918813494055895056) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906183) (lf 1008922871206674510) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 1044953871208480856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 95668450738216) (lf 1153049058962374692) (lf 25840603750411)) (node (lf 134702591025301) (lf 8265096195010743402526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 1130538755796418572) (lf 1728659) (lf 1728659)) (node (lf 974963) (lf 7305649318299359805448) (lf 974963) (lf 974963))) (node (node (lf 3691175955) (lf 918834384642424867) (lf 9076770969544670511172) (lf 3691175955)) (node (lf 499755) (lf 1008905279020367916) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1098963531296833558) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 9002749775282748817420) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682161262724) (lf 1135023667417153620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140750441922748) (lf 8265006135112823734324) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 1098959680723877908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 129755660517446) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1134993975837786142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 137997836484616) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1130534364192292972) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206245908618) (lf 100066497314860) (lf 1153040263003439142) (lf 783713206245908618)) (node (lf 30239992635415) (lf 918829986595848232) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 1130511268139532302) (lf 134704738771141) (lf 134704738771141)) (node (lf 7047159865) (lf 882780298319101960) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972877321) (lf 107215269249088) (lf 1153056760107286632) (lf 5972877321)) (node (lf 2056371) (lf 1008916274136809516) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 15570526312) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 9003074034455920082956) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 810727101253877776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 7527136373262611120182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 138004279394352) (lf 7852564549) (lf 7852564549)) (node (lf 3244363) (lf 1153056754470141972) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 135249997512726) (lf 286725)) (node (lf 31339370061863) (lf 79170072018960) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 7527172402059630149686) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 138005084799024) (lf 15638241477) (lf 15638241477))) (node (node (lf 2751537157) (lf 3506559) (lf 127557845188696) (lf 2751537157)) (node (lf 26941189365801) (lf 918821190502809630) (lf 26941189365801) (lf 26941189365801)) (node (lf 5167947789) (lf 891797947497889800) (lf 5167947789) (lf 5167947789)) (node (lf 16040960233) (lf 1130538762373087342) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854093) (lf 112161125400620) (lf 1044936275599491120) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 864790088797028392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693417238545760312) (lf 1098953083654111240) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5973155849) (lf 1135012667535679552) (lf 5973155849) (lf 5973155849)) (node (lf 1548349) (lf 1135019264605519916) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 16846323828) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 107761669537806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3440993) (lf 129753378816036) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 7084333429808762830864) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217785703672605851654) (lf 9298059838636526469184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 140749837656120) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 1008913528579162128) (lf 747687701318516772) (lf 5033271307)) (node (lf 3691421747) (lf 7822230222052832739358) (lf 3691421747) (lf 3691421747)) (node (lf 5302181903) (lf 1130484879725854732) (lf 5302181903) (lf 5302181903)) (node (lf 16577880275) (lf 5534689829625983565832) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 819750794189783086) (lf 140753058463792) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1008911876090232872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060294) (lf 85222083657748) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 9335178535360133824700) (lf 8560262102494514708488) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288081174635470870) (lf 1135017070347386952) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592303) (lf 819750794927980590) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 1130522264732368932) (lf 778271) (lf 778271)) (node (lf 3375405) (lf 1098956382188994574) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 13153894448) (lf 11074084997)) (node (lf 26941055082509) (lf 7822239221555506102288) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 1008916274136858696) (lf 4899512329) (lf 4899512329)) (node (lf 13282128667113555558440) (lf 972886381565771846) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787525) (lf 954849988058570782) (lf 8707691955289546227748) (lf 112709673787525)) (node (lf 93091568025198314593337364) (lf 900806792127774750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513252360850833424) (lf 972862741059141644) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 134706483601589) (lf 107761266884616) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704687637) (lf 900818892459933748) (lf 9002983986652628320312) (lf 5704687637)) (node (lf 4362543145) (lf 900815587817930796) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 1130493676490096662) (lf 15101272277) (lf 15101272277)) (node (lf 3260675) (lf 9395634188) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 116559171977294) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 1135002771931119662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 1130504672680280102) (lf 827427) (lf 827427)) (node (lf 3506485) (lf 107762072190996) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 17181376568) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 1008885487811280912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 1130537661385048152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723237347941498886) (lf 112163272884264) (lf 1044926379994775590) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 100059182366760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 10403037198) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1153011673687425032) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 1008906378532012067) (lf 8707836089169320017990) (lf 10671546515)) (node (lf 1564861) (lf 100060793061420) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 16845684774) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1098955282677366796) (lf 3195149) (lf 3195149))) (node (node (lf 56628540203047) (lf 711647908914774032) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130538757541249062) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1153029266679037972) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1107967979624464406) (lf 1106053)) (node (lf 57728185999399) (lf 783705503087034384) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 9298059833138968330294) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 882806692436803640) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899282953) (lf 89619861700624) (lf 135254426697816) (lf 4899282953)) (node (lf 26941189333009) (lf 1134993975837818910) (lf 26941189333009) (lf 26941189333009)) (node (lf 130305886871749) (lf 1044920334828765192) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973843176) (lf 140754334679156) (lf 15973843176) (lf 15973843176))) (node (node (lf 3288473615) (lf 116559171977260) (lf 972885277557686320) (lf 3288473615)) (node (lf 135802102669491) (lf 954862082686615592) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 1130534357884059662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 8560117987306438590472) (lf 2072701) (lf 2072701))) (node (node (lf 1261056277933621256) (lf 918844280247222339) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389140541) (lf 1008922871206674476) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 2097403) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 129751902421006) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3162467) (lf 11140464678) (lf 872488965)) (node (lf 3020251147) (lf 9297942718657935556624) (lf 3020251147) (lf 3020251147)) (node (lf 15503777927) (lf 9298077853035035983936) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1044942876092203076) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 89620801224734) (lf 8707610890496253411364) (lf 11476787339)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644899552838074382) (lf 738675560435449868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566579) (lf 7969660047360073564168) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 140753998102576) (lf 12013707411)) (node (lf 3825655861) (lf 954873077803057192) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568620961942) (lf 882790749048438804) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 210014103650366) (lf 1153049057083326472) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 855771350710796430) (lf 112163272900684) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 7822284274044454305838) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 1153029266276384782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 15838576688) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 864770298527350800) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047159881) (lf 9298167929425630068808) (lf 7047159881) (lf 7047159881)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 112159850864778) (lf 1008893184392585246) (lf 7969885242734605287460) (lf 112159850864778)) (node (lf 134702591025331) (lf 918821190637289502) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 129751499767816) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 116558232961156) (lf 954862087988478004) (lf 1153049060304551992) (lf 116558232961156)) (node (lf 105565532897460) (lf 1008901980485435436) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866671304) (lf 882790749182656534) (lf 123159866671304) (lf 123159866671304)) (node (lf 3416479) (lf 129751768203276) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 138549404860494) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 7379517383576880857140) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 134150351650836) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 129755526299716) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 9298167898639304491024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1044945627757707400) (lf 1130484879457419272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590605) (lf 1071984265065775208) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 116561319460904) (lf 8560118003799113007142) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 5234851880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 747682759824424974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913337) (lf 7305658325498614562824) (lf 7986913337) (lf 7986913337))) (node (node (lf 12282224791) (lf 1135007169977434147) (lf 8707908156658962727000) (lf 12282224791)) (node (lf 2056381) (lf 105558351282220) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 16845832248) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 7969822179145682452492) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120685952352403462) (lf 7379409277394614468624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 954862082686828596) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 138001057775664) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 9002983966861419020308) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 8707908120375079010326) (lf 1597573)) (node (lf 57727649128485) (lf 900799095143497744) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 954863182198456374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 1044936279022436408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79174032212100) (lf 900827137522073616) (lf 17181769832) (lf 79174032212100)) (node (lf 35737416605713) (lf 7527055295275178770462) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 1130534357481406472) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 8707493781512778776584) (lf 1990771) (lf 1990771))) (node (node (lf 3288473609) (lf 123151745310764) (lf 1044943972181000240) (lf 3288473609)) (node (lf 101717107859607) (lf 900819985864507432) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564352151) (lf 1130538755930636302) (lf 14564352151) (lf 14564352151)) (node (lf 14020088509751603462204) (lf 8560172030501967134728) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 156134677839884) (lf 954873077803057187) (lf 156134677839884) (lf 156134677839884)) (node (lf 499757) (lf 7379508373079091216430) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 137999715532836) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 6125057700878335901710) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 118758396592166) (lf 1409392645)) (node (lf 15771984011) (lf 7527082309176361648144) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 8265096213702441074752) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957195) (lf 819744752982736926) (lf 891802890870849572) (lf 1140957195)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 6510207049) (lf 85221546786828) (lf 6510207049) (lf 6510207049)) (node (lf 8389566565) (lf 82472499068936) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 954858784151855150) (lf 8707746009480191049784) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 954875276826345512) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 1130531059751780372) (lf 6510288981) (lf 6510288981)) (node (lf 141304224555201) (lf 1153056753664835592) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140077751713934) (lf 954875284275494988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516127) (lf 900815588220796974) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 1130537657895387172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244337) (lf 675621311187435540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 2097200) (lf 7231862348606289805445)) (node (lf 1433647) (lf 900799095546380304) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 8265096220299510841420) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478797) (lf 1107994370387132486) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603766799) (lf 1135014319085289502) (lf 8707836070477622345764) (lf 25840603766799)) (node (lf 134702859493557) (lf 954849988058923038) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 1098963530625744908) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 738665108900970504) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 116560313360516) (lf 1008913530995081268) (lf 8560262135479863541828) (lf 116560313360516)) (node (lf 12886417588) (lf 918833285130780716) (lf 12886417588) (lf 12886417588)) (node (lf 1558297154291384394) (lf 1130533258909286422) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3547567) (lf 6789140486433576091660) (lf 3547567) (lf 3547567))) (node (node (lf 125356406513826) (lf 1008922877850550356) (lf 125356406513826) (lf 125356406513826)) (node (lf 106115624304824) (lf 7379562419573154644020) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 6789149498030877360148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3441021) (lf 17181474884) (lf 10134610055)) (node (lf 131404458746023) (lf 900806791724859422) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302231115) (lf 747682759421771784) (lf 5302231115) (lf 5302231115)) (node (lf 7449960495) (lf 1130538761970434152) (lf 7449960495) (lf 7449960495))) (node (node (lf 6420178585566483398790) (lf 138551552344104) (lf 8560181054193896308774) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 819750793317302312) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 828747553117241358) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852597337) (lf 9002758780282980319240) (lf 7852597337) (lf 7852597337))) (node (node (lf 3825393685) (lf 900827140743299136) (lf 8781713147352444665944) (lf 3825393685)) (node (lf 2056383) (lf 918844280247222316) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 16845946950) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 8707908114877520871436) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981531652258) (lf 9297870661063897497616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042086981) (lf 9298113875234985246772) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 138001997414448) (lf 7852630117) (lf 7852630117)) (node (lf 3227975) (lf 1153049057888632852) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 101166076067876) (lf 1597575)) (node (lf 31339370061833) (lf 1008885487811002384) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 9298167919530025418806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1130534360702631992) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960827576454) (lf 954842291477438480) (lf 17181818990) (lf 109960827576454)) (node (lf 11215908654132681342992) (lf 7084360459103108497438) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472097464460) (lf 1130538755527983112) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986896947) (lf 6124958618387998687240) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724123619464) (lf 810743593928343587) (lf 1062968266563715120) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 900825483422728232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564253847) (lf 738675560972320788) (lf 14564253847) (lf 14564253847)) (node (lf 9445872513900345131228) (lf 7969885227341442498568) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279072875734794252) (lf 1008916274136809539) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980123837) (lf 9297969756748374245422) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1130511269615927332) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 8560036925811680657422) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 134151559610406) (lf 4630683653)) (node (lf 59926672416811) (lf 9297969740255699828752) (lf 59926672416811) (lf 59926672416811)) (node (lf 4899528713) (lf 7822338331533634011208) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 1107993270875504708) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167521805) (lf 900827138461597726) (lf 1107975676205858852) (lf 5167521805)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 5167980561) (lf 882790748511567884) (lf 5167980561) (lf 5167980561)) (node (lf 68727329169461) (lf 90169080578056) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 172037) (lf 1135002774548742190) (lf 8781541992974418231352) (lf 172037)) (node (lf 3825639465) (lf 1008922871206674472) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1130537656821645332) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 666609713886167052) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1135019267223158860) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 8265060175009817395246) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668568) (lf 140754334023716) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309875) (lf 90169885884436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 127555697705016) (lf 2617319431)) (node (lf 61026049810471) (lf 7822338300747308433424) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125705) (lf 1135023662652096590) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788191944845590604) (lf 1130531064315183192) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 43432789794827) (lf 98966985670696) (lf 8781713118765142343716) (lf 43432789794827)) (node (lf 103915996881045) (lf 9298113863140357341214) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 140747891376140) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 7969732104954111623176) (lf 7986896951) (lf 7986896951))) (node (node (lf 2080563207) (lf 100060793061411) (lf 8707908145663846449220) (lf 2080563207)) (node (lf 516147) (lf 1135006070465789996) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 140747891458070) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 747674507178983436) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 9298023803242437673012) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 140747420860436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 130855172161606) (lf 13355901063)) (node (lf 1071952929991475342) (lf 810734797835304990) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772246155) (lf 828747552714588168) (lf 15772246155) (lf 15772246155)) (node (lf 13503516619794991923246) (lf 1130537662727225452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 783713206245908614) (lf 105564055535660) (lf 8707908129171172032550) (lf 783713206245908614)) (node (lf 65424633258007) (lf 95662746484776) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 891797947900542990) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338862825528) (lf 891787497708060680) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5973155863) (lf 954868679756505152) (lf 5973155863) (lf 5973155863)) (node (lf 1400987) (lf 1135017065582231596) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 16846225512) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 9002677718788222386190) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663461) (lf 819734300642836496) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 864791189248278582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 129752774836272) (lf 7852564517) (lf 7852564517)) (node (lf 3457357) (lf 10066722838) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 17181098006) (lf 90119)) (node (lf 26940786663433) (lf 954842291477217296) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 900819986267308086) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 138005219033136) (lf 15638241445) (lf 15638241445))) (node (node (lf 2751602697) (lf 3539327) (lf 129756868477016) (lf 2751602697)) (node (lf 35737416622125) (lf 86866653446174) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315496973) (lf 1130512367248523272) (lf 7315496973) (lf 7315496973)) (node (lf 17248936173) (lf 140753461534830) (lf 17248936173) (lf 17248936173))) (node (node (lf 1140973581) (lf 112163272884268) (lf 1062950674377408560) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 900818886352863272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1062934733740933134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 140746615554056) (lf 2072827) (lf 2072827))) (node (node (lf 1261038683465875464) (lf 1135014321366990912) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575925) (lf 116553870327852) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 16510050422) (lf 761933) (lf 761933)) (node (lf 3408159) (lf 108861181181966) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3490145) (lf 134151425392676) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 7379481334988652527632) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736542807803314182) (lf 918839882334961728) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 891820488761327684) (lf 7986798663) (lf 7986798663))) (node (node (lf 9814001136676590682123) (lf 1134986279256612880) (lf 6789149506826970382372) (lf 9814001136676590682123)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 7449731087) (lf 698140415009931276) (lf 7449731087) (lf 7449731087)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 864786796906020910) (lf 1071986461069115440) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1135012667535654952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917878626533526) (lf 137998641790996) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 210014640652382) (lf 8707836055084459556872) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1288081174635470862) (lf 112155421147171) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1044925283906158628) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 140747018207246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13288128560) (lf 13221568645)) (node (lf 59926672416805) (lf 8264961079325340647440) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 1135017065582280776) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 1044943975603830854) (lf 15638257865) (lf 15638257865))) (node (node (lf 79174300680324) (lf 954852741804097566) (lf 1153022670682914852) (lf 79174300680324)) (node (lf 93091568025198314593222676) (lf 7822320294045380313118) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256589733904) (lf 1130522263121756172) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 139104664461525) (lf 108860778528776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 918833290969448500) (lf 9076770962947600744504) (lf 117110136283283)) (node (lf 532537) (lf 918829986595848236) (lf 532537) (lf 532537)) (node (lf 14564368585) (lf 747682760361295894) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 101164465455116) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 116553870327875) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 8265096203806836424750) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 882796796832153638) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 108861583835156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 108864805060676) (lf 2617434119)) (node (lf 91277957880799342247591950) (lf 1134986279256702992) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668906121) (lf 698136016694919176) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484325) (lf 1130538760896692312) (lf 16980484325) (lf 16980484325))) (node (node (lf 87420906365067) (lf 10939383848) (lf 1098969576328527910) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 105557411594280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 16845488142) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259766) (lf 747672308155727880) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 8707908146763358076998) (lf 12282159251)) (node (lf 1548467) (lf 1008906378532012076) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1269808) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1107962482066325516) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952419553314) (lf 6420178585559972954128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 9298059832039456702516) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 140748629696550) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 8560181044298291658772) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 7969822184643240591382) (lf 1138821)) (node (lf 57727112241161) (lf 810727101253910544) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 918834384776822838) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1130511270958104632) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605864921497911300) (lf 107212047745040) (lf 17181638744) (lf 79791760605864921497911300)) (node (lf 35737416622097) (lf 6641611579735509680158) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 1130531058946473992) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819116) (lf 140753998405750) (lf 17181819116) (lf 17181819116))) (node (node (lf 26939175837705) (lf 116553870237740) (lf 1044942872669356080) (lf 26939175837705)) (node (lf 105015777091751) (lf 1008905279020367912) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1098963530759962638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037532) (lf 1153022668803866632) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1135030259721961516) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 747687708499165220) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 130851414065166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 101166210285606) (lf 1409359877)) (node (lf 7181033515) (lf 6715425569931664982032) (lf 7181033515) (lf 7181033515)) (node (lf 1035937878814244998) (lf 954868679756595264) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1130531062973005892) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 107212987269150) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 12282388627) (lf 819741998834958366) (lf 12282388627) (lf 12282388627)) (node (lf 5302231113) (lf 1130493675819008012) (lf 5302231113) (lf 5302231113)) (node (lf 7852679253) (lf 8559955857719852957704) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161191059) (lf 95668451000366) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 3825655861) (lf 1008916274136809512) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568218308758) (lf 891797948303196180) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720439936224313406) (lf 9003074032256896827400) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 999886538786652302) (lf 954875276826345507) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 1585320401457348696) (lf 1071946881670430756) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506479) (lf 1153040261392826382) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 15972810800) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 7822284257551779889168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286921) (lf 954875276826361932) (lf 5973286921) (lf 5973286921)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235))) (node (node (lf 112159649513604) (lf 1008913529518686238) (lf 8560181053094384680996) (lf 112159649513604)) (node (lf 99517816152213) (lf 7822338308443889827870) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718215763) (lf 1130533258238197772) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980628) (lf 130851011411976) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116560313360530) (lf 954862082686738484) (lf 9076897063737167347768) (lf 116560313360530)) (node (lf 105565532897460) (lf 1135002771930857516) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 891797948437413910) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 135249326424076) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 138546787237955) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187618913452080) (lf 819754093462863924) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 135249863294996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 130855037943876) (lf 10134560903)) (node (lf 96218744414351) (lf 86864371712030) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258696) (lf 10402988040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135037413930598604) (lf 1130534363923857512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938927759) (lf 123156241842216) (lf 1153022670817132582) (lf 96217938927759)) (node (lf 1499191) (lf 116553870049320) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986815065) (lf 7969741112153366380552) (lf 7986815065) (lf 7986815065))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 9003056061838852423768) (lf 12282159239)) (node (lf 1564851) (lf 954868679756480556) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 13154607172) (lf 2056395) (lf 2056395)) (node (lf 3375377) (lf 8707691942095406694412) (lf 3375377) (lf 3375377))) (node (node (lf 100617059360903) (lf 7526983229984559317008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1008905279020580916) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 107762541953072) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 9076770943156391444500) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1153049058022850582) (lf 1138823)) (node (lf 31338833158153) (lf 918813493921415184) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 1008906378532208694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130531062167699512) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 918841536031588368) (lf 135255768875116) (lf 900799099506311300)) (node (lf 35737416572945) (lf 7822203200455068467230) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970472097464516) (lf 1098963530357309448) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 1152998479547695112) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035244958226898321416) (lf 123158389325868) (lf 1062958370958917680) (lf 10035244958226898321416)) (node (lf 135802102669479) (lf 918834384642424872) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967054535) (lf 140754333843470) (lf 14967054535) (lf 14967054535)) (node (lf 141304224719085) (lf 8707745983091911983112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156136825323532) (lf 954873077803057219) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 828752501791981604) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326245) (lf 738668407435853838) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 127554489745446) (lf 2483134469)) (node (lf 1053937981793255562) (lf 810727102998806544) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 40136939708425) (lf 9298113881832055013440) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020005387) (lf 864780749256523806) (lf 972867685371478052) (lf 3020005387)) (node (lf 29140480991253) (lf 7379562407478526738462) (lf 29140480991253) (lf 29140480991253)) (node (lf 5302198289) (lf 137998104920076) (lf 5302198289) (lf 5302198289)) (node (lf 8389566549) (lf 6789077433839769534472) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 1008901984982138926) (lf 1153029269094957112) (lf 1220629)) (node (lf 466999) (lf 1008918473160097832) (lf 466999) (lf 466999)) (node (lf 5973385289) (lf 1130533258775068692) (lf 5973385289) (lf 5973385289)) (node (lf 17248821441) (lf 78074720927756) (lf 17248821441) (lf 17248821441))) (node (node (lf 303139) (lf 1008918477656555596) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 7822320302841473335342) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 1107975678689460260) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309873) (lf 6789077440436839301140) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3342703) (lf 107764488110136) (lf 1105927)) (node (lf 26941189316623) (lf 8265042144118633463824) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 9298113888429124780108) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 1130538759688732742) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 43432789811215) (lf 10939105320) (lf 8781623046772594769956) (lf 43432789811215)) (node (lf 101716973625493) (lf 1008893184392675358) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 6789140484234552836104) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 8707836088069808390212) (lf 1237015)) (node (lf 516157) (lf 98961281417260) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1071941933532561430) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 7305649320498383061004) (lf 3383707) (lf 3383707))) (node (node (lf 125355399856260) (lf 1135023665269669972) (lf 125355399856260) (lf 125355399856260)) (node (lf 1153027620231151800) (lf 864790089736650804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 828743699055116308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 118760544075846) (lf 11208351879)) (node (lf 131403384938639) (lf 954849988058611742) (lf 131403384938639) (lf 131403384938639)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 140753058881640) (lf 7449927759) (lf 7449927759))) (node (node (lf 711647915559436422) (lf 95668450738220) (lf 8560262118987189125158) (lf 711647915559436422)) (node (lf 65424767508519) (lf 864786790262095912) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130504671069667342) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852597305) (lf 1153012773199069192) (lf 7852597305) (lf 7852597305))) (node (node (lf 5972877333) (lf 918841539252813888) (lf 9076897081329353392216) (lf 5972877333)) (node (lf 1466539) (lf 109956397858860) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 14496784472) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 1153049057351761932) (lf 3424537) (lf 3424537))) (node (node (lf 1035923583015338118) (lf 79167790317584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412128261) (lf 9298167918430513791028) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 138003205521456) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 1153051256911921172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 108862657576996) (lf 1204363)) (node (lf 57728186064937) (lf 1134986279256424464) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 900825483825446976) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1098979474550980664) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960827576452) (lf 954870333050617872) (lf 135256305746036) (lf 109960827576452)) (node (lf 11215908654132681310224) (lf 7379508364282998194206) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8707854107422429315212) (lf 140747891343368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13651122103080490516530) (lf 639585917098639368) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 9731948684) (lf 810743601377476654) (lf 1071975465952673840) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 918839882200645672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577667223) (lf 1130493676355878932) (lf 16577667223) (lf 16577667223)) (node (lf 9445872513900345131196) (lf 8560181037701221892104) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 891802896575283236) (lf 6510338079) (lf 6510338079)) (node (lf 3309863) (lf 1153012773601722382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 135251071254566) (lf 4630814725)) (node (lf 24741897609229) (lf 7084369458605781860368) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 8265060189303468556360) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167751181) (lf 918841536971112478) (lf 140748494602276) (lf 5167751181)) (node (lf 64325255864341) (lf 8265006123018195828766) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510190609) (lf 1130511268005314572) (lf 6510190609) (lf 6510190609)) (node (lf 112434676543674628493180980) (lf 91268592222216) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 434197) (lf 1135002771931029550) (lf 1153030368606601272) (lf 434197)) (node (lf 3825639465) (lf 1135023662652096552) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 10403102742) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 675616913140924428) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1135019264605519939) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 9298077843139431333934) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652184) (lf 91269867372582) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375413) (lf 91269397528596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 129754720993336) (lf 4764803079)) (node (lf 61026049810447) (lf 8265060158517142978576) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147913) (lf 1135030259721961550) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 1130533263338471512) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603750407) (lf 100066497314856) (lf 1153055656032239652) (lf 25840603750407)) (node (lf 134702859460757) (lf 9298167906335885885470) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158341) (lf 140754333827084) (lf 64327135158341) (lf 64327135158341)) (node (lf 974951) (lf 8560027915313891016712) (lf 974951) (lf 974951))) (node (node (lf 3691241495) (lf 100066497511478) (lf 1153049061109858372) (lf 3691241495)) (node (lf 516139) (lf 864791188308672556) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 11007123492) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 828739301008605196) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 1135030259721961539) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441906360) (lf 7527172400960118521908) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1098969578946330662) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 7969822183543728963604) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 134153707094086) (lf 13356032135)) (node (lf 1071961176664260750) (lf 819741997224263710) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1053954476615417994) (lf 1130504670667014152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943791) (lf 1099009161364930670) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 107215269134380) (lf 1153049059096592422) (lf 783713206178758790)) (node (lf 65424633159703) (lf 954858784151683112) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 1130512367651176462) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862694456) (lf 972852292208689160) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825377289) (lf 954870336271843392) (lf 3825377289) (lf 3825377289)) (node (lf 2056363) (lf 112155421147180) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 15838961772) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 91268994875406) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 864770297587630096) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 138004547862576) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 101165136543766) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p32592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac43fb52e1892a106296fc493091e15ca96ec86d105e172296dc1c103f14b66318845725af181432552d584b219f2969c31703f14b461f0803307fd4b061f492c0a59f1a8438b86cea59b1dec3c3525784660e0a3f4d2570fd14b2e019852ca59306e431482ff03d54b1e31883eb08b610ba960c05125814b160dc862b03d54b0e3199210a583118420d52bf89fa034295ec25703d14aee12a80fea5731fdc95881e8a56f012406852b5801a007430784fb08354ace8ed87f2a563207c3cf52af8ac6125a2eec5dd0d05146628c85150ae54ab691c8838a55709640f452a98bba1b3a296c3e10bf6138c1ff452b8a56158429651f580fe47d2953c4d30a514a9627283fea547183c27d923ea3470fa48d152a18c4e109a94fc81f0ebd0c96037809a86470c8c1b783248197010408c80caa53b180c3255227836e489a3b6c85f0ed94a6e008800d02e14a66233809c85db01e421742e985da0d9c17452978e564a568c581a4a527162c948c5a70b6d476603f91d8a51f4a3c5ee839716a14a3e1c6838707122d72946d28d1f86060482d528d82fe06147e4528b837e012c0e95289a5123f2482d817520014a269448fc302fa3ec2944c18302ee3ffa943c12b02951b5e2c5854b0b6d1b4e36b85cf0da54a162c787310b751ea642c87a883b7184c0ed44f989f215ca941c0a9018d4a06350860f0da10c4e341868c83670dac1b285a903650c36189830d070507ee1df83c103f549fe1de831c90831f5c42041cd836e00dc12581cca4fb02a407a40cb8152032a93dc7070e7149e60e092778c7a07ea2dfc3e90b16163420e45bd8b7e155c2de5275910e1f561b187e50fa91f2e43387caa4e71b9c18d8526a4e316a42db44d589aa1aa2937c0a901ed493e02f924ea4db0ee41ea5177803617a28a7c62b084b0f8c2125147a29e1bdc37a9146a29f453c37d9176a4d70f8c0358426a4d30aac1c152678dda1bac8a0526580a20532931c1c10c7217a2930c7e30eb1497e31c807103ed497692e8a3d0d6e28e292ec6b90d7629aa92dc4f5247d496604787918f22495e436875a8f6b217c3da52558c8a07a4929c7e31071202640f88088f6321ac3d85251a472200a927c3e3084a493604787f18fe221ac3ac524b8dd2381a924c4510876321a923ce21057634f2922c6b71a79490e35c86b7161913ae275924190ea20564338814a47f0fa42318047083548f62f487090d4a15ca91dc337068e2fe2438c3a5078d1d36438874d104616ba432c8750dfe1d3e3a7886487fb0f841fe442187c6108291cc86b0fe148de91b9239206e07f48115239842a082480c5237a036412c101902ca46b157c2b88498a4670bdc58a5231836e0732917c06f012d48b61a389fe8d471c24351522b87c217c422183fca4531d9c3c946a38d4615ca913c2bb0be600ec0e752258226043479b52238d961c82068c12b02990336066800f01a11f863f085aea44316442018498a43f0eb40af81a4a43b0ec407181a6a4170e94905521b8d8e1b042f45219872e196c38947e187961c8e41388290fc106c60c781b087bf165439141558e0e1c8439186a10c1217a20a7c14f002205521eec1bf008a184416c81d8813f0f7c1b283dc813b027c006809c8e83014420b473f80161d0439f52178e5a485643d88208eef219c3bb52138c0a1052908c1c1062a07e2280c5f3039913de27b85010ae5483e1588382a41b164424e520b871a0f2a904c3e9037e014c014520789a615ca902c45723f93436305849108392136435884c9a1734346858572a407184c02984188fdb207c3f6520190da1e428ffc2b5069d47f631891fa8f2f013c17081508e971d2c3cb40b1832602c28fdc3eb085d47d61f591f4a3f3473c67851ed8b462e223c2d1ed0f0947de338827ea3eb18fc21751f38c7a07e28f8c1c103f504c60988170a3df04ac0b851ed90fa20828f5c5910a1147a60e0863f03f5479e269850ea3cb1fac3b3c85f0ecd478e1ce83da908f217c42351e18b1a12628efc58f073e47763838722a3b721b43f451d98c7e07e2004c009000217dc32f83fd108e217c3f548018ef6208a3a8c75110011e9e43987a6a3af465441151d58fda207c3ca51d38f86219c3be51d18fd221b441d51cf831e064c07b51878b92461c42151cd8d720e4c38851cb8b961b9a848d0910dea1bdc82d5091a0ba1be48425061a0c2422c37d9090a3930f3443b51c78c6a1b9a8e2c3b51555470e43d886ea38346548dcc39123710a0e1938377050546fe0e181c5070546f61e491830e5946ee23d85728eaf1d5c3e38302a373162435c8710a36f469c1e451b58fb61dee439877aa3670e341c48b7ca36303cc0d951af8fb61f0643987c0a35b0fb41f78572a3570a9416251a98b1206628d3d1950fb546962c48710a347183c20d482d8f1e1f8e435879881fb1cac8c1835681f703ec00b80fc8eab1d543f1473d8e7a20b42e451a18e5a09a48cfc8830f5b21643d6519d8b4a1cb23d5c87d0f55466e0958028a333063c0d9519789a6142a8cac87310e1464e0d391918fb2463e43e8784a31b069c8c5c8850f1720a43c5487b90fa21ea8c4c39b07a9461e435882ca30b0f2c8c1c87b10fa1f623a9c3a507160a1c1e580bb0fc20f3e0cd83cd8ea61e021abc3cf06ae0f328c0c57d071606628bfc479092d45f6328837d0ae5) (ReplayFast.packedGroup 6 0x48c48ea83fea723181c0eb538f80de02529c6c04503a54e2e03992faa71300fc2f986451076476c1fe848101954cbe01f83ff039e137499752538c3e494a9c3c61f041e07a2250c7c90605126e24d855b09414e16315806b04b2128c4365365807a4d92971c62b00d61f8c97181e8a70709dc31c91f090cf09dc43352a5a54a45f29c0c61d107620e48ed9239245612cc212537f80d2109a9bec3b707ad4dee01c848525714de62d787d110454ae626288051006476c91c92b8a5ff019497f825b25ed4dde31e81f6a6eb0ac426a5373846617a29b8c505083902ae0558236a6df0eec1ed536da67a45f28f2c5f7014600e412480c123ca0ff29b5c4dd007a0ffa9b4c48324554d9e99e84c4a6cb13941fd53638ff61de29b0c3b907b14d7e2c58508a0c3018c8305253a4a6499a9aec58d092d4d6e04d8041023d45f601c917ca6b317ec1ff535789fa106a9aac25703d14d4e023809aa6a30d9419347438e8603929a7c60508314d362b185baa69718bc3255349877606b2861c21f203521ae43590c3214e0824859534789d230f29a2c5c107f91d0e3b68742a68714249a0c56909314cfe2b185b6a67b201c3f5532b8f1a155298ac5a9035d468e28291a2a5fb11ec05852ed9b3e36842b94283877a0a0a95ec48507f94ae61fe85c108494a968e89254a4a7494c92a52a1a4aa17c401e883b23b60ffa939c61d0849499e03182570c3e07a292ac5f10c89488e30e84250993494426451b1a5624b128bec485245521b6436914ea157182c20c5091877a0c7a830d33b0c56095c4364f998e6e027a43ec5a9233121ce25284a31f3121b63fc87a103d121ae43590b9040a42aa435c20d043e4292433c63903ed217e31e927290b701b48fd48598c3e4952429c5ed265520de31192b8906b1c2c8be4833a1224182418c059262920a602e92bc904f019c976481f87c64a8240ec06b25f9206e37492668a0306dc28048198e0e488a0e8c1b703a1072e0db81ca839f06dc0e743f987c20fe21fdc3e107f510061f0840083db06e40f641e9837207a20f3c1b903cd205e1e091b088470f8c211442987c610a23f2c44725491e363f2878c8f071f943c147d390521f4a3ebc829104d1d263eb87488f731f5c3dc47618fae1d823dec81f0f791d1e40f87468fef207c3fb4769903e1da2053c859014d1ff642c87fc8f4721643d1477190b21dc23e1c8670f851f4643987d08ec721cc3b147fb90fa1fea3e3c87d0f8d1eee42987ba8e8b214c3a2447790be11da403c85f100d1d9643687648e7721ac39d469f90b61a7a2e4c8370b91203e41a85c8901b20cc2e4480b906217222aac81d0aa91fee40b85548fa7206c2aa47d190321552268c80f09a11ef640684d08f77202c26844778ff611da1b1c7d306c51d8e3e8836285531ef415447458f760aa2053c763014d002e3a2800a8e871d0c005473b8e76002a3a3c74700151d263a4800aa67718ac03584a508494bfe03292fea527151494952c580d64b12176c3eb05d907ee0e081fa83b706fc0ed525f8382497a26ac70909a907362fc81cca29f01ac8a743df8e0e0f7a90ec5a32439489e10c92268e830fa43a04d0d87d23432909c3e9242504d60c881348d531c243544237838608da0fbc1c103ed07d60e081f488ff0fb423f41d9837e07620eac1bf03a9075e0df81d683e707040f9441787d2105a20ec3e90839194638586508e431c1c390471f8e0e1c7a38ec7070e390ace0e282b283a706fc0e941af831e06ba0dac18f036906b60c781ac8e4b1c1c39251a58732469220cc3e9083110561f48414a3e701ec8f952c380f64b0a8f4c07f23d1480e1f49202a67301940358f94a66f11648fd52a5807a4a9299ac14b003e031a92ac20924a94cce31b91faa66302540238468a5c3182c97047818f020d8c41487d283f301c40e0925f0c7209c413a81f8a65f0ad40a8532d80e24b4a3d0c7d70f414cae10f8644a65311ec24e41f983f24c9e1848382a64b18d42ee91c6a4ab06e412c9254a647494c3225321808e118c192531f815e03e298ec095001e03e28f9c1c1063647ca98dd2ad0c894c6618b8352a62f070418b863d03e94b4e0e092d2902721cc40952a587c217c49524503a36a0f12213c3e3084d13e628184f887ff0f841ff41eb837207aa95cc1b925fe098495c41038206023a93bc07b03820c6c93b52cf8c124b3a8ecc1c123b14aae0dc92aaa3b30c548ec53158c3e4af2989c5f10c321912988c10f011d4b4e31e92d281a3014406848418ec2210432247b790821d823afc75f0536207c3db530f8c6210c48fd484f8cfa20be2e4884f10da20ba986c5910a1510be31883eb00e610ba985c64d0cf9211643688448ed721ac3b5485190be2142984c2490bee122497453078f320a6a982c0ff04aa0a6a3d8c1b90f614c0e021809a90af19f43d087d710ad4b0630284fd25811f3e43e87cf06c54c06317864b0b9e1b9a95ec1b9040e4af297fc6230956109297ec2f525894bee1f5863108be10ba288c1c123b1143628685590a21106e1f4841aa5f3109497bc0e50eda1fd297ac37704f11ec60f4829f0f331ec43cc52f386d209e2978c63325df119496b52ed8b8a170417a81eaa5c30fa402692e0a5d70b6c1aa42cb85a60b2c1c152e98c9a197a973c2db029d4b962ec85db00514b8e12a80f8a563)) (q (ReplayFast.packedGroup 6 0x1e6612c862500ba0a6c3cc81e8a9df064c0c782590c4a01740f4879d10a219f407f84a7194137f63db92549b57096c07f8ca0999b36aca778ccc9b5709141248daa99db33b412d82571bb533b62b885670abe15b467682591a15341e0c9818f01fd32d62b8855f1a0e37f465a9501093a364c125848729f9540e6e3825719f154060c881932a01375e65881fd041232b49c88cc89a0f341c0c881931bae091c124950119594ef60c9818f01fe473c12a81012779375e68385710abe375c24f94f329f954060eb81bf0ba200a2a7fc3a7079153f60c88193120a241c01454f18322064c46b88d90051375ea78819103260fa490480291bae235ca7dce3108ca53d6a7a81fd042631d2a7acd8f040e31c2718ce31042a08246c74e319b4e07f46e94dd7832606441f480290ba615c42af8e309a0f53c40c88193199a375c6838029037e36ac1228e4b83fa235a718c49d0831341ea788dd7199a064c0c783e907d638c472580390c5601aca7a8dab048a17fc0fe92311a0e1e3aa7ac5d103ad341e3f1935503d24aec68354f18ae206442af8193038200a41f485d1093e53c466694f503ae36aaa7cc5f1108153d61f48e31048a121448354f18abe15c41f4849f29ea53c2a7bc21527321402a7ac55f0ae20fa424f8247120e53ce2438483197953c62e894f10492121c48354f183ae32b2a77c247195953b608091cea9d7064c0c89209197a01140278c631946112c95084e919aa18440bf81d5197120662c9839f1031075616c81d4a9d302fc0cd54e78d0247eaa72c6630cd217a2a71c3ef07d6149aa70c60b0c12141aa6fc1c3038209e2a6ec57d2895536e0b2816b00515366335859509a6151c20194c30a0e45fc90d54d78a5614bc269854ca9ab134c2a38508a9a708c413f54d187d20fb424b46678cce19842f454cf8d861b242f454cd8b3a520c90a85aea9970efc2d5816d03611b562eb85cb0da953262be94be82d30efc0b481aca98f19ac24f54c58afa52fc40085aea987191c2158468a983069c3c2c7850b5d52fe1ca80bb033552f62e585d5297719bc34654b9816642b6069811e85033b8486c820f215909f6140837104f952de3358496a96b1b6418f4bcd86760ccc5e654b38cf609a2a58c6b90d76312aa57c63d03e952b62bd91cca957136c09a54a9873a529e39a83daa94b01dc0f9548ba91621d28cec3b52339528e1c781c9067e0b1aa31c13728c5528616d86d0a4eb1b8415292750e55527e0f78350a93b08e4161549b862a01ec8f75499873650e2432c8652349525e37f943d0e555256397918b035147de06991f6a92718340ea47af8f161ebaa48d1c3288950b62c5942ca91f14ec37f52198b0a4862a46c5a70b75522e40a84eea4ff07bc93f54898d564692a43c3a90e55521643c9442a9071674a1854818dc21bfaa3fc58d0b6d51f62b1849ca8f7182c20d54798b4a50c2a13c5810dfe509c3885477a34e1c4aa3ac5690939519e1c99466a8e7183c20c547180ee09faa37c20121c921a63aa8868a8db1cc42de546b90de4732a34c5a301c606a2a33c2c50f8621d4388546589a6149aa31c6ab05cd51860ef8300a8bf0e64389545d80ee00a2a2dc6b70d722f8aa2cc06d01fd515e19b86e128621adc29d943ea8ab16048e654538dc20c0aa28c39d287150be1e0942ea89f0ed48c6872aa89b19ec396544b827e0662a24d1952399511e059819ca88b160435b8710a8871adc8d25441a3861c42a1fc6ff287b1d3c440543b8fa62212a1cc3b907b550de1dc827ea86b21eca1854338b4250c61d786e10e5550b62d3942ca85f03bc43e542d8a8a16e2a15c0ef04fd50a631981f4a84f1d3c43a54258c220752a11c8750e9e1c12a10c393239a04fc43b83cd0331507e3bd8774a83b0edc1a59188a837013c0e9541982ae1b6419054178c0e0752a0ac1d503a6172ca09c00d03ed50462ff93a4a81f01140eb540d88be026a8cdc0752335502e31581e8a8134e940879258a80f02a4067479789fe1e5aa02c031021e49649f354038b5606c2a00c61f27ff17cc32253fd80f24cca9fdc2d7029d4fe60918a02a6b313a49ac486780ee219a959d2b3229d4f7630993dca7a3013c9e8532f8bfe4cba9fbc5ab23314fd609080cca7e7184c9f8c05303ad484603d9210a7df00640a553ed809e4fae30882e103b14fa60268416a6af11549ab53e78be64e929f2c61300a610729f1c61d087e00c49f0c5f310814f7e2f9861927324e92081c02d00b2040a9eec05308354f6e016861902222106420808ea7b3145c2898572a7af12041fe53d589fa1d0298dc61909464c6a8d1c05123454f4e122829aa557189495553d18c0e4f3e16b81d8a79b01f48fe53cb8bfe0ff295ec5ff25794f26311802d0222128c92753c788f219429e2c2ab06414f0e30284610c954f0617a8b14a77f18c422b929ca77b023c9ddd26103d14ee631893b788b6192a9dac6330c954ece31f81f6a7630b440e953af80e2026a9d6c43b0c894eae2428b28a6374c6c21253a987fa474432252e380da046405492e2a74f01b408c8096a74b00dc1229230a747119c0228324a743019c17a81eaa73f18440ec539d8aae14a29cdc04527214e66900883b0c894e5e31f9336a447129491145618ac216da15dc03f0bfe4e5415d87ef0e96073a9cac4e507fd4e4e10a84470bfe) (ReplayFast.packedGroup 6 0xfc437d86f50dde325c1108d5a992f157c2b68c7d192e327c64d8d5d8c124b3c3508717294214226adc0091ace1bec6fe8d5b23b620ec92a8d6700121bec6fe8d5b23b620ec98986ef0dea0fc4298855f0ada187430f8e590a0e53842848e551aba3a0c7438e1b0d421c5ca504e558ace15b472a8dcb0d42217a72cc0092a2239646aec6871d1e148c6ae4dfd80661bbc37a85f10eb64a7c8ed883f07fe4c4c26e95111bfa187430f8e5907d61a1c7478de71d1554467418e87259e39faa87c05f084d35760bd8d5c9ab7088401985f10fca0ffc29684dd1ad6543c087808f1ab601746ef92e71a41356e6ad950f99464b9c66a4d5b831e043c047817b00be543ca4d814f05b6356aa87cd2f23b23462a85c191009e05326f3c6090d424b3c7438de72a0f193c9314e599caa39649678e52a9e7080c6c954ed862e1b9a9dfc5f10be637bc0298d92a5cb088c10d8deb279e364a8f2c19103264b9268ec6010abe15b461e8bdf0a1e1b2c94e85d50cdd32d63458e08801300246b348498226121450b4009801235fa0e6c0a3020a0302004ccb50012212463781cd008e35bc2af8571008e127c0218045049217dc2448b551a3a044c50b809315d62dd40fe84331a4234bc31c94e703ed2d565aa80930226285a5aacb5516ea01140158aeb027e050420087ef0e96190c0e88da696ab011c022804316aa18b494e4b5586d6157c1bc856d05d6143c5aa81451701073601585710abe318c02380450086127c65e8ccd195a4794664862d039a53cc9df846725394efe6518cbd0abe15b4662850909ca2e020e6cca3195a32f41b5855f06f215b466a82eb0a1e07328f2c2150a021e543f69368909321246544e4580be064c0c780ff04ee32c4103862b27792d1e7168dc704422d1a424c4870ae2157c24e810f0492020c4244b4780ba187c9de484b886211449fe8e469093048c50b4835887a113c72247b987fa1a563f4808e89c3064c0c7829d84ee03fa052c48923c9002665a8013002a0df42b8856706e6157c1bc856d106a2d1c13d8009053a084c110821d0d2a02946d78e6d09c2386a34ac3790ada32b46648cb909c3181c31992d329d902962af8571196a159c2b6883506fa0dcc5a3827b00120a741098221043a138424f827f0056004c00a810f0d2a35eca7982490ace15b450b80a51b36383471386070ed3476496993b90a510296124818f150a17dc984884910961da43f687b9014a100234ac6951c5a17dc9848489086e240e42487ed07f91a5631183e30492193431993bf1b2e383430385f7261212242f4884312061a5439e53bfa5864b4c9df54ed8bd2075435453bf8ace107c2b6852e89c3014ca85429d80120df41b98b4704f6157c2b385710ada20d465a8013002a0de4a76829d07e2541c10a8211191a31f4319860525864b4c2f486a9253a4efc2308526853b53b4631824906fa32d41b98b4704fe360401585710abe064c0c7849f190217dc98484891092212c54287690fda1ee420080f7014b160c06982550202030414e8b7f014a0e9c1c585a3034e1e1c3bd87d109c20662a76ccb51b0215c42af8047008a127c66694ed012653cc5bf868d23fa128c6b954ed8326063c1be8373168e03dc13f41cd89d20b045ac400986fa0dcc5a3827f04aa32d40c9818f0012543c01594ed039a318c0238045197a333465685f7053648c4a86d2010f650736124829b0f6621149009309039a541ea838053008e31c2a83cc81008a366aa76c5710abe33446498249008e127ca838e3480130df41b98b4704f6095465a802b00123334a8685f924621e4c3da829b06fa0dcca76827e80130df41b98b4704f609fc65a85710322157c0c9818f2412127c004950f820203da004c04f0326064490482550056063c004950f2a22544c124829b0f6621149848d2d02e605fca8ccd4d1c1a545618a929aaa2732f421b9512aa23064c0c892092a22023aa87ccd11c6a0924a83400983260644904950f001154463ad875d23b61ed414d8249197a17dca7983fc8013016c02f8193032248240c79511001205c4a8a83152a2f34bc0bf8e10aa2b016c00491d92a2a14740bf81851a6100263268ca700123532a8ac64d19723834004c24909120022a88c05b00be34e47278d5702fe476470d550f80be10c4a8995112a1e393aa89c4312a1e3302a88c24905361ecc42293091c4e543e31f82ecaa1b33346568daf021e0a6c3d988452612366ca85c0511a3a4f6e0c8818f02fe05cc6cb8d43062a05c25a3d3db168e357aa60c59f298136ae63894f5044207dc3198da6968f2d1c9ed8dab29ea084c10a81f70c6632326d5cdab27b6360466681cd0f261ed4a848193031e03fc6724dab968e4f6c6c08ccd195a318c1098daaaa0b328c0b98ca69b57064c0c78dab15c12d1e654855f0ae232d4023849f27b636043268ccd168e54142fc81cd0f26211ca79865eaa13096c082829aaa0b011ca838d9a968f011c5a395051b352d1e023821503fa2d1c2448e2d29d6371aa83c48915d553be07f8d0aa7b74f6c6c054eb8c6607da9edc55f0ae2064c0c89209093e32d4022864d27b6318ca778cb103ee185c3198cc9044253aaa77c20729dd4f6e12493db2a0b12245a3cb470cf62dfa9edc249190254146e381f70c7e18cc7138e2d00be10fc2f6822127b5541612c820715c1))) (q (q (ReplayFast.packedGroup 6 0x394c9f68d2f027702dc09d4c939ace087408a87690ae206442af819300be367c904849927f120a66b3824502061da439f882900be017402d8dcb1b3e353ca8092c3009e545a414cd67048a00b408a81030ed21cfc0478207043a20a46e58d9f135f384496193d11a9e05cc69748299ace0874122811502061da439f80090322064c1f189af098a200c91c84250c4620a49048c7d8d0a36ba4d7c3e31ace087410382450322064c25184a5105248246c78daf1b5609dc67448299ace091408187690e7e00242b8855f09321a1471a8829131336bc70d93d11a7120a6016882908d602dc0a0813907f61f9c39d8547135d20a609b8141027e347239fc5710322157c0c9818f19923234723802d022a10f41f1805f105231f41228da7037e482424c846d1c5a26244c780b70052013c699813b0eb6023c103821d02e6374c7158e148277476c39f813b07f531f66648c8d1c8e0454414843d0ae206442af819318fa369c904849908da2dd263ec82900be10f40168193031e084c9e4808f281239b43ad85c10eca073468193bd01fe09dc6e9482980be10f401681910326063c2428e2d2412369c1098245011e50243ae85c10f6a493c25293051a051da60818d7b0012180441485670ada1da463e4c81a5a614a263ec00923fa116c631868b1c4a06147344c63909600225ddcd31030a34a2425c68b193d20a6414930f105200243428bbb109631d463188291ace0df40c88373032609ec649825918fa482422b8c71048a2d1263ecc630ae2157c24c8c81090a2bea5ddc84b18ea318c41480090c02359c2b8837d03220dcc2af856d03260814a7a8c7d24124f449dc8499190231ac2848c89090a1394342827b192609645dd484b801220a43008d670ae206442af856d032604544258207043a53d46588dc324124f449dc84991b8e14246908dcf090a13940918a5c9097359c08a88290012212c658805d1b663a1c6fe808f0eb21f8c9558e8b8d0a3342743cdb3109632c402e8d67022a06440c992091d0e319c668808f24c24aaa6d9c84b105211142278cbd198a4b046d9484b90524c3c4254e879052398634280089aaf05cc6ab4e55a7a6366a425cd67022a20a4004884b0d0a00b41f58191032639540df8029009e3a1c02e808f0eb61d648ed87e3255638d469c848526ca4b1c7304e879caa064c0c883eb037e00a40278d2102e639660c08d470a3a373a72ac02d1caa371c6c7941123aa4af272ac02d00ba023c3ad875924021f8c9558daf282238d264bcdc71b1e12141228b7490974814414c41f0206359c0c88193199232346e9802d021e081c02e8e551cda20a471692091b4e09144fb811d109650242e093bc90530174103810f005a1214222808f0eb61d648ed87e307fa170441481e9192e340a72ac05d040e043c016819103260964955879d0f3e1ed494f829b011e09142228da7241238b2720c21d1c2938aea8a8d529c3f09ec6834dfd805a00cc65e4de78c46493a680c213043a365a642d2290181319e018802d1959040e0048d010c9e040c2188d6703220de42b681931aba0fa430592091bce318c6388245006e08549f3843b089a044c3c98c8519121d9c31b93fd18ce047428d81cd111a12042f484150cde1b043544de788a2040a680c1030322064c68092091abb11442218c809a03040c6b38193031e11446318c9318e2091410a93e702261e4c3da95090536319c12a812301e9336673093131c55329e926950e992f0954683429da7fa0472081cd6718de088464b8193031e0454653802d02060a7466c861d00be356c92784a3094a36bc67493bd01fe09dc6c74cd9844215c42b3855f0ada4bb4a0293df00ba01647278dcb10ce33f25a3ce271ab6366a14ec02d022a088432085710322157c0c9818f2412126423693ab1c4e187492793c9094a38d467c829d168d040e6378d67192e329c32085710322157c2b6819307d6040c66c8da3037e48240148e2b093211c402784850a1234c40a08c3c99b30884a0293df00ba01647308dcf09c23402081cd67192e31bc653811519b2357c0048d6718de325c653810307d606440c981bf241200a40278d5d1a5a14746a6c1731a9935761108d5d1076476c8be4d5da626495430d851b1d05040e08a8cd9044206440c9868702061d6c8ed8dbb241245f47204103805a040c047805d00b614746a384e119c53366110824527ce50143c9805900b61ed414d82550a3a341c6714ca7822a08846628d5d1bce32b42f98031194e4a7c41f86450c36146c66c4ca7811e016c6534de7844235741f58191032606fc014804f1b67328c0b98ca78a3a329a6aec191032633046ae861d00be482465e803329f135766568cc11ab7017c9f14d0f811e017c6b94cdd89564bfa66ac21527cd326e2038028992f359c00481910326325c64d8c6319024824638821527be324c3438c9e9937359c1108531001206440c986fb0dea1bbc64d920919b2337466a8e1f1b6650149ef805d00b239fc6ef8d0f062e4e0a66cc22119b236dca0293df00ba01647418de309c2344a66ec193032248241f482211ab64b3c66e8dbb280a4f7c02e8de69ab714146ae8d5b1c49357628286a103260644904860b06d60de438b86d105c6356e0c8818f02f6060468c831902e1326e2af856d1c1a38e47208d5d1c79325e2988d670012) (ReplayFast.packedGroup 6 0x12640e5802910e638c4494845f121324246e549299c6215c42b3855f0ada47f464b890983fa4bb2439c8d915f120d61b9837d04f20fec0ea81031ace33046588ca1195a07f4086825707d606440c9850111b600a2280c5710abe011c24c89f901262bf457c84af15f50fee0ea8d6706fa0dcc41a827907f632c46508cad03fa129412b8afc87f70dcc1be883504f215c41fd81d50206359c004855f0a0221cc24c8909090a24a4496824516ea024c424492d8226363c99c8ce90c561294051825725f124a60c88193005253f449489a890e70dcc1be82790a0206440c9804723ca00a42f088730d0633b2494c245094a33a2439c92929f6236a280c191032610cc4848047005214043428ced11ee24bc12288729213366c67c8dc7048a129412b8b48906b07540818d670ae2157c654840b1cc220d424c8769087610cc71647699c62044c3b488d9275635ba46cc093140602fc4fb47699c621da241ace31008e1da66af824529e11d7e1228d5e8a030dac1bc8431087610e4a3d8da71cb613ec27e82451ce234cc17582c111f1102e1be83731c3d0fee1b581d51ace00242b383730abe0fa400a83fb197a32c46568dd7086601ac315803f270a334434286871992495441d883923b648043f19239245614040f4914f050e12c41ed85bb13050fee1fd837d03aa00242b8855f07d2126400a8d6706e6341c13d86851c6253c4205873f848a366a205c48511c90fee1be81d5001215c42af83e90932359c1b9827907f6102c67686851c621cfc6e98dc70c3a10ec952473f8c56095c67c84331a060824952440b925a24c424284a519f10fee6588ca1094a095c49841d58326064490485710abe12640df8103008a00a40e58d671952064c0c881bf008a00a49048d6f0abe15b42428433131e23946b18209040a35ec6b5846727a214246bb8d1b09ca26d20e5c3eb1ae504ee15e8ae28207075441a813b1ace040c3b4873f0012102c25781cb0ebe121466083fb103d1d7e71384a30d0a38d20e5c13b03aa20d420584af1ace045408187690e7e00242b8837d0322159c1b9855f0ada064c0c783e924121a1440f875f25da393c109824511b2129c3d98cfd240203fc0e5827b038200a409f80511a5d1d7e2b885670abe15b40c9818f00be128c2528daf1a16084c12280ff011e09543af481f903e330241ac1910326319c9048dfc881707543b4840b198210f46b381150012040c39f88350c463a2a41ad24f040e084c10e8cb1195a32e49e892c32a09102e0ea813b1ace040c3b4873f001212142058e27087a1a1471a93c9040e084c10e8dc71b3638349e892c31925102e0ea8d6702061da439f80090326064490485710ace157c2b6840b25da084c1228aec88171a2c0c98191241210f420582451b75102e0c9819124120fa42b3855f12122ddc014846108162bb42da8b8704262e242998da28ecb10cc01c84c526f6201400380c18eca030209dc13b03ab359c3b4810318c61cfa09dc0091ace040c3b4873f0ae206442b3855f0ada064c08a813b087a111441a8cc11c4e4b049048d2f25da084c12281d511b21a1472748d98326063ca84829b257633f20eac02d0f66480409f81ca8277359c08a800902061da439f8191032604ec660805f03aa084c65692091bfa32f434292b9103f128c66841d580be359c0c8819303aa32b49048dfd197a023c3ad875d23b6201c1fe88290b82334492783fb894a391465041d580be0024018808f0eba201c4148e8a827704ec6b381d5042606440c988d715d623645748c9b246907566b381030ed21cfc00485710ace157c2b681d525da0feca7a8d0125864b4c29743fba79231f20eac13b1ace040c3b4873f0ae206442af8193241212640ea8aeb040e08744d78dca83ab15c42af81930322482424c813b005a359c08a81030ed21cfc02f81d50fe61fe48ed87650ec207340478207043a2dfc25185c507f613740a0950b103d171671a85c519f1207e4c48d2110ce33820eac05f0ae2157c0c981912412126409d802d1ace045408187690e7e00240ea821d011e1d743da85710abe12646b38193031e280c982811c8b8b219c6e341d580be064c0c89209005a075440f85c519ea453c21293451b8d33d625184a50d0a15c41be856706e6157c2b68193031e09eca7745c5a7a2017c0c9819124124b0c3428c9326f6128c2e24c939a9a34b240fd3d100be064c0c892090fde1d84047820719ea4b4c649881f1c7933d669081730302351c6e7851f1bc6189ca874c9380be4b0c95c84a30d0a17166ab898883ab017c0c98191241200b47068aeb040e370c0ea88050b8a1fac3b381cd19ea219c70d8829894613122e2c1930322482470683fd0b82543a0ead1db0eca0ff40e685c119ea109443384a31c3504ee0168d67022a002408187690e7e180412288290eb61d643ae91db2472201c09d85c50d0a064c0c892092a02013c64984c5094638447138d2f03aa4d647294c939c6a262470d935903aa39fa2e2c5710ace157c2b692ed1b2e017c2e292d3103e36da2e2c05f29ea171209dc8290eb6359c122802d0012040c3b4873f043a324c68e93c9027631f22e2cd8f267618ac9de8ce882774f241f191db005a06440c992090d0a38d41fe85c50bf639fc9f6813b1a7134768ed82450322064c6cf92091c4e0f841fe85c50bf6)) (q (ReplayFast.packedGroup 6 0x214494f867d011e00ac0678495121124be42583791afe372c6ad8cb51b1d212e497884b18c53476649924e98c700241be837300ee09ec0418c6298e317c41fe492f810624ba5aacb551be633c46fc8e010c3212ac927492f903e31c4004492d925e24b2674cdd31bb64c4c6e34c7186f20474496884b925e35fa1bccd7f10960de44c48d25196a002403f884b06f2349465a800919d2262403d85670ada3474638852e9a4b34946fc821b1b25349611082131b4d0de61bc8c6e9a3b212c4c4863919d2484468e82210426354c6d3860d196a002400681d905ae05cc6994d1d909635246fc821b1b26183465a8009001a4b940b98d2499d333a411182211bd533a67208df89097212c65a8009001a4e4265ac04b19d1212e1bc884b196a1a2c6dd4cb5842632d2638c37d06e64c5ca3892d290b753d46df8d93040231e2205c85b0816323242dc85b1ba608046d3485b841e086c6c7440b98ea080c63843799a3a358c03883791ace216c2054d1d86f235ac1028d669a1718bc9774d07a39e340e08c800899db064c063800886f30de4676807100de351c6a4820903fa354c9cd8d4299db0de40c8818f0012010404d91e510b633b469f81710632340a676cced2422350c6a482151aa5340e2b3856d08be119c292437986f23406006804100111d960c881930ec90de6674815706d60dcc1bc8d0100e201cc67686011a06119c9a583270d160f6c1a94d0382ae159c2b685269a0333a40ab85670ada026c6808ced08be119c2934d0182ae06442b3856d03260704969802907d614ba67ad34b0a5d33b67188df929e636fa674c60d03ad3386a8a938e905b20b49184cd18322064c0e0807f0051332602080ce998317fc01f8cbda4b248c22b8c5710abe064c06680c7009a125a65cc201011d32c610084510c3e4f82656d1e523f532a62d281a69947003407f4ca1a67a0ff264dc5ed041e191264bc58928bd324e2518df298fb4874633d1910791318e0c7812301f52d566fc843f1be52bb65958af901c629d2501c07f276526be21d92229353359c6bd82091ac526264c48dbf0442374a4c4c207041e37e2497c6871b1524b60c789e30ae20df42b383730abe15b413f8a0513f2038c6788d0b19da128c03f8cfc92571694a3c918b243d24a666a88d9aa1a0a6a439c25715c1212621e93c8906b096498392aa903f00246b38ca9020a043c672806d18dd072e01f85ff039650423b2c5d10ba600a239fd41d25b5171630e9254839747541fe410399aa17cc9cc40098206072c0e089290eca207c00481d58876110c7134009903e1d940e581d50c7207dc12a8d671952044c3388103038224a40ee80091c4e171430e80650146129497c4009832606440e581c1001200a46b381d510ce32a408985710abe040c4948499090a047c44b4009903e359c3b28009039615c42af8103038224a424c81d50d0a219c6548113008a1cfc242917d0fd61fbc403874b098a335467484a51b3d207e6b387650012072c2b8855f02060704494849903aa18e434281f71952044c0c8819307d600a4022881f0e7e45f43f7874b19aa357a39fc0450e7e24ac46c8ae8903f10c4a7347658012072c2b8855f02060704494849903aa1a144338d671952044c0c881931c5a12143b283eb005201140218da71a6609142ff8b548ecb340c4948e2d0322064c7238433094a26b461d8a5b012600a21fdc3c306a907566b38103039607541fd81c112520df40c883730326063c40f804523ca00a40fb827f01ee04041f58764903f359c08181cb03aa0fec2b8855f038224a424c800910e600ac021881f0c7e4ecc12a8835022624b4424809323f524b67168d9b12563954a868cd4906b332465e84431069207e2b8855f0932207c5bf8aed125612146568215199124ae71682151b35207e40f8909090a21240498b750866110c72349099c4e128c71a48738322064c01494fd0ba2177c337890b0d2212c4398891687f70fec42dc0452a010fee0e089290e7e0fec2218cc9048a369a1fdc1c112521cfc0c885670ada064c1fd850107d618fc014802b008620d41228da71b5e1864952821f1b2e476496991fb08ba14a241accad1992334465185ff042a1864950931310764804414c145039d0fee494873f0322064c20f83fb195a3324668881f0bfe08544748b2b263600a40328093239e32821fdc113048a12146d38daf26da20a20eac1031ace07549cd83fa8e7f1cfc65e41d586fa0dcc0e58633020607dc13f81c11252064c0c781d501ee04043b2cca91ae636046b7875f894612143b2440b9abe08446b541d588be216a0e5c1cb03aa102a1fdc75f195107560e583fb020607546b9876988b24ff20eacd670206075473085710abe12646548d6f1af6110c3b445018ae2159c2af856d1982091497641cb83aa040c6b38009106a072c67686851c621404122887319aa1e543f6890922fa540a484c04729e121ce68182571ba514066c7825719d1072e6b3883506e60df413c83fb03aa040c0e585db11ee091405f8d9f12564cdc91a41cb9ace20d4089837306fa09e41fd81d5020606440c9892910e6072c21880290a0238c457082451b36110c6d345018ae2159c2af856d0a0247f448449298322064c1f48047005121ce6b3883502260dcc1be827907f6075408185710322159c2af856d0326) (q (ReplayFast.packedGroup 6 0x53a2699c57d072215042d7880129b934c61da872a9a5f0e642c4877b232a0664a3191a49a5316040a08399033134961c48295078934862c194be85f316948c7887b034a0be43954ced8b0e33b268ec59d0b5d346641085ae998f0d1c1ab4cc5998e33142b94d1381a6069a687c3af2389341e39991e29a0716a439b85ba9a0316bc90a872a99fb09ec13f80a928b933e61c6944499e316240cd4ced817a066a674c6530d1d33961d1828704560f141b182f104c5338e02581d8892312342488572860f1824a834305860e0d741824cdd80ba4e1a66cd1db24024cba668c05126e132c6232842e995b00fc2ff83fe9927324c6568221041e3e6a656cfa3040e3e72649ce9d1d3e08247504c639d3a07f474d4bbb9f2e3e6c1008e9e906f06440c9883696ab0b040e74aed856a1b4a4c8c00d23f524b699181e889c301d407f44478be2111c42c41d589c231bc4c881d506f301b468141d583aa0de44968d010322064c576802907d632c2576c3730382537c46d8d6319ca095c6b349919a0233b40ea892d8ace15b4039806f0a4d24262ff890883ab2eec0ea807308ba3404656450182be34fa0eac4e118de2d544968d7f1a02140400492e103aa35cc4c884a51a0e33924c8c191032626444c980288a0334045aa892d06f235fc1be8373031e01c403682791926318c6e58cfd24ce095c086879d15da1ed40ea829b0c164b840eb850098c701b46728379125a2d541b9807106fa01b413c818f18c5324e1b9807106fa01b413c818f1be633c4631c43b15d92d565aa8d7a909701ac4254909807e2422496c4e118de33442188b5506f2118c49680411926318c7238df31b96389c08c925319f924b61bc8d7f0012207c048806d1259324e1bc81910326010463181190122324c47388e9005133461bc8191032607045dd80710012010463180291a0632c64748d73192712946724bbb98de13862708b559afe1a2c6c54b47803a45da484c3fd23aa48c2436c4a31bcd212e315886c89c3020c6bf884b09c210c49708d5d1af520de0df804b005113862708d7a9063129492747e5a3b64f5c067474b8212023a270c83710960de44848831001a0134024804b168e2d546b38c9309c232c42f88bbb262649546d78d390c3605fc7418e1b062e49e412a87e50fd61fbc3da874b053e073c1e191fe8fcb1f9428d8cd8977700340c7883b107e476c900929f07fe023c02d8cd11a32545428e8bba99a320a49ed4cb1831e366c69685f31c6a1864322883b2402489c0b99518992700340268b55009601241f583791afe32c46cd8d2d19f217cc02c808f0eb64a7c900883f039e1914160861b0c3238e471e8c931c6932c60068b5501060de4658922b09024fd2658c18f0fde476c3b0883b011e495402c805b0c36338c689831b2535324e32786a10c12498a5aac18f02020454085926f19e12d1e418800d168e040408a810b23f12d1e42588310092242441b8379168e023c02e805b1cb234825a3c84b1062012c024804d0026242441b8379253e20fc5a38b5500ba32c25aad29f107e1d6c8ed83eb06f235fc6e38ce91a42193c31b935924aa377c30d86091bc61a842f44b479b36363c497c5f10c3e1912418c909106e0fac42583791afe06440c98cd119ba120424a8b47125e343c047875b0eb2476c3f18c932456366c6e381bf106200a403c8b549a1f06440c9805700ba00a40df8d8e925f212c4848cdd168e20dc1f58cd106f2343c4974b4783262d1a687cd7f092a12041bc875b253e476c41f922b2802371a66ecd1d109524be047805d1ac524264258cdd1afd20de4258d7f106e24244978cdd805600cc68e84951add2d1e08080c6925f24bc1bc8115168e1d6c6874b478326476c5a38d6f245612040674b479afe064c692492f86f20034026804b125e12040628b4723b631c47138d9b022a356a5a3cb470fe635cc30e8426968f064c0c7805f00ba01646e58cfd04ee03d2497c04b009201341bc818f019a0404497875b011e017c02e805b1a5e372c6a7817f2a2a3842497c379168e48048ed83790be20ffc4978d2f1052367a497c37900be023c94f883f1a5124261bc8d7f032637cc02f861d121224bc047875b253e476c41f8c93019e4efc3224c93890212549158dee925f064c497490980be35fc0c98101121200ac01980c9092a37ba484c1010326031c0268def0c3a0de49c09254906f212c41b8101022a37cc700805f1212318e0c980c692130de49df931a906f212c1bc8191031e20dc4848cdd18c6393c64993130be220ec41f91db253e0ffc04784dd00ae016c6a78171062a38440bf92b71a5d324e6bf8e27009a324a631c3791afe017c30e924f011e4a7c41f84a31a62318c694c61d1a5134c630e8379009a38d4694c5f1275934760c980ce99bb07041bc8d7f0322064c000802b000600cc0178c63192633745aa807700520fa45a38d2d27d638e42f7931a9927064c6928e2698c7064c6928e3496ab064c6928cf8921320dc42583791afe064c6f98e010c3a24245aa892f805634a2484cdf3038201dc68e8191032600ac019802907d237ba41bc84b06f235fc0c9892f00ba187c4848df31c0220dc6788c631926493c694c0331bde349624a80ce98c70174006802b27792426497884b1b02187c02e83791afe064c12c92ab10b21e743cf85c30be2) (ReplayFast.packedGroup 6 0x16ac0b681b487af0eec8c442f390f60bc695b8b8883430e6c9c081a11c4a453c365839b0e660f7c1eb83b7020203341d9822b05120e5405d8f4705e6389c3bc87ab04c6517c55982f10f9d389e1ca8d211c4d0bce1d980d515664c1c37087790f9e0bc41798f5d1ece49dc79f514f9c4a1b2c5e38d210ef2463c54c83b5289d38961cd8733169a2a2c1d883d7076e48920d0c39b270206823d7c3cd110906861cd86ab290a0ecc71281a105560edc8a78289045647fc56f92971c5607743d751ffa3c6374a8a7cb8f229e4c6a0d0d4850d560ecc8ff8e25244a4e64905839704560a240d0886f29114e669cc8adea91f47541265225a6361e2c4429224a90b1aaca3e50e58432439238ac7830e2951f65e591e32409482e8f1920a8f5f1ebc131547181762e3aa37c0bb1515518e2b5855d0a11517654c83b528b947fe60e91ff15661de41d9945fa31e38aa9c1d3831d8640bc107905ca8bb2f2c54c92050ef2463ca27ce2519515136a268289051a2bc2a26cb0105262d32a25cbc70a760632a13c5a11861204e2a9881309dd4c161c583c90fb21f6c43d877b260950668da83c8a817507c0c653eb8b06502a85cc2db0d963f040a08c349e034fac85c946f1e014fae9f5820f043642929fcc6470d193e8e7d193f8a823160c1c5940b82820662a04c06d00e209e2a02d04328030d1c9fcc34916494fd678390eb040242fa9f5ced504063b9a94bc5a5076a0aac18f93d30db2055c94b53e7817a065a9f1c39919d94f8606c8c30a7bf0e648d453db974e24ac54c53d783be410294ac3b50b4a4a548ce53d385560c7291ac39924694936059924c8e2b21e438a53cb836201d48cc53c9a05a3e04130904ea77f096484d53bd808202529d9d3b118fe087c64753b198f637b41118dfaa75b1b3c17253ab80de05c2933cb1b24ce29e49ccc6e11b4d4c7643d87289c3f4c749c7800f1c3d4e1e036938701294e5631786e6a7270e648d4878329094e1e00780f4a0334e1c10b820b20314e1e75f81ff1d794e0e9c1820d04163b2a9c1d03704463afa70fc5ab1c3d4c760d6806d26394e061dd83d4a6f701c496d537383e6529403d81aca6e30d1c821536d82da0c829b2c15f06054d66044854303194d5e0ab8326a6ab169490f53458b0a121c389533ba95e47a40f9807b0a554ce61d18331079139b609b8e6c835f05ac0d75337871a1c42991c73920c94c6e5458e2b16994b961c492e4a62f1b646d3530f99da52fc5c1530b8e5616845c453079516348456d53058336153c2c1872b0dc2306a97fc5030329097612e8728a5f316845e152e585c60e0c0e382290499068606a81a0a5bb3e7469052cf9f3a33b2965c0bb1e894b1e870942922094af61c583c487bf19ac1ef52bb871633b295bc5a128994a9639c9054a54350cc5e15279963650cc59d52679602035453c5259874e37ca6f1cde3110d48969128b66a4a734c4a0c81a4a42b1dec14a9214a49f071c17442f987520be28fbd19d23ee32a291ac589246949361e68cf0a46b1c4c915d1c919e148a62ab947c8343463c3d581a10f9d4896a3c8a8a9c57169471552238ce21a3217cc86f10f20be46f14e47871a391c1e552158fb60f2a905cdd3151548166e98b4ca3ff374c5b3425d86c2097418051f98b120e648f181989d1f03cc74751e58d6e14eca134fa19f42529487051e3a39246928eac7a90efd471620194d4a2ef46640548e1ea29f34bc3c351478b2e15ca8a2c6cf05d13e8e1a2833316353e768da83ca9f3716446fe4f978806126a750c3471e8d3a7e27492a09d3b0ddc1b4837d1ca93a6e1bb836905c93a3e07880289d170ab43544e878686410a741c2e505ce013c0eb42fb8b22100c6eb85068343098c17d81a09cff1adca474e718fb61dec6e94e6d8d560baa734c297052a2bc2722c27b1c8a09fa730c47908f608da72cc04d08e139568df93730705394e1d383a31565393e02593909c730e9471c4e478fb6465467c4e4580ee4b6a720d1b506ad38f69128f45020e3e0271cc3a3174d38d60888f449c630ab41c14e2d87d20fac2344e2b81aa069a713cced18a938967128bc301ae2a62712c0d501b22b5a70fc1b1233201d407c4e1b809a107270ac297051e2c02352c6a50bd138460ef8ec1205a383603881f29c03041c7b44dfd8806125a6fcc0ad046d37ce06b85a3034d0b2616483829bdf0a3c9054deb868e41926f3c3a3236d378e3aa83c89bbf469409b86ab0a19376e1d381a69baf15a424b4dd38b1252fa358c6b125b9373e33f86810bd1372e10994089b8f10cc9bd49af821a26ba64dc61f1935370e10a94049b7f00fc9c94dbb88764c6a6dbc61d275936ce22192a49b5f110c9294b558bfa2d52052c105014936ae2ca94c69b4f1694a274da38722512a6cfc21527bd356e10d8d5a9b3700dc95e4d97807a4e526c9c06326a91ef61f387bc8f770f9c3dd44d187ce1342154c1bd05511d160de874488ef0f9423b4d47872a351a698c5a51a6133c61cc8cf09b1f00fc9e54d8b80d6502a6c0c449259535ee01e93589abb01449ab4d5780964ec26a9c20924cd353e255862304b64c2a6a6d1470dd21bc43779144902f063c40b4ce38c1a338a668c60f19a1076e02981da9a930ed48c7887b0b4a34c40d286d902ae14a26a3c58729d1350e2c3850329d134e62c383c9236a))))) (q (q (q (ReplayFast.packedGroup 6 0x512e9aa92cd1a8d50fe05d8b70a7c3042c760530f957e057c6004ce599ca1f6296ec76f01aa4b2e1dc8d06a57b0a545b38b890dc248142d08861254b21eca43520596ce1b849025253986a30c4600853b2866481e370943e81fb0e8c37085a101f947ae0438a78a38b00340a651a9804600540634e878b4a0ed40d24e31873e1b2c2c9872499530ed4654476f9c624b743b792071d8138c671892a49cff10440a491ea9c6346a473f8e87069604047188087259546a673f8e8706964af273fce8706960ca40808b671712494ca1986e110fe22043bd874f1cfe2e349f08589073246a49878ec1026e16448e2809ca7c33a1c5c4834b16ce50cc43f877b022633c224fc591093e15a42874e87a7c23a1ca2e93e128963a1e9f08b71260e3a1c5785471808e126aa37d27d008a0b8aa25d44b16494a9698392a4a8bf10c46c7545d852a4a92a25c087260e512a965d2cb1d81513e2a1853b189151364958abea8973b0408092cba4ce4b2aa1ac0871e8a499c760541f820203347418f46a7c746449aa53e181aa0e6c93653db885611ba9c3c3a307894dc6303860305d14db61d485a10792460ca1853079cd24a845b853058ce2034c13e52f98a8e134c972c40323d54b765c7829316814af61498e30a5430a4c59252978386070413d4f5fa20e42cc1258f5ea31b46741da85a5231949f61718e2703ad495e3859256a4f3134c2a385910806141a17ec3af0b4a34c417e81a49c6349e43d78dd2967b1684a1a42f38e1238c20d0c27f04f218e496d40d5a4fa0e7c0d080d50696513417981a101aa0d2c080927d073e5134066926705e23b0436590b924a64a5c3a98583010e2cf293ec1a1289a03541a592a4a40f040493394711e8938462c892069a43003407c4263873e0f7c7418f5081ab068406a8263073e513469082f39e8a3a0c178866b05b242e4826901b04960bcc5a64d218342513405980d504c60e7c1948101019a0bc436590b91c724c1206ac2630e660684131839f289a206470880d52596494a06ac3291a42384406a4e83817602f45c140d582020f6c7608f45077651bc06a93871f01387e00780949c2304041ef80cc84c751349528e11289a098c7a28e1f0176494a70fc3bb0202387c760426384c602ec7414e11a89a38449525267a77a010400b80c6a4a7021c5784e118166098c1dd81010b5645da131d44d27b6499c04382631c222aca690cb4d16022f1c04381411a42507ca254e839d062d32350c6a123961b3a927c4d30a1e142c2a392e0a44b136c2b952058d561b2c37f853b171947561c483caa36b1e248d3c777031126ee2e686ce936f26dc4dd8028a30f4654a22514f8b4a0ed48c7887b24a53a0e1d992249c4f0b8c30882e69c2b0b943068e8297871e243bb81868f4b2214397476f810e2d02131c0d50766517c933876f010e045a0f2c3b51be5071e021814c83432f0c0d081e50f4a38541cf82f1038e098a178c59505e13856147828916e11e965e18baf1c2a4dc2178c66b0e49071e1ca80bb04561e9417881c699cb21ec6984bc383ca0e7c0d0873310321c7c1ef8653178633941ca80bb051208ac7138ea1a3aa0942672c1e5073e1ccc1ef8b8309662e225e1c1e5073e1ccc1ef8bbd09662f0a3d5c16d27a507960d08ea128e2079470a8ce5171e08ac3d287ab2726317a750c58903ca33943a981e519ca3854179c3a50716244417987d899cb38541c58bcb240a1dec3ed891187520f2a0f2c2b503ca30e45d78b71073202ec96e8dd28f8f01d40b841e599ca0e6c0d081e5171e51c41ca82890456071c15187a5229e2e3c11583ab0f9d1e961ca87790f4a0654750824c838f0e5417282e7038e04dc8d341e599ca0e6c0d0839903ca02ec144822b1ba61de43bf87a9049a071c17282f185460ecc3e741e599ca0e6c0d081e505560bc417343018692021c0c642f1873204dc8d4877910f60ecc17841e599ca0e6c0d08b67066e0eac48889150b120e6437091b523524f8c09b82e70546097443791a50e261ad435682f110fe22043b187cb045e0c0432f81e5230d09761d5887b0f8e09743e751b587560bcc3bc51a7a91e0652750c137249d35ae036809499cb0e6c0d08bcb169a48141cb80bb0ef21dfc43d87a928ba0eec9508ba705560b940e3944d049a0d7c97c872b0db24db2134c04d2505098e08080cd16e22e0c05e8ea0834309a4365839f0e0e068415a8101234e49f405d8289236a098c1d2930705564f8495e8d6b1e8e3e0c67287db25060efc3d3804925c94f861a3826381760e5461a826327d546d68d3828901aa036461883a5236a532c983c0bb068e4c128dad307236a331a96ed3e104c549f68d38b71171a0e2c70a83a5079646d49f551a7975e2d345e3838b1c2a0ea496e4f3fa34e0f2a672cf471f0649f4006928284d30684355944f28fa3cfc05d8395056a098c6e98c390e7237aa131c3b304560a243bc877f0ef60f343d587cf0ee21ea43ed826904c606f408b8251049a19e433a805d040217e401881cf0f1e1f8c0f582a719ca260439e4f3f8d560684a3e944f01b23cfaa27cb71171e2d341c58e15074a0f2c9ccd1a723494e4e1d980d929654c6e2c1931aa703120c6c7531b828214ec2795297810e2c02905c3bb233146262c88496a29f0aac60e4f6782824e4a7aec34903153cfe8ff8c5e9c4b) (ReplayFast.packedGroup 6 0x4a5c67e5275875e49d295cc4332571350e1ca8d42aab70e2cac05547aa8e1e1a76ecedd2ab5564e1d483b315ed485e2ce92170b5d5646ac580ceaad70fac0e0956a9e273c4c2218f24ab1f0b948d182e2ab1b0e5c388558b803e0532ac4c3950335561e3d79180aaeb0e54aba5585802e003406755839a8e2d7aac0d4190335552e302954aaaff183c20e557da3924862abdc017001a031aab2c63f0bd1386e24a8e1aaa9b47cc2925193a326553408a8e988ca315e42bb8b34846b08d43284eefaaca3c941048eeeaaf31674a4353b386de0d94172412f825e05329d8d3b3276102b60568382aaef0ddc1558e44aaeb0e645b9557388a2367a26acec12096083c81642ad855a1352ab8d4cd148134e61ca8d38a7674ecc10e82211c2d55be6978822aa97013420d55398716066a537d53914de0a5caa54911871a2442537ca6f13c555b6306866eaad718fca725569a99a290a954c609255219baab3c6030c0e0b92ab2c207044243daab1c1570a4d5586302841aa32346448ea555f872a0a446a1555d91ae0a544705543873e533c3924d018b3a340271ad5431c69556e85b90e304023bfa76ed55b1dde07f476e555b8426081c854555987621e12aabc45d024155566a38a80aaa7031401455518ba61784337554f8c1a503aa9bc2d72a6d55360869192aa972794148953889ab1b1426a5549829202527c4d049206a42147c48daf20d1551e3bd819aa7c3033c08f4f378c16105270dc60b1c353a461b7836505d50446088810702163a4204cc073008a0262088cf3702223a628c9d3e11f011e162cf878503490b461d3919285930b4416455458c1e1b3aaa1c113022a3a42aa0c37706d20baa71ace351d8129be14a8a6eaa6307fc80d49f993f254c2a9bd20305b21432a99c073024140ee12d8257207554c6a9b95312a662b9aa9bcb4315ee0a4c51249f9aa6e27e2a9fc5d70b961b3a9d6c1bf038a4eb279fc38d1e7e4cda4f5c9eb2a7e0a3c14b8a7093d7279c4f5828b13c554fe549828d14e54eb62f285d3275954f667c838d236d54ee8ca9218aa7329cc540829313d551861d59460aa670a1414489fe93f354cc506829113f154de14a828f052e2b82a9ac6410d1954ce143828b13ed54c614682851425054e00c800d02a509961428264aa5f0234564426584560992a96d3f329264a2c24d44cd899a14baa95c59324361c82741c6bb1d05344e35c8d12aa53134c6a454e78d56539aa93c2a52a2554961c1830904f14d961d69364aa3718443685503aa36540c5fb551b8d72546a07ac0f50f8d548e1a0834717b5387e0368e1f01ed34860078d20aa43003c00680f6aa3f011404a40f5803e006407a46a5a35a1a942b9551d83922c928cfc6e11635099e8cf82669c570ecc71552a78b564a9a135c3bd04d55096a1294932516076ca0d849eaa371adc5f9551982823f42a8bc1c920555456a1294930e3d2f0e5e181a49d274a2c0e980451d25098613090eaa87b0e1c1c48b5aa47b18ec91e4727a87a1c9a850c6d321415446a889354a6cb1e243e59364aa231e243e59510aa2708ac1c78762aa231b849b2c2a5065a4d92a86c083031517762eb85dca9cf04dc16242b981a6539a127c7a70ec60ae4127545d872251728e0d1c10fb60cec1ab4e8387223a0c96e550b803e006407c5509865a0c0aa82c5910ae6123c28755038d763182987cda307560a943c046a78092052a159c6a709b60aca943d30f027e3ffc9438fc2a91f540ca478bdaaa070cec1978c00a50f4a6c94351bd875246f2a80cf470226410aa7ed4fd1e0e04447b454fd8226045474b54fba0aa3e4c0848ed2a9f3007c00880c8a9eb007c06451f7a31e21ec8fb54f3865a0b0aa77c38729dd4b3e1c592cea8cf0e2ca3354f1867250646d14e83828a3a0a12ec6e104b950862c49420a9df0ea4a1f54e98cd61c72692d18f1a4936ae1f483ed235236aaa73c1570db219c414154e1827e0652a6fc04b018d531e8e98194a967051435d82c4a94318c42f4548f86662f42712c3bf1c4952161dd8d06a8fb0adc1264d258fb234928d3d1a70ef9519e1d4945da3821f6ca1fc33b07914cd60249334a83f0da41ea436384720d8aa02c60703b109ae8c7887b229e0ddc8fb426784d60d7c133539f8ca6126a983c78310f246e296ec3910b0605140cc52bd87460f228fbc3b523ed1bfe152887f11021f043e5874f058a0c0c0bb86fea4cf010c0a551eb8ef6066285cc6030da13a0e8e982c49cab004400c80949a271624a3347158b120e6438a8cf08edf012c9cf426387de0fa428340d581aa1dbc1cf92cb257a0ca498382631e8a3a0ca1f82f107160d5c36587db0ef602eca2e426384c6532c95e876f073e040406682f10d921b0c131926723520354965930706520ef415587072172359c7608357237e39548f587d91b9e07c41d385a5231e344c13e52bd8ede03549659307280948161a3898284c74b747d1947d0ede0e7c13182f11d063d14902838b052a2e0c1d4941919d948165b88c01186230aca1987af1a8d098e96e941f04c63e8ca3e876f0d561b2c38b82d924a64af41ab8f45209a406c3ee824b0e9e4812a0fd2dd1f4651f43b7839f283e3d1c178943f257a410a131d47d04c61dbaa3ed2dd1f460404066876f073e0bc435586cb24a64af41a992dd1f46410aa2ed3eb1719)) (q (ReplayFast.packedGroup 6 0xbdc30388e485ef1a5417b803d026e33fc2e4855d0ad6238c308850f16124da48e885c4961339cc24184e91669238e34a8cff083e17242418b29281e11b234ac6950f420bdc09b869528c6107c2e488e30c8211a459684e509d23992471c2f7026e1a54a318cff083e172458b8d3709d22cb4476846b08d233d4471469585ee33fc2e48b09166631b458b8d370bf613a459688ed19ea39ac471869499eb1c2c38481bf196a183465d8cca962f121459a84e91cfa2c5c3428e7298db18746d982f716122ccc30e85c91d3e34da599c7090e0e5712584ccff0b92151c2a28b29165e12c459542f799fe17242ae856b16124fb417b8507166612146364b3396124fb42b5855d05ee141c67f85c91666120c6364b3396660b5ca0d4b33a7da34dc67a8d3d196a2cca69ece190dee39aa69bce7d196a335a67ac4dd27da107c69e8cf51a6e1a5465a85fb1cf933d630385650ad6119c9d18cf48d2b172469b8cb5192237fc02f803325a2045434a4d3d8c0e17243858709037e23962418b2911ca32ee32385e8891300e424442f796124fb417b8483090a32ec69e88e31c4332d43458cde91c7181c2e4870b0e1206fc73e8dff11c617a4319862d1bb24e1473d48e391c623b423384e31cbd34f630393ed0b921c2c3848707037e34dc65a8e7d192237fc2fd805f00660454047875b23b60ffc4368e7b0c5a17a435b88f49a6f17246328ccf006632dc342811510da334a65dc48509064fb49fd8b3327da32d470c95bd1cd52cce65d8cd70dee332a17bcb0919fe2cd49fd8cff0e0e2ce435b8b0919fe17249f682f71ce618745998e7d196a36cc66b4b338be21874322883b1072476c91c93690002109a58bce8109462cca17bce2111ca1c2c384837506f606fc30385e90c6618bc18f8de11d120bdc58b4b0999fe329469b8b09166a1c1c59c951b248934de6528cff0b9231b4a314ca58906121469b8cb5194931b62a38b28961333fc58487090e0e1b3c20f85c90e161c241b6870706f606fc69e82e71cf2076400a8045009617a4636846d194a21243168d3a96130db42ae870706f615ac30686111c4e34dc69e850f09062cd459c86bd161153b664882211bfd480e9018e2ea79f1c2431e94eca40735ec3f39239279e18f490153cf8e121b9c18b9203a4d63752746c2071bf539e65988b2d0d7a2c1a3d0c6110f41395e02793ce9c5339e43748e8c9a4f349c9f68e048f431c2438393ed0f41354612c8af88f43518c36745c988621e846a892030b9210f42198c828b931e842188d512406172464384451c5135469f98cff8ade157424c8cb5092d1e86af5806d0b9201bc038801d08621c2c1bf870906ea0dec0df827927e6571c3d08cff1b9a35446fa8e4904ae181c9a585e9064e395c31682ff2b8639423d0c5c927e6571c9cd87a0abd70114218809aabd339243d0c4331c5d172621885c90f42579e0228073013517262e495e308a24fcc71755e58de21ba4707951b1c753a1674286e91d011e860df85c91906184c2b283eb0aba1c2c2b78381247a3274af18c8f08624f742268c8b09f61ba464c45c9888657920f6c1b90d2e0bfc2e487a103d957966be95e3837e181ca5055cbab96388437a8e12abc300cc9b455658e161c241f59564abbf56f470c55dd9c1e38bc37b8e3a8d632114358865cabb718e438584a50d0609dc63447f18fe2108aaecc2e119c5575eaeb8dd12a36378428d86e91bc9575e1f5870b0ade0e042b2855d037e1bbc6f2923d0c221bd46f055d5889a322aae9c5f108964b42ae8c6e9212d573e38595beaa371c24383951a8f6f19143db9308aa370b64a8d55cd8c6e39228d8d1b124d55286385870907d65282ae5c6fb0dee3992244c48907f956e627d86cea72b1c249ca44ff89fe1b3a711d5b91c461bdc74455b98de256e2ae4c44d1af156ee3788e0eab6f56ecadb55c78876110c71455b7ab6e384aae2c6110d9d570e2538ba4ab8316dc93d55bf8c6e1a0a497c2550d05214e4298dc5125e383a429c3eb0e1615bc38483810aca15740df8853247a17a431b95bf0de238faadfd3130de23a12429c60d0c22214c30f86f71bc1214e42995bd8dee39f2addc6fb0dde388aadcc6e91c4156de3788e66909709644254ca1890617dc65084caab370e74acd55b5848e48c2031c0630412095c49655b38c1e465aad8c433090617dc212800107f956be318864aa68316449a0850e925b187c49655ad8b4a0ecc90e867b0f4b1e2c3d251a78282469c9f54725875215ec39245fd8b520eec0d841d1807617f40e8476f85b21dbaad5c06f260556a60ff90eaa62300b41039310997300c465c530980ba081c047526b8c5649aa481c4890072240c98455a7888210e48a955a5a03a40bc1008ec2ab4721fc8ca8c96ab43162c28347ed8ad2156c28344018fda1002acfc07103ed471600c91c48e3f0e7438f559d82be0eb43c2559b8e6a1c828cbc58b0a8a465aaccd1d723494f1e411877b232a33c464b939f81664e7a966d3df259a0692392c38d1a3a3404411882b232a1d5499b86ed07911b1e1ce873307bd199633293c68cdb19b43638724a87f0e1ca1f548ba8aa1af4a45559787220662acac07729d506a61da81a8ab030ecc68053e78b0e4f9a4d7c065135d36be1048daeaaeb0e2caba52b787664ada5aac03b16a953761c894dc99fb) (q (ReplayFast.packedGroup 6 0x1ede226843920f11e862c585b68ed71dac825821920851dae10a821120b91d7621992b3270119562f982151b6d183601f83fe8b93163cacd4001a7e600022e3ce5f0df638622e2c399236e325a262c4c51b8208346f644c58412087c6e242f78aca1574ae040578f5e4ada001c05d022a081c41a4001898a578c6be81bf098a015cab286111406095428880032bc600040418cff0b921c1c17b84830b8a38142e393b1062e492a2e3cb290dd211c428d8e068b8b57843f587b5090600cc1108115053e2ce465085410e490bde0df84c500ae559430895e32bba131402b8511062e171202bc003098a578c00085c900ae17b417b8df11b9201742e3885904aa573c71b42f78006172400084c52bc6015caf091db1076326c6e082212bae214a02bce2f1bf6375401985f70906045417b83fc80071314af180010b92015c7198e6b006617c40018dd91bfe083e107861f022a1eda001c057037e1c2438584c507d6183473d86370bd2184473e80011c6600ccaf18e6b0b92280c4338255000637fc684811500b2023c3ae87b5053e1ba41e190972632577a306c057098a578c73581bf0c1a3764ab286111cfa1bd472f851b2ba1183602b8e33098a578c73585f10002172402e88591bfd015e67f8056870347d46ec400380061314af18001037e37ec6ff820f0c1a55946e04003898a578c0008cff0442015c735400180060004af1939b190d000626281bf000219541c08c91190632d430687a118ca559463d86190ed631da3d0c3eb0e161c240df8cb50c1a55942f486170c6e334c7018ddd0ed708246d943818ed633fc3d083810dea015c73e438187d61c2c2b783810aca15740df8e5f1cca1834374923d1ccd1dae022876a8fd30bfc6c4465580020fac67f85c90e160dfc3848375037e39ac7178cb50c1a332cab285e91bf612146ea86371cde09ec12c842b1765000632a8d7d1ae20114000876b80e61daa000c0010fd206fcab286111b091fa60df80012aca18442b5855d0a0e120c67f80730fd2138c6bc47e9966a1fa437a8df7043e384a3f4c5650ad6476464040018906011432983eb19fe17243858709037e1a3431b85e90c2200046f087e90dea37423f4cde100e615742b5845d2606348c2879346800301cc00082091c0a1bd46fb876b88ba026a000c61f0c6e17b438586451076476c9b48001125e24b232ac65507d61c2c38481bf191e325431b85e90c22326437486f5193a146c64546558ca6488a2e3c20f00ba24b22e1c25919b913160018d7485ef1fa498441f7840e043c02e93bb2611041e1048d6480af1c2c383956c80071c2c38481bf03ee000c3038b168007015c0018483090a041c7358cb51995041e0fb8057000612140838cb50d0e337a083c0570006120c17b8dff29da087c1048e191bb24cb41ee90970dd239f2001c1f700061a1c6c64003820e07dc02b82f70b92170c7358dfb1996000c68288671baa081c42a8c8e800717dc03284a5021a131495c88051006000c42291db24721dacad880e50b8e0a1432f45c383ee041c02b82f719fe172438385f10b861954252869518a61fcc3fa91db100e31c41fc84c5007a043435b8d268cab19546798221043e31a467b932d07ba34543748d108b870bdc43385c311c63704110885518ed238e17b820f041231ec42ac06d1875170e65b82091965041e0fb80570b86215408344898c721a0a083c1070b9237fc67985f70912219c3f388511b8121562e18057020e07dc17b85c902261a4c42a822122fa087c10487eb100e131426585ad24f6359443386392bb633dc9bd80450696074a42ace6b1a0a17dc24488670fce3754428d23924d5170e0fb868719fe18340fb82f70b8637a4428820f1d1921466f482f71c16082464782f70b9208241028e1707ba395c7398e291a6a480c73a410780ca12940838dc68cab3414679820919dd170e38488672a0e26b42528d1683ef33fc385870703ee170cab68e7a8b8707dc02b82f70b9217dc24185c3192a00cc1fe87e724721954701821d040e38746ee93d1258634ec0b98d588cab3254737861d2a1d170e329939b0d1907de67f870b0e0e55b40fb442599ae1ba466d41f799fe015c34684a30c461724385837f0e120dd40df8607084a17a45a389ad09061214710865503ee095413f8421090600540ec85c90e121c1c3f987f523b6214433e85c310aa39f49f686cf26d6329242ac483090a333c38389d10b9235ec35b8ca525a2272464881192a9119566ff837f06ea376413d82591261109625186330c0e1724385837f0e120dd40df86471612120c2428e211bb237fc13d82591769015e4718e2f00ae38cc3458e4280af2ccc71b84a3166638dc31188e511c638bc3038cff0b921c2c38481bf161219542438855197e1fdc212805700be320c61dc1192a3d2cce4718e2f0c0e1c2c38481bf162f18b42f4801503ad19564718e2f0c0e33fc2e4870b0e1206fc5848df10caa185c31686331c6e372432692d48cab1c2c38487070bd22d1c4e886551c861a2471b86230cfa095412c94eb1b912c2661d89ad197523964718e2f0b9233ec2528b090fea23946f84b0980ca108a472c8511a9e38dc3448e4291c70bdc6f8821f044208247078c831b9201c496985c48d2b0194252927285ef0bdc6b845c5abca38fa17bccff0b921c2c38481bf0d2a) (ReplayFast.packedGroup 6 0x1cdc2ef85d9073a377a2a5c54b12ee230c0ec87b712f612bc2a48974917b230c0ec85df0bb250bc341454b918607642a58e430dfb1bf468a88bc9c87230c0ec8e2f8a921eda2a5c8c303b21edc29883eb07d21cc434486fd030e26941c5854b08da0d1c6918e2d8106260a714c7310dfa344245ec5bb07d61bf445e90829c4f429c85982071dad38868708203220922563db86fd0a9222524b5c3a9068e556a472c0ef1c49235600a8023019d230e46a88e5118617642ef868301de25aa461c8d50ce2150446183b50afa485a461c8c3096222fa472c8d511ca225c258889a91cb235425f88e489ff13fc1714e1987364dba69ac39b1a69385e2ce8d329bbf50e43414d79a17e436c10490b09213091c484493b8be200fc10a93a891ab0fb41f488f111aa125c49d849a9977034c8c6493b927602cc2ba85570ce2177c2ec89170d0625060778cba9277061c49d48d58d0a23c446a81870ce2246c1ca859d0afa0fac1f48d77134a11a429885af298a485c41188a907661dec4a0819b01de02cc08f4d77896a32f246ac57d0d0a1a1c478867107d60fa40c388d5076a485c29895a71c5a269248bc917233a061c43f891b19e71decac449e1890a120c7a649d5872a09240cd49b782fe3ee24c1d3eb0282502a391c723079125ae00a802327c12556a2488229277274425c88a8922f061c46a43ef8296143a0ecc3ef03b248121f7c3ef03b2260c1c58015004e008c00e8cf311e226dc2c388f583321dec3ed826291e3165447a418d8a7202340c648cf867e4072452c8071f91076646788a50ba200540ec8917127625541f7802711e20724142814b1fa5233e46788a512aa0fbc2e88027002a178c4b589e10da21ae40a58ff892d75144467c8a511e225541f7873313c21ae48dc88750f86528c48b48a591e235dc0138015114a05346bc834b12d6233c49d81df0bb2007496d83ef1f7d233e46780ef19ed233e2ec801d25b625ac4ea853b07de009c467817102be3ecc7da8fb90412081c2a68fbb08ce3a926bcc34907360fbc2ec801d1af225ac96d8fd503be49b449d4d7987360054155927c9aef061c4f08d6f8e662062452c0d5114934d61a5937c87df0fbc09f895487df04dc69a83ef19e50b9e1cd82e687df0fa41f786cb0b26143a6a7c4371d9534f67619057086e416269dd0bb215e081c77142e785560d2c1734d37871a4ce269ac14113a9349e1d99216990f321c2a58d109a47061c4ed41a3a31e068a4c3d0192b4923d61f683e9296d1ede3db85bd0e6e1a2c3988c9d030e23d44c389c107520d1469c891a9a2f169c2924d158b1e34423dbc5bd0e6238b43db8d11830e2692684c21503fa43da67fc5a70a4d33ee1d6951099ef0eec9fb4cf5a22e42d41258f6099e7061c4f04cef8bf256d242bc4a30c9a215a38ac2450e29215e311885699bf41a483b84371d91336e2ca859113b616344f08cd30ef6208c65f4cd3a7d60e5448d4cbf8b2a14c42ba85af0b3632f60c389d099770f048cc48bd8b52264c45e84a5194b128c8c64c9d8b1a534237ec3eb0dfa327465284331ae532761f58d75086a32746be4ca5990e0fb41f787b70b6216cc2b947b787d632743db46fd87d60fa46b8907520ce35bc21c86fd20d1327621885d90ba2192a0c3c187193710c42ec85d10c96326a42bc06b04b2215c9554c9b87d60fa464d9067087641aa64dc433088641e2643c3eb07d241d421990829903110421c8f1096732ce49ef4c6daafa351a5dac1bb037a1d8a476c87b256d139e1e081b0830f061c27346fd8b6616c48d64187830e1bf4476497f8efa205427648ed8a92151c7b389d48dfb061c37e84b10a8e3d9c4e446fd830e162447688231ece1bf2476c3e90ef633c40599195192e194c24d8187288623b2498c39b07b523b62a389b491cb12e44d646fd8a6216bc2cd85471391061e0c385bd030e24c447287db07321cdc7b388ed12fe098e1d483c8830f0fa41f58469176a239443187750c8211ac04188f11ece27541a486fd026e4f7c0c3878302ae21e48d294e30d56155c13146fd87d60fa41f7850d0a121aac2ab86fd0db21492497c58d125d30ee243906c91cb0fa44724bb587d21674599882311cb1dec8ca88e5133233c48d28c970166194c24d86b7136923b61a488ec966716244cfc5410b5d26661cc89018ef646549a28cf091cb1dec8ca8ddf27bd139e273899f12022ccc4cc88e5131e12c44c94bb3890a120c91a4b39a392325a599c4e7133e24042c4870d07d2137459c90691af235dc5d988230b5e1664599859723592ece3bd919527be13a48d24b3989ce14cc4cf44e7920224c44cc86b7120224c44cc870d0ba2178c1f491a510ee0f349ef86cf09ce422a498c3e907de162c4988509162f1aac09b91f892630fa41f795a0920314c4498898f162e162459c899f0b5e208c3bd8d4712012c5e58b8b398a8a3d9c4cc493192622cce497858d162f267c2cd8992926316241f4892f0b1a267c9e385ae925f0fb41f494d10932194c496c0b3246923961f683e907de1644283918909321aac32980b30e291d76251875c91c7010472c430f861e4c9a42cc14116192156038930290a701640858451011d109e91c8426908b017c0188cbc839712140e547b78f6e421421d9076900f139c7e284e31f99139e27384e520e1142e28494730a15)))) (q (q (ReplayFast.packedGroup 6 0x22fc123890b1aa2376245fc56b0aba141c0008d91125e09645db486b8ad615742838ae916f2242c4974401800236c44358c951cc623c42278ae883db146c1bd83750a3a0c9c318800106fe4b64345929d0c9639142f584010fd236c46c88dad1b7235146ce8db504b21894326806707c207b23f4c55d0ade125c1bd8375064e1fa46f28dd91b92091c24186e116c51fa60fe88bf0fd207f46ac88c31aa922fe57a8ae504b223c2200c55d0ade125c1bd8375064e00043838dc11bfe36547018e071be2352c70281b90c4a1934241803f07c20bfc34b8c13101e1adc2004003800237247198c831b3a38dc123800290af36341bf8375117e35d448186890d1609ec42b882f12361d7448b89291b9238dc474825915f924a64a489291bb210cc251824716ed2526478843315d124a612c843315f11d766e08dff1c061d746f8491b80020db41ba837b25824a8c99082eb064e0d4248bc37506f607f46f28ddd1bb2128c1238b7708661b846e48b6526420c9a417c00106fe0dd413d83e30e0e36546d88d911b5a36e431184a3037209643268b49178a19f436d8659105d215e0008857120e242c6c8820718e5242e0fe821318ed241e0008dc11b2a080463d485786fe0dd413d8857087a2be45958ae90cf623c4701485798ee31ec64a88571921240e6c688bf11ff15ac2b2852491e300046d882471cf523566e680011b420dfc1ba8df50d121a2c0fe827b1ca23934461c259048e2b8245fc5650ad64e5418c85271aea4e54177862f117e230c46a862b00d64b143cf87f708524f0c344843311d3128c71b48d5887a10cc63b8d0b1b91230e9e188c311aa07f42198dc891ab00042198d9c918710cc6f848bf800235846b291b103fa35a245ec5650ad64b0c9e7852e8d7b00fc8ed92010c1a1af40e748af820a20da44dc37506f60c7c28f831c89ff0004384836d0e0e0dec30184ff2171225e1ba837b0db20c7c9194895a962516c5f3489389a61514283488f8282065a42cc37706d20b8a41bc215048a24a23dbc0150186554a38ccfff1d8605cc7e146fd86820d1c58245e3827e21622efc015106e002226ac4d50bbe3b2c10390368bbf08841048ebe87d74adc8c5921c83b30d1414b8356830f0e2c99c401d8556453a00ac015003a07643db8549030d005600e81d9002a22520c3c0151936264c0c384b3134a36ac4c7401d8afa177c2a085e310461deca5f801d07d623fa2f1c57d1a39177e00e8015112617462a083eb868e03262be80c887d30f04a1542638b562502011c80127d5005600a801d0046076464d89750a820d1c39289a511e2263c2bc80c99a3a20ac3aa80278716098a011c0151c521bf400ace2f0ba2076400e80270e7223c41f484670a6249ec478857d01920054011868d0ca61c640ea91ad019e166408f85af01a62084411918f0ef632a42d585e287d30fac1f484690d1603241f583e90a8242248349077210e128c24189ac804f076400e80c907d6009c00a909d2106128c4bd85411bd61c941aa89d110320534a8c89c88ba30fac1f4846b0ba2048c2a485de90d7380c1098c948bbf007400a80230e7223c406745d187d20fac235801d020215240ec907521063b4c019805f0bbe4ae46e3897b0af225aa24cc0d309310fb61db83ec84c33e9c1309128893340ec9e443ed86964f120ffc86b03fe084410a81fd21d907fe71081ff21c9007600e83ed0d8e061c48d43ed8ba2007446181d907da0fa44478499093648842ba85950ca6167469185330b5e208c3bd9195192e334a447d1a9003a17441f583e90d8e32f444b846b0232223a44bc8c303b2007436385d1197a225c447c0c9111e22f244bc3eb07da0fa408c846d0bbe1a2ca68918919b632fc6918823072e461a2efc0c907d6420c251909c8ba3174446181d9003a1b1c6bb45d9872a4faa2e8c01d0d8e344200ec01d0bb2174432585de8e7f1674a6245e78bee240a2f1c8bf1a8e22ba00ec8c303b2007444b889b097e26b200ec01d0bbe119c46a81228bbf03242ef85d10d221a34399866e803b10c446181d907d600541f4802308d2179c1ce85e30e66033c08f801d004650e41ed83bb01fd179e2ef85d10cde0fa41f5846b08d24e6c46181d9019215042f389170962241c39f84a32226091c866473fa23e091c86b45e7819217641f5801d22ea44748b290d50946242c47481c903fa252439f90f88bc7179c2ef85d10bc6225c58484bf113524be0008da51b3a138c6da474d8e9a1c4a44bc4b10972225a48bc9d1135a196c48548c38e6e52342c785d1019216342ef866f0d1d22f606483eb1f0e22a6253907c911f12942518f8e8a97119c04d40c98192230c0ec8c9d11e20fa41f6858d093246a445e80b30d0e19c42a5892f13b6160c48b454b990e1eda064c54b111e25dc46181d9002a008c0648e430b1626d406788c303b21cdc04f832913820e643db85311c5a048a064c54b111e225c0118015019225dc4e083991186076439b87b70a62390c04f8e350b160ca404189831369227e10981fd042a3bc2447c8c303b2390c2c589770a96177c2e880150046033c3378d151186076439b87b70ba2178c34992990d9e38d4454888f113e02fc32d86b71ef5345646181d90e6e1edc2ec85d1024634543494e43918607642a58ddf8e6e523268ac4670c9525de46181d90a96) (ReplayFast.packedGroup 6 0x31cc150813b19311006000840118fe084463944018002084c10e8d9880073634003856b0e0e1c2427f90b90aba100430285070c021a240018df71c0a1d746f88c7b09c6113c5f140038f2647d400147938e1215942b5879310be23fa3c9c0010006109c6ca4401802a1c2c384840089ff0054000870b0e120db41bd82e52ace13fc200c401294217a431788fe8803176c32542f79afa001c6c6800106da0dd41bd83d508020b9427f82f6880336340038d7d0f661c242ae87070ad642e43f4806f0f261a2c9909303064a143c020840116ba3d9c5ac47e99b1a001c1ba836d07aa0bdc1ba87070e12363485c800706da0f5439c882f0fd21814023919708351fa66c6842f106a18bc31987e8906b363400387b306ea0db41ea868b0aba15bc24b8689085e20bc3838709217215ac287837f251e0dec41a831d064201c4a7586d904fe032c2008b5d16b22d441a391e4906b4e549bd87e8905f4b0442a889b272a10bc3f4c37f06ea1a2413d868b11aa20bc3f484268f671c2438382b521720afc02193ef26060afa3ccc02502951e4e1ba836d07aa0bda3aec0011bda365415e8e04857f00043ae8d991b6a0afc68f475da48e0af41608d2a880300042008d95196e092c6ff44278eba37d2212c63326f50a6618e93c083ef017465c41ed800236520f3c7090e0e183cadc41b788a25752003c0071ad10306a9d87da80c7571caf4400783da36340db8063008e109c32992e1215612043438799275e15bc2b2855d0ad6001c6658845089a331428d92a30849001e1bf837504f600042b785650aba15ac43980071b52113421d8da503ee4bb2003c609006e09140f38dd50226096441a829b000e03043d941e786521c1c6b28cd50f261ed43c787e30c32091412c8b4f03ce0a641d185c490e739bc226843b1cc6394428d92a31d092116665843b19851e660f681b7084e4b846c686870d651af62c4955a8d67230c6c18d7d1b3e32aa304c21503fa3752213c1ed036e018c21380730aca01bc2b5852706fe01c41ba806d04f201bc02380010e160db41bd92b50d1a1a0c2e5863508360c9c27e82eb06a1109e0db935300c50e0645588b1050a22b20fbc51b254636e43748db480c706dc0f68d8d0002018c0fb8381084e36a4639845104422ba2213c4270c11186e30e93fe8c1339ac6478e49022a17e4109843d10890e060fb92e10d0e0e043048c8f199639247378213109118261c08427a492085457443818002109a0fbc00103ee4b843438381084f36a46398da1195e36c41108848870309146658c6519860a7608a8d5a83ef0004150811503ee36b47358d5b1c9907de1508001048e36a46d08451044217b46db861d00be109c41c4063836e07b46c6800103ee0a7415080631b52091c73542a1800231cc1238c9080c736340f681b703ee0a74000845100c636b42f98031041e0e02031c451000217b412391f51b22018c34693fd19d50a760fb829d27fa1a3214ec29d000207dc1508c73042a47d4634837f06ea09e44398c768543114408a8a150d1a4ff4090429d853a07dc000870b1b5239ac64785f9022a084c01892310f261e5442387b5253e0a8414d83c304aa182424092e92b7e39ba304c04d082e1824a038d048c1300046d480310426045402c808f089e39742a2927a853b07dc2b7855d093a10043048e6b191e332c2438115142e0a74346460983ee10042ae856f093a186c10a8609192231942438aea8c13114408a86088c3700046d68c73195e121c2288b748803000430d84011b59186e1238245199d1826346829d142907de38587090e0e182c970866f0d0e55ac304837f06ea09ec30d820903ed186e0008c771b223774ab98cb283ef000430f861b0d6631cc6d88caf08a2096401681f68d6717cc12288bd18c9186e5748ae108a2096464a4609800236a46478ccb1cde375444f8115048a1e620dbc1ed1afa186c6c68d710d0e360c4618619088617c43858707042a24ec9ff8481107620e433786091b0a00fc90081cf23b618340db83e10e0e1af43598c470ce61cf2461c0011ac122f622888578062083a30dcd710aba15bc24b81ed0002215c30d8615117a005446180010e161c24241844310d6262c3468db50bd218d43748db891870054000870b0e1236a4123848316ea2414219868d2b9a17a245ec0150aba15bc24b80010e161c2430b85e9117a36a41238483120922f622184831315186e0f688570aba15bc24b8001118622f430d861f0886120c5ba82471b724f3c6c848c38d5600040f683290aca0dd46d4824709062dd421984410d1a1c14724867127fa21848cc887b233a2a1245ec55d0ade125c22185f7000221ac2418b75049232bc45e8221041231cc6c88071117f010404d48bd80021c1c32293a9107600f48ed8d1f07f20b6c26e86d290d717dc01f824729ed215e00087071b5a39ac01f85ff042a110c42b886b24aa20ec8ed92010c1a073c26e8aec90d7186c30f9097279e376242bc0151cd6000438587090c2a39f442b86170c3e17a40e08dd890af00046d685ff007e495441d91db2402183435d81ce8803092465741ed83da47d445e41ed9b1a215c34486310ade15742b581ed25b21a2c94e8507092e10046fb8dff1be23814241844109c630f2200d2d9085e000e1bf837504f6000c200886b08821114645486b90d6)) (q (ReplayFast.packedGroup 6 0x1e6432984970d26176c2e9864b25de119c286492f922617a40e181c5070606fc6af82471acd244e0e1801b004a0714489941d073623ec1c1818f115a05c428049138ba617943688a75135a1e660098798879f0f541e7839b11f2246448981c1037e24ba489c1c10386071404f8f990d12244c8dc827b10de167447b887b0766520c39594b511f50f3e1ea839b0bd207040e181bf079e07fc04f868904f62dd448f828513150f3e2f485d30bca06fc1c2839b13ba23742c486d113b646e41e78afc96eb004c012814b037e2dd24eec9571f32385c4ee4afd95fa092c12490ba95fb3d6c1238f64938317a44e08afd073631946334c69804a004c0a581bf11ba2dd609f8b7498cf174c0e085e5037e1b4457a88d72256091c86f4c65838206fc53a89db27ea091c772820721612dd67e082471f792bf61ed89c18bd2070c0e289c1070606fc0e0885b1abe359c12388d6935b26b47e649c195fa0f4c5ba81bf0382261a24bc9b513810fbe00980250b22100c24b856907dd26d635c89b496eb0e6c1c288dd11e6222c2c4812323720f3e05983cf10ed2bd669d8af521ce08047824b2b913e3c02594c0ef04f117a60ea85e9237d2c76854820921a52c560e081bf1af11c568629107048a3dba2f4c39b0bd21c52584cef9040243822f4c1c1038606fc91b8b0911f217a4812901b0d0a0a1413d891e8bd323e40df81c1246e004c0e18025162a07f4122828520723d0c48f86850bd12c560df81c1246e41343459054961306fc0e092370ba6070c2f286d1160a1ae453a81c9204a406c342828504f624f2582c1c1037e40f482881fd204d1c561cd85d30bca06fc46e88f311ae1b4435c90510e2a409a57ec013004204040638e3495f3254435c89dc95eb084c0fe8ef490e30a1c95b918310e1001e0038cde95db07040e2909095cb1aac1624ae39a4a37ca570c39129e12a161238f44928b251435c89a094eb23e435c8918935b04fc47c49938202004c01080c71359262e4c5899293b7237435c88f293a327248128245209927261258249203527064ab86bb13ad26d635b894c935b0404009801b012a38d24d2c1c1205a06fc80d80130036080404a8ec0932707040df898fa03a40bc0fe9042931707040df9531205925ee152950892ef1b84523497581aa295a4a4c0d5141124be0ff88d692530eeca54491b98ce069248bc2ab24fd24162c380bd2ab5240e831905b0dde417247fc3c110f91996119866491eb0f0407781ac91e3025c76148e9850e21c226dc4db02ca14a246ac0bb1d425322461c38d28ee0f2a45ec38b01764854ac4489b871623d244bc5a9102d21ce8da81a490d70e2c1a3885fa8324faa422d2c323b211a2416c3151c1907ae018820100ba20b40f548358062045421e8ca69063081c95548298066111402e87b88d8302a402480148c6b1b2c9278e3082ab18d48ee864f02a919be09f83391c820652183c3070c9e1b04337460d8076476c90088290c1920be2ff84e50c191d2e02c874a8fd33e440858ed08f6715dc2d747938b1a16ea00ac01523351d7600a95428e9b0054a9546b3802a3a3a333c0151d3917a600a8cfc8bab0054a834307802a0c1a2e3c0151b9d13fe00a94da8993005433344c5802a5362244c01529c9111e00a94ce88030054931431d802a486a0aac01502a90bde00a85e88053005401442bd8c3e017410b82bd066e07aa15ec5f3042e00c43cd92010682073a14cd1fb0baa11fa0f3c43b09921a5209dc10b1061018e0279390800f113c64040039b1a001c001813b057a0a64031851b05ee079c18e84431c7d0c7622181e72b750bde031851b1c45018e1bd836d2492190403192a30e120dd41ea932124f60c7471186e70b964a4c91f429985ee001c00182bd098a15941ba837b1aca35b48cc840114ea22141da85a50f1606940ab82988803001c00182bd098a0bdc2b283751aca35b48cc88971a6229d217bc00700060af426280d3027615941ba8d651ada225c6d38d8914ea147c0d842f58af616743a642bd85ea100403882f505ee001c001837506f60af4223848889c701049d344898c820c9402086b31ad10bd617a8002888f1c2c24442f7800647d417b924905ee10060018641000e4ec41b6837507aa2c741a38d6c85ef3634003800323ea0db41ba83d524f602742d68255000204046b48d751ac220dc4d78cab0232339a17ad1f5087635d2171c58129150afe0238416857b4ddc19081f2836f23b4437413b8276000c00381b70e1215942b5885f2b6d0a86095804319b1039608680e4836f47d409dc003027606dc0018007000204ec3838d8d06da0decadb95cb0542468c17192808543000415086fb191637dc6d28dd10be6215a150c0011c2636646f68c7f1b8a383c30f805d088e21ac70e86870b8d04ee00195c906ea001c00184c506f604ecad5831d162a35046b282f51ad904ee003800106da0dec1718b07057e1c242ae87070ad61b44369860f0a11000e6be80071b1a15bc384855d0e0e0bdc27f90b900061a2c15084010276138c15f92c1092e1d743c984451c1e0af471d47938e0e2cc457486b9048e39f23aec0011b3a36b422284831651138e0008b0715c6111421e84e3048e367496c8da089c738cc96c8e4c854300046f68d950eba31ec10b8b07088a10f46f892d91be904ee200800118fe) (q (ReplayFast.packedGroup 6 0x9ec13c867119752346654825b2339157601b8c852461126624c855c918f161caad47ab83822c54368c6d121d6080c89246d183fa085487f466f838206fc71381fd04263ba22aecf7f1f1e09647c04497aaba0a5c14988fc86db0ccc46f42d5877a0c9a10bc38b0cdd041e2c792708027004c01281070a8a053416a82170a8a125c2e985e50d9e3f3216ac2d5020e15141b683290ba6004c2a4841b0aba0ea4a9e455d8b1224342ae85c5273e556a2aec3a7074624dca65896085ab041c2a2836d06520ea42ae410785aa041c949836d8ba6004c01285e5037e05348a242df877e1eaa083c1070ba6004c01285e50da2052c8cb84971275041e16a834705be041c9d6858b09a60ea42d3838b0792250c3ec410785aa0d1c16f83a9071607040e283651232041c1e4896f0fb24f4c18f887b02da1b6469888d085bf174c00980250bca1b440a58957232e04fc24b8fe0820f0db41b5834707520b542d3838b0bb6006c95e8d3910be1f744de89d70eee1634269857305be47ec4d094650a4a150c0ab86d9020e062c21f913885ab0ca42e98013004a179416a893c8abb217c4eb42d5875225141c5832907921f6448f86d90b4e15742698d4911a224cc16982d5232d15761c583c90fb2463c42f85d30382004c01285e5038a06fc0a686cf118e0bac743836526ae157248fc9450652532c48f83a910be1b844b0494782da4a9a4a2c94507520ca41c583c911621f6c355877b232a4f7c09b919728860e2c1e487d910f627142d09486928b0ea44a245e18d5617824a2c32910be4a4c4eb490d936231b4486493d8da2052c8cb893d042e275c2c1889a928749c46a488d083cf12940f3493d936a24ee10b91f8926f3d9c463493387520e2c0e281bf0b1222c4736889a925f16a40d849238b1a49c248fc58b0a8a49c216fc013004a100c97287ed05be052a489c7d9231e21ec3cc48fb8a9216f247cc9d11e9a27245428f40919709146df48b58af64cda459d5290fb122c69cc83c890d31504a66485f8716217a3cccca9260a4672304c59f166517a62bd85ae8bc304dc8cb455da9fe1f643ed918f0ef650444b0921f0b46271229ec53b234d141e0e081c307822ca2213c59d0e590f462a792a4879f14d43d94363879a0d8a1c0cfd31e7a092c7ec4217828204fc4a64107879221a438140218bca00841db85db0dce041c1dc83bb0742070400d802502e2085c1c085a5079e236c370815f2016095c12c9494879f07040df86e102be40240fe900a842f085c37081c121d240340ef815f1161085e45586e102be4032083c10700420edc47d821711bd0b960e081bf217e56a48844217876e0ee4491828506ca07140df83cf042e0b941e89054879f0edc2f285db0dce174c0e081bf214a42f485f83d103fe42cc325820b0de63b5423390b6842f0edc2f285db0dce0ee449182850776070400d8025037e085c10183cf27ea449494e817107df117c233852a879f0f444c542178bca0edc2ed86e70ba607040df90eb21d20f440ff90e10c96085c3798ee708ce438a083c10700420ee41db83bb07420f3c45688b3116a22c411582a5071e0cb43e787bf07dd0f3e083802107720f3c47b83b70772248c48f82a50742057c19684270f92514a213c3b70772248c19682a5071e1f041f7c13f05890f3e01083b7079e0fac4af43cf804a0edc00d83bb02e217942ed86e70dc2057c80242618ce2098412d82591f3d041e355802106ca0fbc08388f90d7624342c987330e41041e1f780210d5617241dc83b707760e841b283cf0e661c842ba85930b3a041c4a1894d0dc214cc6804107871e1aec499810712c10f3e4658967126e0f3c4a843ef80420ee41db83bb14ea109c1f78653076e0eec29e85e10b4a568ca1843ef87760edc1dc83ef128a109c2ae8af90a0e178635c89428abb17842ed87370d061a3a29ec6b91165141e2bd853d29990fbe24b86ab07de17942ed86e7084e141c32d90970d721b844a145078d72251a213c95711a225bc49e83cf871e1694083c22b24e900862e985e500421c1c2ae836d0ade0f3c36884270bd20f6c00186090f32125c28381071bfa26f425889cc820f0f3c01087070ba61794368842706da0f6c3cc868b020e276a283c021079e174c2f287070da2109c1b683db0f321ae424b80030ade15742b581bf0a0e244c4978dac8a0f5544283922092271ae43838497000615bc2ae8913125f196c6fe894692271c1c0e08dff1bb207f44ed4507aaa212542a385068f33000c2188707038206fc6da8de11c0a09141238cd71cfa55443458481092a39cc71d861f127518262e985e50e0e1b440df895115f236d40e488ee8bd300841b6873707b5109e0df83cf0ba6179401087070da229d46da8e050382392c6f043cf80420db41ea85e900420d2c1e780210bca176c37381c1037e109c3048de903fa36f2304c1c1038606fc344868b04f618246d88d911b72096437089228c1307040fe8de51bb21b8412388fa884f176c2e9864b038206fc6ca89071c164bbc22f86890d16109a1e7c34b079d17a60108107283a0f3e46f85e50bb61b9c3708d88820f07040df81071bf636541018dc0820f07040df81070c1236a2010c0130386006c0e28021079e0e741c180090d8e033a1e7c5d30bca17a44e083cf122624bc1cd83d30da21e645828c688f33) (ReplayFast.packedGroup 6 0xa40fd91f10d66534a183c05908aa423401783070a0a041224ac22120a50c1e02c8455211a04148298059086200bc0288d870c1e334418390970baa1254686848d0d463d3c290900500b6370c9f69028860f04549f68a032052095401888ae80b300bc8d1909f00b240a49ee821989fa083a106c17b200901661068ed1085e40fc02c843f10ad0166217903f0382016401791a3213e014410c84fd0e82106ca3d8b2d0b9617342a6858d0d6e1aec598875d160d086601791a3213e083e37a908c841b00bc42a81ab885e40fa02cc02f00b2418c0d590290436080c7688855207d06ae3098e5680b3088c10c820d1da240a4029c943207d00be0179052807747d481f402f807640a4017820f08c601647c8806d00a6026a056c0f9035602b2107c79d212600bc846803b2052083c1ee8104841f20dc84941058dea427a017c79d21263f3c768802f020a0c1c84084511da240fc02e90930442083c08a85ed011e425c3ac87e30b86337484d82550c6e193a183ced1020a40fc3ce909304423f3c017843f270a083c84d85ed060e425a082c79d21261574082909a8abb01644338f9088a7426c183c687214504167e78221005e114408a886d02e642044a69004807701647c8879d21263f3c01d81f70be6085481f81051da21e5484b860b08a620ec9008cd516aa3d3c84f84951c360c1c420909a88a73b4484982150aba114c840455d83ee40fc84982150c7e186c2ae863f04ee193e32786828f2b3b440fb903f2126085401d8cef240220ec22990810c7e186c9ff86190d63219c84d461b88620bb2229c43f0c3504160fb903f21260414900883b08a61954840445380ee4e5a082c21519aa33bc7a79097092a032a02cc79d21264fcc81485f3042a041402c8ed108b242041bf92ad1b6d0166082843127e640a40fb903f0f3a424c10a8fcf00760164084874b1b86114c3ad929f1e9e425c900883f0c16125470d8b55213e0c1c2aed09b0c324ffa082d3f3205207dc81f879d21263f3c01d882904aa096c84d8105212e497c768810908a71e7484993f3205208547e7803b19de1e5494f874b02e6356c22990050d624202082d3f3205207dc81f879d21263f3c01d882904b6426c31c8255042a17cc30592e11e9e041405182450aba1204a098418915f0854677824711b120a60fb903f115e3d3c4148857a3ea4202414c21525c2425c67788290f1d20de4a2908c905348e41bf479d9f9e1e7423284611da20604846479d8f3a18149da479da0a640fc3b4c1f727e640a209dc43d02751bde0c08fce885f07dc829429b8dee427a0fbc1f7210220a4768842f20e632c4849829b1f221da484d82590f3a040408c88371e9d1e76217907310523b440fb9081012f011c04b429b90523b440fb9081085e41cc658909308b207f412b8d53115e04343ce8f4f0f6a4b8414d8247212d10be42b8f9110523b440fb908103fa10bc84d93fd0862117c0e590931e9e187c9c4442f90ae3e444148ed103ee42040fe862512a2072c7a7804102324e24849845f085d25460fb908110523b440398431088647f4849485790523b440fb908100e636bc97d90929053215c839844512de424c42b90730bfe07f408a89511052255e84d848312ad25be42b90730bfe00c4225820e90af00c402e81f7210207f442b90930be6187c4b792ab1aa6426c7c893fd0862083a4b7c0310f361f8c900896f19aa33bc2188f4f25c2425a42bc03100ba07dc84081fd08ae215c4d68f9104ae1d2c3ad875924021f8c67781e9212e170497093a51e9d26b60fb908127fa254484d485790ae113c846485783ee42043028d5d0a3a3f3c0b9900483ef07dc42b843d1da1215e0fb8857134310cc839485783ee10c442b862b03fa011c21c908d25464b0484f8fcf16aa1e3c3f18d931f222586036809a83ef07dc4b08ed092bf1a1484d41f78062215c0fe9385022a426c0fb875b2402257a42bd0930be626844d688571da126b64b089a18876424a4b7c5f3107219124b3c7e325c6354c7c849618c5607f48308f9112c2424c2f98db7020620e49718f4e92c307f49c2909b0d12428a4afccef12af1a1484b442f885e48bc94c852a812f01cc22c809692a304540fb92611061210630c81c1022a114443688412102016c80286c11f9e25360c086b18a3a4232210c6f720c50016241864d0c32110c2f883e109461084ad893691b1e0fe43f98005007a40a43588fcf27da427a210c4a30fce48e421046fb8df642324a2c6fb20c51ee6230846720e63b4424185f70066017c08a87b889df160c0a284ee8c07180c300871c928701149d74103842a040a3f0c38b0fc124f62be83a70b3e150449dc5af0f0a208c3bd893b07161c8a49dc175230124de7ef81731e1518d62c98634911f160c447493380ba4c42418c05d1061224e021938e89b716ac26d46958b16224a336c46710a90dfe21d86948583165433641d1858207420d4c5a503510dc61b8837e923f00046c84919800231ca127c38f049d1bfe19786fe92270ef4a9248fd86de55da07ec33301f9199e01b8dca85930004164437f86fe199a354c3b71a0d0ac615886a891ef09ac3ec47238e4616ba0dbc1b7237122b62a082f4911b16246d14345804223f446b84970516223447b802111fa235c283838b115a07041a2890d922653fa46fc1c10386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c3588f90800b0f7484f803b00b2424c6c38d891aae07e484d800521021174107400580b2424c017800520e500ee851803b1da200bc8398059212600cc02991db18e212147a79369212e018c24095d30be2040c84d86190c8a20fc94f88531f2202a407a90290096033a07ad201005e41cc02c90930be2073c35d909f0e2e03d2031c05900c6424a081c02f20e600ec768803300a6476c02c909326d21a1c84b4063843632d48144053a0a620ec3ad802f20e600ec768803300b2424c2f8822126261d2c84d8f9127fa36dc840403b805e41cc02c90930be200ec840805300c620ec6db4063805e41cc031903f00e24c0c7e7805300b2424c2f891db240235ec84f810320c60f7430690288207016484992272052011430881d681eb476c6c78cad09021374954405380b2424c02980a1a0520854829405380c6014a04cc059212600bc8398041008601147a78fcf20521394465403b80c600ea034c2af2955018e02c909300c608248294063a0a6018c84080592126187c01790730be236dc41c8db312ce3d3a031c42f20520164849861f005e41cc0318db31e9d018e02c9093005e41cc04c811920a636bc7c8405980b240fc0fd80691da24e2c840806300b240fc017907301424f441ee8fcf213e35ec072c8510fcd028683180691da24e2c840806300b240fc85186892136414c25182051095018e21880632052181c05095af2101028601789a080d3016481f802f20e601a421b84492102423482981f72052181c9dc407f8f9225ea034c07f00d2418c031902927a21bda03fc059207e07ec03f900500d2418c9e881731f9d01fe8468059207e1474840807f00c640a43039053040e20c484d862d0d0a192c3dc909680ff016481f81fb0f3e4a7c3cd91db00b240fc0349063005e41cc9e88fcf1af6427c3b78f4f1266414a034c059207e0284034879f0fee01fa050c02f088a41ca034c059207e01a43f3923900ff06148468179200a1474935908080d3018c8148059207e082c02e802f20e600cc03f90810142401428e908d1b02427c05685c10bee07a40349096815b00bc83983fd1b2e120c2428fcf212e57647a740a180b240fc105802f20e600cc9d088270c4a255c1fe407f80c640a402c903f0416017401790730066361c6c4881d1b164b14802825505de01fc3fc8761030a05fc047908d1f9e0404027812b0f2e427c2fd92d109ba054416782dd01423e440849052814301d405680f480ff0164935903e80d3016481f8685277e414a031c1ab00b3018c76880591f9e05fc0b9906325864012031c02f20e601647e7803d273640a4031806920a63e447a7802f20e6121412281cd023e1d9c3f58d9b25321104846406980c63d3c9cd902900e2219c829909b048a00bc83981130ebe01fa031c04100c601a203fd2fb210101a6802807100b23f3c0bb854b2119018e020802f20e64e6c814807100b23f3c9619063281a42042198041005e41cc04d846720a6423410882ba80b300bc839805927a240a42ff803f258640140318ed10cda01c40218855211a10c422f8095210201a403f8f91094a108c3f991db07fe14b426e92e7213d01fe080802f20e6219c08c909b1e9e128c6e34063805e41cc02c93d1205217fc01f92c3200a016c22280631f22414c1098667022a023c7a7875b015201243f24063805e41cc22292c3200a016c04180d30216414c09082131982091c84b8a05094e257a02fc48326ce4e0202cc02f20e6418c02c8ed100be018c3f4844504320484500406380be0164768906320a60864433909b005e41cc0198445022a21b442b405f80b23b44831805f2102116c09d405f80b23b4402f9063043201fc433806320a6426c8148623106901fe83180591da208642188f911da2017c017907300661fa425287f1011d01660e08071008653ac12a80592b5604ac449843108be00a408080e9210202847c88065094a4bdc211405980e253ac12a863326f60ef49cd90290086418c0e0802f20e6401419082af0052028402c843108be4204034807f1f2202a48298f4f0422072a03fc4a508461fd43b680e520a501663368857083e14aa017c07f1da200bc849805925e240fa02cc76920a500be111902900b210c410690810c3a00bc14d883924724dfc1bf90051f2210bc81f81c10d82414c0818f4e8537088c814820d210219548294223805e088c84f850505c2053a111c05900fe3b44231820e841b01fc7688cb108b20164849413b830a423203fc02f00fe424c960908d027640a49e8820c84330874829420d830a418a09dc1ab005e01fc84992c1211a061483192c3041901fe111813b207e01fc02c8641010600bc237821909fa4f948144223827640fc02c802f080a086481484551cae01ec2ae9062843304ec81f807f21020a74829413b827607ee2179028827704ec02c802f05ae07ec201814e83f700bc66893e50432427a09dd053005e088c09d807f80fe07ea111d063207e0af481493ed053504ee831813b08aa01ec2ae413ba102418c183909b0c3a088c814803110ce04ec7c8445583f600bc3098e5720c611542aec17920091156017805108aa4afc846445581060164320853108dd0c1e11086fb00be00bc27e8dbb109217b47a78e1b212d07ee02c830708aa423431f81c1005e01440c2817b20c64014095949b062a) (ReplayFast.packedGroup 6 0xea4298838d053e0d1c1e487db232a486448743438a62041c17d8545132d0c1e1c583390a06368a169c7d929dd0af61f383e50ff61de4a08425785f62762083c2bd020e230408383070b52041436b89cf138e14ec14f410785a60d0c08385a912820c1c1f183e5075216841a2893f256e19ec4408883110e1f2c3a88755095a034c43e9315077e055c4b886e106660c0c182835904ae0f1a1a2c5a1020e16a44a094cb0b12083c43f92b7286624921a1c2d3057a234c2d08307057a0f9c1f285890fa621dc67c92931191041e2a48343057a041ca3688d2820f15241a182bd068a152408383070a920d0c1b68923137d0db605e858712d50d164448107114d0bee1f083e70b0605044bf94108417100c10586ab05f61fb4329892d24410d0e18383430b123d9c1f383e505ba1f643fd85a1138d0d0e2c48307063b0d1c1d4838d113617844584307860e1cdc47d4311a56e1684a1d430d8b12160c4ec4307857a22e4183810513090c1e15e88b90b521b5c4be81410b060f841f3853b2886490427642f78d561c4c32982fa85df14c4172c58907c20f9ca2186b709d50b8e2c6803a85c345fc01242dd868e009a15ec2bd05a71524a3642b787ce0f9415b42bd91f60af4169873713090b4e15e85a70a920d1c1da885f004e22cc4ec42bd8b4a0af2167c3e707ca1fec3ec834705970e34a7f42bd8a920f9c1f285890ff61f443bc878727be3a1c1f083e302ee05cc834907708b23b2215dc3472a790ade99581a485431cdc2de429f87c20f9c35b858109d633e214ec53107c20f9c0a084ec85370e6c934428189e2154427941eb85fe07aa111cd091639087e06a8a6c84370d2437e4219a31e21ec468420f87ca0f9c3e8420da8320652105c59123f2469409b8877249a4d0a100c53528aa0b8c43b85530fae0f3a052c38d1bce4cda050c0a1014907ee02494f5029907de1d4838d0e4a15ec1e486f30df25104abc419b86be090c11e8f9d033507a6a5c8ca8839b3c1c10590ea839725d45f241c5827e05045f141c382324ef2009c0130d81055600981548383004c3db4015802600520dfc013294106ae009875c82a3004c352413b80261d32096c0130d65042600985c68207004c27f40e580261322033c0130989017e00984888097004c223402980260c72012c01305ed008600980288037019c96440138026006c4d2813b01ca006c2ed868b037e174c32584310d12040480d8151209a413c232845f208a017c823401b80360084081401b8356070400981bf03fe03942ed85d300360094325812d0d122bb494b83b9078204240b883ef009506ae0e08013037e07fc07285db0bca1a240969297077a1b9a096c01313160084096405f8946017a096c12d124e004c142834482a3004c0e081bf203640b41008ec0827706fc00981c1246d04b60098291068904ae2ca94e88217318c10382131f2903960108013038206fc072810b0256081410890b08257004c0e081bf218e07f4877410b81ca040e009834505220a4c1428891124e141c45b8353077a237a072c0130bb6174c0e081c3037e0394081835506a60b4c7048e0b0f564fd418682cb0c96119c22f83110a5504260098343066a2562081c2e5002503967ee8013038206fc9fa87ab21d642fc2ed85d30c964bbc218846708be4444890911901ca20ba07ac3b3234101661c583c90fb61deca7040138026264c445401380422384081850711b60e941c5801311e6235c07a822b23aa1f643ed87cf0ef601642be858311de4a4c4754059837e008408180f52036415446b81c5033606644e88137056e1c6c38b82eb11b9004e01088e1020606fc3868589002623bc46b80f523aa406c02c87db049633ca082c5a92509040e08188ab03820e2c0828345050e236c48688df077a0db2082c8ab07160e9c0e083cb0fb2463c43d879911b60fac47341038042238207ac8d711c2125c143888b0a0e236a065c281019643f41008f2a8197086c1018ef2815b23b43ec40a593c23d22050c9e118750266368902a80c71b8400240598af6230a029c4d30a8a14a2025c1c1037e389c3378b08807b1444aa6403b8a924a42017c06101461d0a002c059212600bc839844320a6012c0028ed1005e41cc019803d107e4a7c01d805908da11c408a8052807b00f484b804b00b2424c01790732626114a01ec03d211a012c02c9093005e41cc0028ed1006617c4322861d2102578408a87ef0ec2014e047805b0a3a401201ec059005e001401d853108e100168298005207e07dc814804500b2424c30f804b005e41cc6d98daf1e9e3e4408c9282800b414c025803b00b2424c0179073000a1874840845d211a026401e90970906242481481d70c22041201ec0592126001430c8452800b0014025803b005e41cc02c90930be219149d48839090248e46d98f4f007a1174840837f01963e4201ec02f20e6012c02c9093000a17c43228db31e9e20ec8ed883d0f6a4804829803b211a11a437a8d97213e3f3c0569029039e0a849c482b51f220434020932f025a144450183bd04aa0c841fd829e800b0164849802f20e600e401e803f1e9e3f3c81493ed196a427c84b80050841012e029804b1da1014e02c84952125012e02c90930142012caa7909680970164849802f20e6414c1108209042a087c768903f2052418c0028f4f014a)) (q (ReplayFast.packedGroup 6 0x44c82a46fb83224892100c141027e28e20fac081040207d42e5841c8def02bc23f46d182de059c01046c1869e4192359c33716251ac62ac939c8d4b0aac19346a38dca1b8c5a3466f821a3802328c651299a2c62100c081285211b20a1c1430401199e14c85728cbf520c5fe4655a9063062327c5ab078246640d881650259191625c84bf184d18962998abc8c4712c4526461f80f20082133c67b04ce4ada30ec30f0bb6042413d461b82121a3a16ac2ab03e20b5230cc339027e4bfa308c3470c1f3904a08405986760162306c2af064d17fe3d38387074a08aca3e9512830f33940c345fb854a0cbc74141078bea041a2f8c6770ce6041e08392e88bd315742dc45e78b521b5a2f2c331120917862d091bc8bb71c2490745d5852a39c448840ad815a37ba2e9c65f020f211c2e0402f820e00ba005c1070015171e08387488b87041c39d45c1820e202a2dcc107101d1616083880c8b07041c39e455d820e1d1a277c53b09dd15561d6815f02824b322a8c1131e71152e33891bc84af095c9ef45378b3a141a17bc2f70e2114b608383971042208c43d9195233a34c4ac687130d2e18842fa8657109d14a62a08d188a0f1504a6243e786960f9a282c8210c1113fe135882089e714ec35b9423288513c6a5281f300f64d22276c13f294513ae9b2921e8993163468144c58cf646f224bc3470e4512561d48389256e0a1c8c24489a88a475c1e744558736114e155834b2add111e3ec882110de0f242f486f9116910861d382872322487217ec3b5231e21ec17e87ce87cf0e6c1558d2f059d0f961c6943123064ce21bfc5890ef221bc4ea8c9686db5454a8b42ef8e6e4152167c78710fe34c474382bd8db2055c1f6401d876e0d2c00e4107820e16742be83e707ca15049bc413b873a04ea107c6490d25041e083820f13a60bbc167420f820e083c4c083e707ca0af44ef8589068e0db421042bd820e083c4c082dd088e153c083837f13720af4107898107521f643ee887b0eee521c2298953027e0ce402c80b30cd63e5c4e5899d0dc24d6495b89691146239449c4453820e0dfc1f189b8888f041c1bf89b9041e26041d48ae112a60f8e3358e3086ff161c08383e707ca0dfc1b687d886ff041c10782dd13010af608389cb119a1694107898107160d1c16e91bd0fb2463c15e42cf820e083c4c0838b07ce0f942c1936327d5083e1f1810707ce0f944e585a1059e26e42c384470aaa1de43c6820f119a4d546d1837e859f041c4e585a107c60f9c1f282cf026e04fc4a9839b0d8e277c2c484470aaa083c3bc878d119a33c465493550166034c4b4834b055651bc08e42cf820e272c2d082cf0d8e277a167c3e707ca0b3a1f1c10711460f8c2c4858713be1b1c4dc43e3820e0f941f383e30ff61de4a5f891487c7041c177420f820e0f8c1f28cf704c6034c4e589390b4219ec1074447820e0f9c1f2836c886f0e9caad442f89b23a2a210c3990b12041c3bc87d910de54e41ab8713049224521ffc6eb0e210f8609f834123550b961dd85ab05ca33da1ecc339074e2b8a0dac5ab020606d21e3c9550b5d0dfe4b4941d12a50db63fd82ef8b42272a172c0130361083e10787ff09590ade07580e7004105a607581688543077c182429f82860ffa14ec67b0e5d095e09b82e6820f041c1f083e30542151412b829f09020adc2fe94cb0a3a147c14e8963121e1b8405f915127d23dca14ec2a1053e161c29883e107ce0a740a084ed10220f9c1f287fb0b420b944e742b785de05041778257053e161c1508545119204fc4a785a5076a0adc0af941d12c50bbe12b829f0b0e0a842a283e707ca0bbc46485a5076a1fec15b877902be565c9ef819912c6253c4ec8385076e0d2c39a83d885df0a7c2c382a10a620f841f384ed10220a7417782e511a50a7614e830d8b4e163c2dd42ef853e161c1f3830c853f0a842a285310b4e0f841f383e505de1e4c4d98583028213b4408829f13550c361f2837e85df1cdc12b429d8542151412b8735061a14c41f383e505ca0a7440887fb0b42273a14ec583053a0a8212bc257054215144be834305de26121a1c5a725090c768ce82bd894e32a2150c2a104ae169c1fd89850b6e095c08389730b160af44be42fb88f20092167d3df0b124d8a15ec53705c90a7e2d087fa84af169c14f858d057a16dc2d3829f0b1a14c42a2836d0b761cc41678256857b532c2d382bd0a62151417d82dd12c6271c59e87d8857b51fc14fc343057a169c1e383fb137e0a7c2c4831d13650ffe35d8280853f14dc14f43c78a620af42a283c686870d0c08382bd131a169ca3f43efa32a1dec9ef85e123490f76398881880a7169c02943c785f626ca167c5a50b120b3a1a2c4190d290af694982bc862318ec17642bd868a041c15e85a907de0c441fd83dc86230af42d48345078e0fec4ec8585097a2274a178935138e0f9c1f2831087f7163c1fd43c7857a0fbc08283c687df14ec1ff42bd87de0af41ffc1070a86265a15ec107057a14dc45d42bd8afe0af21f7c3ef119216941f383e50b0e1fec3bc8d47121d0fbe14f857f068a0fba1fdc7310b710fbea3688d3057b169415e43dd93460a7c4cb43c7853e095a1bfc5a50ff50d162a2834486db0bec4644345868a0f841b6873120e90db62c78481020e105479b860f0e621c721a2c53104ae) (ReplayFast.packedGroup 6 0x396072826a8277174455c4113815604ec1318112827707d425880c9043215f429684be822712c42be80cd019204ec0898f5083eb12c469a80c9043216740fa857d0a5b0ed42a0876d094e5302258c59d015603242be84b104c604ec25c850716fd12c639980ab019212c42be84bf0ca214b44958c128a5b0ed412a854112561db4304852d298119464958b628a5b256c253852c897f21a455644b1a83a16740fa87330afa095412cc3b50a821db4a6084a7096104ee12c813a8963314c56689a716fe15ec296860883eb34cc55040c98ba219440648747097e12c423e948503e91d1e25f84b114311b8e19b838f054a52ca328c0c90b5625040554579829e3cea217c3bd24d1032621780c910461dec25884bf0fe513fe3408746885f15e439e41cd8b861d620d5c0e901da0082064c1cd019206ac0e6859f0af2267c411877b0a8224acac183470b3e15e4ace85af104620ac3bd8755004e560a0d5c1cd035603262bc859d019210bc1a39554885f1dec411899e819315042ce85790b5e208c3bd80c92aa906ae05581ab0b3e15e427f899e835719440e685410156167c2bc85ad0b5e2084072c35510f6463c1de91f71d0e34c43cc823302ae1b6413781f1009610bc07281ab1c6215642ab86b10a9a555c2974651839a15042bc87eb0fd1188ea668ab08a53167c69941cd839a14a42bc859d0ca2208c3bd8d470c462a342a08733299a34d453f46239b46351c53e45298b3e14a48c78623243e15e44cf88230ef6351c2588b648a53167c2bc85288c4702ac2cf826b069615e44cf857910461dec6d18d470c4519462bc899e839b15042bc8c6d2842188ca0e84b1039a2a1a311c4b116ad14e68fb946a8977534c22ac11f19920482132c3ab03be09921fbc08d1da90fb69039482866b351c05f8ea0857b1e04a5f42b1866a0a82130c3b32a4d096e1e788010bb104ee50b854114c216742d78d33104628d43bd8d6f027509662a0859d2ad250842d78455146904ee2ec8a5c815702ac1fb813b04b22ee45df9485152a1ccc2cd892b174634d46998b9684b304ec05583f704b25214a6587b7182509661d982590e661f9c10cc59d159a24ac10c8c0e84b3314c1f58ad2843334d46998be8827702ac1fb82191772166c2bd870d0a8216bca66882110462e8c8c7887b232a04ec7438d31295a055c36c83ed172d0866055821929960ecc2bd825910d2303a10cc3f701560ecc2bd8219159a096633d876c84330ecc2bd83eb0a8224ac30495810f0a303c41186d902ae46541f694ad17d107d65338623072e22b2055c1f5015612c410c8bc483eb02ac1fb84b10af208640fa94cb10d230620fac59d15b2150469981f52ab2560415e8bf0843315042ce85790fca16ba0fad59d18310736ace8b6482774654a65941d0dc502ae2a083f70e6602ac2bc84bb09620734a4287330af216b42ce83b30b5e485c41088230ce21dec34786910cc207d42a6813b0c66098406994c11a8e2a0a0fad12104322b120e6c59d299a2e8469a8d33172905561588524815712fc2588579015615042ce85af10461dec3f940ab87ee12c4a4287330b3a0e7405585931032151c8ee8661027610ac32386910ce205542958157252a34cc55140ab87ee15e425887330b3a0e742a085af10461dec29c83b32b02485c36c86710d221a3c32386530cc203940ea84d904b2119c12d81cd076e176c6fc80ab023907362a085ad0ca207d41a881cc84b7012c7454259a242096c12c8faf2b2a43ea3f9cd47143119160668e3c8a73351c5a4429f8a720a7a23ec64508f913be35d84ee8217042c5dd43e187220f8214dc3b70535070e03681c28ebf1d7c7c447f1871622c23f7c3a712351fb61ca88d4892f15ec24b47eb874e167c49d4497871a150424b43f78ba20fda3f4c4b118662aec30487e587322404411474d8b3615043a643f78fca0fdc6138ab907d62eaa1fbc4b10b3a15e42a085af10461dec1fb47e58fca2eac1d98c270fcf19ec3b747e5896215e43d5d4cb0f550a7e1f9829e87ef351c5b643f587ee0fd42f447e3874a0a1c8ea47d7a9962e7a3e9c10303611ee61c488e88f5721a45fe462394b6196c50c447d8c46292a11ac47d046910362068614821f043c76147698cf628da3b3c7ab09a908166a6916e839b073488490ef040e3c3a0e6c1cd043a08120faca032676529470681f30a9a003403d81f48c53011c20e40958ece1da404a41eb8c5207aa373c6e70a551ede2be88688cdf18ac21445518cde15447d347b58d762b723d5d51f246d1e9ea8f81fe8f3f155c957479d80e202523cbc3bb29960d441ea47958b9e472a3c6d4cd17491dbe2be876d8a82485a373c4d90dcd1da602380430a111d9e037807328c91b8e54d94ad151d088e26c8222856349dc293406982ce01a2111c6e30561080e11190b721c6080c88d4761803e0044a8581b48ebf421481a820920911d76023957e8ad74a347538ec303063b22159c56d056513a6452908b09d241a2102c2051ded0ace2b582b307051d6e6f98b208e9b16bc47688208e970f3c4008d288e9311a4023846e8e8f191c34847438ab2375a39ec5411a391ceea418c148b2b16540d547238ef6208c1e7471da9ba1c6e3bd844b8fb653ba21fd279162e4be221ac43f089610d46a7444ba0f2112c763443fa0ce41ac21f8ec48227))) (q (q (ReplayFast.packedGroup 6 0x2afc2ec8779231e03946548c3101c62eba106d4cb00c21b1c01f83a90cd638c41a382dd10be1f6456d918f01ca32a45e380e318b507a6332859480c300fc03081e91ade52143998b8d151634d45b3814102be0eb429d833723da21ca0f4c06116e207a45b386e107520b743ec887b261507a60308b71007e0ea41a38b83073e0aac0f4858710be226c5c681371c4a164c36584d300d2143c17580e701d648220f4c06116e20ea41a38b8315160b7446381e90fb102161d4886a80c300fc12787331a6a52146b7839500c2315460d8adb0b0e02fcaa3935480c300fc12787330a760e546b794851a6a203c3bc877f231e21ec3d48061066e0ebc370935513062b4405f8085077229e456b952f0b4213fc39786710d1e3914329822904a2084c1294085875e21ec127948515320a7456b4061807e093c6b78733101e1de48c7853b072a521469a839f056a25945598c11076a32a474380d300c2056414f86db041a2e9c1dc93610652260c58d8c170106021406e855d055204743e7958504520682106d18f04190a7e01f87331a6a521455983b5069e305a14ec5a10539093e14f803f06ba30ac0c7870707a230041d786e10b560e541e3824f026e050461a85931c62134c31a86610ae61bdc08f43c78ef221eca13872a853f0f447d1838907520f243ec887b053e1b84a4385a1078d0f46a65835c878f34e462843c5884a04821aec35d078a513460043c586ba30ac55f8d470ef20f140728bae878b0d7455f8c2b1a8e1de48c7921d18610d761ae803f07520e241cf8707078a50041e487f50fb61dec3ab82912086359c217823104de11521e2c7f917790d7601f83a907120ad4386822b050e0d7426e88191c62194c343868b0fc61c5c827904b0fb21f6c33c86750bde1f3c5da86990b06217435f435d8fc61f6c3bd880e869f16946a38779231e21ec65484a70e5d0cd61e391fa860703a4a6942d3872a0cd2130d0eb295e44b211ccce5004d073638d92dc83131bec0e0403f8312521401f8a8b039a2d9c67d8b5a807f00fc0c486c7073a1ccca4282390b261c843558261154e512c5f5426187c21efc3e2918f079a4d546a38ad084731b1ca428239154e2fcc1ca880c8473203c3bc877d231e1f0c9aa83e10d762b6a01fc189039a00fa106d21d182d00fe5e886c718225214559839d0e6604fc6a3877d0f8600fc2c987210d56528c58d403f9a8e1df440a87c30ef2463c4088bd1071e25940808c1b0a7a3a0c0a284ef02ba05641ae8553007e069c06e8c16831307340c48b7116ce0e8c5ad94ef0dc21f641e88ae0831307340c48bdb17a20b7437087d910f6521c2d08bee831306240e68c01047208341318bae841b1b841d7813f054a0cb41c7822b04c21f3c3e487790f7e0c0c12783e102ae30ac35585ab03620d941784189847207341a782d3078a0ce409f820d01de0f041d4829f29de1f7403381ad0eee302c0ab8543031108361c7820c85a70ce40a7813f05a60e8c1528fd70476112a169cc1b1d060514414423b871e1f04a4e8762847307347d1834f250e07347d1834f208608e411d866b20be09241238f472516407211dce53071e0a7c15287cf05a508e611d823d04723d1c82f8ce320390a7e69c8c10841b2e9c4388c16839b1aa4106403f827e1aec29d931b053e0b1c4c1803f03990836405820d104e0ea45ad838706720d543f988e51515209e10688e506aa50041c483a90fe6209a405cb7117b62c9419e8355101520be14882871601209e53c880b154d076e05981db13a11fd61d4838b121a2a2c69c8ad08fd3092479d420daa4608323f3c1c105851ee61df8169035a209c08f424f8fce161c0ce420d841a2ebca65882e841b532c1d4838b049e2e6c54c94ef027e1f6410681e9a31e07a2127c24f0fea2a9a127c38b0fd21ee414387d90fb6463c12780b3092a2b5c8568ca8905f2afc1f58c3083b7076c24d411ba5164e3408d4829961e0a9458d447d8456168423e482782c607023f4c7e91515051635d814525ba474ca51481da20a505c859481186822f42407c5d91a8e31523abcd47166d1c5e828871720990d661ac8756901b057c19b853c878b0cc4152823f07520e2416e80590fb208ec3e7423f87460e241e287db027e0a9411f480b827e07244058fc28bff072453c42c389361274208847b0041093e3bd85ff032908fe3e0877b032a0b0c162824b047e093a405d41b20391ffe37594a28ff30d1c69c47f7a5ea0c9a3fac3eb17dd1fce47b83c88fd7072458d47e987d62e223f3c0bf16e106ee0dd81bd0f9d1f962c787350b75002e3a2800a84bb09743ec47d3826e511a3c0c5ab0fa51d6679b92130d251d1e319827c8e7b0ea4aaf465187522412296d3e329dd12fe6f19486896346bc163447d872249d20c3c6e1030d111e8fd82ed2a6510be1aa842f06a50ffe1d492ce878f18dc8fa827c85fb055c02942f98a820f1a12cc0492b210866118845483ef021c7ae41cd839a023a0fac7450b09066e1d4813b071a0be417e819b192d04ee3ec837f23a9044e1c683a90b3a1c940fb84470fb621ec8ca83ff2af102ae2e8811308fa02ac0648113027603bc712857d0b3a267c41587550a8253340fa413b8b3a16b405580c90226095409d8259043215f439e4259827615f412c4219904220ac8c78755243e03940fac2dd17f5) (ReplayFast.packedGroup 6 0x291212bc59d04b619541c583a909461282025c2b5003a16ac1e0919901e2205ca65864f0a8202ac1cf82f1056a007436486c30212199402586170d5616b41f1866b0e1a0044240825504ae421c844864d05f61974421884d0cfa12e425a84a320ee10ac524833314810bee2fb85f920d248248104257a7f2153206fc4d31cfd036e4db8eb88103146c04040c99502176455e401d803a1204064401d82de036c12b80ab0d8e15041d8859f05f615eca6085af2b3a038c4108823232a00744ae80df234a349cac086970cea19e408342fb8afa0ec42cf94c10b5e56740718821003a306206fc39701bd095e06d816f016e095a143d41d1569095e2a080ab0d8e15f414382570766560469386df0db619d408342578b3a16bc41191950ef6208443d958d0d56533495b8257155d0a1e3a68ad881b7036c0554129a3d2055206fc22b0762167c2d78785299a340490b82f510421b7c36d86750cb21f3c2c281290e89036e06d893d050d036e143816f05f605bc2a0857d0762167ca6085af0f0a036c06f80e31042208c0ac8c3312f22db443d877b232a33c49ef8c971a62563401a85f50cae1b7c36d85e885f70ec42cf83e305f615dc29987b32982208c071877b0bb22db217dc3eb185d0a1e0b780b7050d0b863f192b7150d0a1e17d82e10a820a1a1f0c12312c2047a143c3a508960a1c1f0444b951a112c54342fb85c22b047b38abd087e0bec55b4453823e516409142fb896a2aea170c5d10cd638c455e86250aee349c33d8aba84b72dcc12d8c36859b1abc26786dd054e1a7a161c13725c90a6e36380aa82df05bc05b8a8f053602ac3638b9d0c12208c3bd8821231e15042bd859f123a0ed43b68d011d0e32a436d815d02b22e6406e84a926f21d2c9ef84d1027a171a14dc16f016e2a3c49e8b92846f060c0be92cc82df02dc0b7854101561b1c2be82370b3e56742d788211046463c43d877b232a00745d4892119523a1c8ce8d3119e24f7c8d28c97014605740ac864d0db61b7c01a86b50bd108de2be854107362a6c2ce88690b5e114c548416f816e17442d68a930156150411b8bb10af61824ace8823173e1dec8ca944319e2325c8d293df175a02cc32986ab026e16447cb920d093e48a40348479081e0b0c351816f26ea535c21682fa846f02ac3358e3115262eb411b859f0e4508de5a185d91759080e1cf83de837b017c17040b7816e06f414d948504062e742bd886929962e42101c0ab290a507410187b71751080ea0e83bb09e20e6c1ed83d5031e16b42d58cf703624f2c073816502060704091820d2606011402380030a82126c331868b046e0e0c16693410a9a080c2588afe853702dc2e8857d0a8253343eb41bd816e06f414d80b7092e288214dc0ab0d8e063c2d5829b145a14dc5a7429b8af6157421f854100063844730829b0b0612e43c6458390d2288a2aec55d097212c4514455d89622f020dec0b70ba215042ce8a25298a2d0a05bc583037a52141dd80b70b5602aca658cf703624f2c0738165020607040918e0d008e1e5c1a885ef09360e142be86530d1615742ff8b0a8bdf02ac1dd83db070a52142d58cf703624f2c07381650206070409180470936194c2be85ef0bff4adc33d887f110646543d6871316ba2f4c1328b108bdf2c2c9eb8bce837b02dc2e881bd17ad174e25c8bd68b0702dc2c1857d07661da43b645838b3a12e42c145c1a98a2d722c1c50716ad15760ff938d270511de23b8c328a1f2d7c2ec8bfe8047008c1e744779ece30ba217c1c10245109e19b9480816f06f405b42bd8b223e6c2018f970ad21f4c28740b78ba202dc2ce857d290a15042d7882110f6532c32f40b78156174405b857d0f5502de05b859d0afa0eeca0e84f1057a15042d78821104621ec3bd86551a521cea15ec3b30afa21a43b686710932306407580e7073216442a082f50ca61e0400887e6849b21a45b240b7816e06f633d83b30edd02de05585d10b3a02dc3638a4d0a8253145b640b7890202dc21781bd14ce14d429f8a63087e29520dec22b072a0ecc2ce857d299202ec14482bd0ef21dfc3f681bd10f61ea43958427049a188434e86750bf2160c421865d0dd647fa217cb8b0a6a14fc2ae8b86816f0ecc2ce857d242e56042d786750cf2208c3bd9195085e22645338a1907320bd43a58cf127be1c4432c80b702721a5c2c285c10f7611dc9bc442f8b3a15f42d78823232a1deca62842f07321c4434b81078b3a15f42d78823232a485c1cc82f50e222ed4083455d887e2dda2a9c5f50ba513be29f85ae896316743a543ed90f604ea199c33307d912862be859d242e46f421381832b0d049e09387ce892f12e45cc43e18b3a0f82225c59b092d10bea648b8a87c315f43f043ab854a0eaca8984a087a30ec4a3443c7903a42cc320938d282a4e0a17dc49b241a103c17d43ad811a3af21aec2a91e250d3e1b3935085531104226844f1e290a7e8438ecd03023f2a14ecfc91f6205ec753425380a21062128ca8b0bfe2a9a127c00f19450836049809100410396006814a80c30e1c258943e807f00fc03086c70cd638c40728b71010a2e32072c03f073e018417886ab0cd638c436380e51f46494c01f80610cd61b1c0728fa31c620e241d4885f0792306c3ec86e110f6521c2d08c5a81cb532c03086c7007e19ac718820d186a)) (q (ReplayFast.packedGroup 6 0x74131857d025a044c70b80550b3a04b43a58399003a02ac2be810104aa2a745eb8bd9055a10fc0cc8cf117aa04f409c853f005e3462096c5d10156385c2be8481153a2f5c33582ad16a2076cac440b7872e0ed42ce85410c121db42448d010f0a530417a88210cee19cc36d8159095219642dc87bd0ff501562ce80550a0e04b42ce874b0156015470b8b59087e13045a94055825a0e64386857d0b3a385c00e8255141e02ac3a58a39087e28cc29f85af05ea208441186530ef646541788055234a02cc01a813702721aac434849f005e28bc20884cf016e3892096c59d025a385c0a1829b0a8217020a1c12d1c2e0a6c51e412d8ba204b470b82b8825b385c2e88a30805f21ec8c783b519523a1c8ce8d31037600ba014c02926e9049e97c94e724f102de034812c803b167400e405786824d6200ec01d1a6602da00ec01d1c2e05ba00ec127003a02ac0a1805705c210fc12f42e185f2015e093801d00ae2aa414d85d11539015e09380570e3a0b8202bc12701561b1c02b8ad885c32aec02bc05729b9097e54f84b51545050e2ce8127003a097c0a1874b1549050e0a1888d0ef221ec95b8ad484bf0ecc2ce8127003a02ac2be825f15522a9429a83cf242e19ec36382e084bf0ecc2ce94dd15c21dec41183cf157a1b1c56e4127824e14a40b741278b3e007405583b109a215ec1f583990e9613c4294843f17c214fc0b592170b5e5674ac094c102722084411825f024d13c61f5859f003a34cc5f644ef904213ba268c59f003a02ac1f584d11a662fc2268c93d0b3e1b1c6998bd6899f16742bd89e9015653743a5877b13e2208c21f85af0a7e27b217cc57b0b3a0be2170c82b0eaa208443d82e1157512e61a8809e896302f45b5432b86560e1c9c344a18776500a24bc6d5253912060058bdc81c303ac9a480dd80de0482017c02f0952038406e87fb0b8e1a6c268444b8e0a194ca9a442b8b9617341894407883e558a1f1c5910fcd0cce2a0944e81870e7406142fb82de2e6a00ec2b500390b661de861c85ab1ebc698416b8b3e05ac2d742618dc2077c14282608573002c2e942ad8ef20a1e8c7887b0639096e23f914684af02c416c4229a386510a107c8fd1c29041e27a849081d327f40c389fe81871ccc9b0404ba42e3404a6082b90f09002e0558541009603a43048821076a15ec68086db0dbe1b643c2815902ae208c90b94c1001616b438687390e4a24ac24082b5003a083c1568229077a1a940f8805f2132193408382b501860072114d1950ef62d7c0938cf10486325a107c4a708ed03a6025892b01d224f402541f5877a07bc35240e980960ed400580e907c615f4a609217094e30ca074c04b076a167c00582b5003a096c2be866b0b5e1e1490b8d011046055c33886d90ef6199428782d50b2903260f886a480970324005857b0b3a16bc411877b0e1a012c2d687250e722a041cb82f513aa4152064c00b009603241f185d1158103262ce857d0b5e208c3bd85d10191030e2bd859f0b5e208443d8d310db6208c8ca959d072e563417a86b50cae03a2005c541056a00741dc800b03ea030a093c621024d07d62cf857b0b5e208443d8d31233a18848c78e8702b247dc11483b510465674093c6db232a0e6464b91a5176a1f3c2fa864d03e903a643d918f076a47dc743919d1a6208a40ac8621176a07d43e740c38a82507400580c30af616742d7882110f6012c0059483155e10fc25a8aaa8187030c155834b0af60e6c2ce956f0b5d030e0258f67041d002ea0e80c30d8e15f4005854104ad002e15a801d0d8e15f41dc85410b3e56742d78c1912da2084411839523ee0ed43bd82290f0a53046808055024e1f3c0ae80dd0db604f400540c38d8e012c2be8541299a0a1a058c23101d211ec06180b085b30834090812301da070212bd59d16d109360e0849a841f15f4311416ba3d6208a0a3c43d22c503ce2ac947481e3070ca3840df89fe017c107861a80ab0e542be8198809702ac0b585ab056a007412680f101e6051c0258263078202740d880f101e6051c2c886c704c6040c06f84110a62015405982570b3a15f42d7880105e1095e26084b90e7e2dda02ac0f10736040c936814900aa479a0b5c04b056a00741cd9439056a007413185410afa532c0b584b904ae12d4ab84257856a0074025826301561b1c2be824d299605ac25c859b0a8216bc411877b05e202cc12b80f305b2193c20394c309364b6c345876685b30ad400e804b04c602ac363839b0afa532c0b584b90b3615042d788230ef60bc405988250eee16ac1e0864f036249b420381570a3a0ca424d868b05b10bc66789589143d0b66a86846c82d715042be816a84af15042be816b0b3612e4503874b141505ae0b58d1c828f151c97c80df028e0082126ccf7009506d6164902083431b9c293405585b201520b5c8230ef6208443d873b0aee1764126404b81560ad400e804b01de0f040d68e2502d605940e08257023a06d4022804306a621640d0425784624bf2025c5410b5a0ad400e80ab0096193c2d583c103621ce4847851d2106095c2c881490822151c8f390750d561b343628109213a1674178857b2b3216ba178c4330946311a12bc5ad0e7216ac1e081b1211e147484194cb0afa16742d7882110f6095c178874b0e750bc62be859d0972128c90b874b075e) (q (ReplayFast.packedGroup 6 0x5084256431f863e027a156c2ad1ebd0c7e1de926d06ce0c7c19082770e9a02c4090811f00821b423abc50f284214fa3a6c73724da0e74a0e83bd06ce0c7c13b811b0d121d343a8c76b2046430c80e474d8a1e14d463685068e9716542d78c6d0b591a561de87f6890b02ec05f8698868b12148be933d099501461a2869500a2465a1aec6d3029e0d7239fd25d1ff11cee369814f040249747f0472587520ecc26247238dc2198a146c1410b390a26144828c81830e2406083c884bb34dc1c6825c8ab7077c17d43a5874a156a017c5a5005d1c7680b8f2d02e63fd238dc71708763c9238bc147089a10e478f414788a2113c0a345618ab21582385ca7315ee0fac59046b3868e1aca155c2eb05560d4a27ec4fd01a11c1e949803b08350dc60a783708c57400c76681731f95186658f86111669177e89a84851edd156e1d38a70830b0614800429d853a156c0b981812001156e76481771d6900a601480248a13156c9a645018ab64cfa0c1c53b0305137e1c58618897f0ea425f44b98fb2134c2a28d48870324c425c4379809a048a0c1c33703050dae06a83598afa00fc2c841d58a8a251a0c1c6e1075e1adc21391e506b221820bfc5a70e6e1e4a0a5c13f298e1c1a06dce5524cd01de38c8eb502fe3ec2036c06d01b606140c18ea480db3adc80781811f6d00ae1be819106d6063c1dc83c300da04040d580ed06f250e4015800907aa0124026807702961f1c1a583150bbe178c13d855f0ada5354284854509bd052e0ea8c6b0dce34b203bcd1b18de05cc69f406d86d60ee41ea81d50ca6064428091cf001a01dc036957b03a6052c42d881f13ee27ec09f8ccd070114060c9818f069603dc0c781910f8e0dac03b806d18de1c542808d67040e358a280c18f0a66140429645df90b61c2c00685de89bf4ff412a8d671ac635cc315806b0d1226a426f8503096e1ec238ac737287115c600481d50ca615c2385c85b280a1c264c48c8d18ea082463c428d851a14d2383c2a5027e53ca34bc60901c61a5a126c05f04991bf6302860b0d251beea9f929c8df31194023841a8dcf111437340c9877a1b94064400b801620ba01fc00b007d087e005821e8397002c0e546f780162522375c00b12ed079e00581e68dcf002c65046dd8016540a36dc00b291d1b3600594008d97002c72946c9801638e2362c00b135d1b0e00588a08d7f002c52346bd801628aa35dc00b16991abe0058bca8987002c26146a38016316234fc00b14a11a6e0058c508d33002c52f44cb8016132a34bc00b174d19f60058bd08ccb002c60846638016302a330c00b1801197e0058c1c8cbb002c6244659801629a232ac00b15b518d60058c1a8c4b002c61a462380162f1a310c00b18c118760058ac88c37002c568460980162aca2ffc00b154d17be0058abe8ba7002c4f945d1801630e22e3c00b185517060058c228b5f002c5ad45ad80162faa2cfc00b147516760058bf28b37002c5ed459580162fda2c8c00b1439160e0058b668afb002c5c7457b80162a2a2bbc00b171115760058b828aaf002c5b8454180162e3229fc00b161d14de0058b008a6b002c5784533801629e2296c00b163514a60058b248a1f002c5a0450780162cda282c00b1411140e0058b2e898f002c26344ff8016317a278c00b18b513be0058c1689bf002c59d44db80162992268c00b14d9133e0058bbc898b002c5d744c180162b5a25ac00b17dd12b60058ade8913002c62644818016311221fc00b133510460058c3e880f002c52b43cf80162f921d8c00b16f50bf61da85a507de21fc3c381a59a62069436c82fc86e30d5437e85e31f850d7692e82011ff10bd60b98fd085e30ea435e418d801630e41788545186e06342ec8b72831b002c61c82f10a8a30dc17a8c2502821df43bb8b2706920632178c00b05ea309461c85a728fe0bc461642f580160bd401d8c3884ff0dc413f42f5801630e417a8ac10a92162c61b85570ab235243bc957527d50be6442878b11061d442d180e30cf60f4420384ac85eb002c61c942f0a92532c0058c3317624adc440874f1872163461684750b4215d443f87d10cf6300c370858b186e050429d842709be0bd499287951fd6456402885be85eb136c8ad92651fdd0bc62578c3285c31c24385802485730e2c2819410821f410c0878f4681ab002c06a42ad8e2a091c1248f548553438428891008537524495b425f8b4a376a128c251154a1adc55442518d721ed2102d0490dea412a0f7c1ef040a35348a486f322f107be355881b1a9a45c437c914a83b7002c51d89f30a5a291a0ccc00b1cd105be1ae82a908a211148aa416b80162dc4a8e8bda8287002c128412d801650f2089c00b16e24a8452840b7816e2cfc35c8b0c816f1adc35d8b108157002c8cf4055801628ac4f995ad14c9012e2d084c48047002c3f58b66803b30c4005c00b003a015413180ab1c2e008c05b843f04be007402a859d00461d2c1cc857d0202095402582ad033233c409e8139005e1412025c3b500aa02ac01180b7087e00741cc857d1c2e2f8429f886905ea05ac5e78653026e01a402581ef07c502de2ce80230e9615f470b8aa517da2d644a580b68047007402a80ab02261b1c2be81011c2e09545548b5d0b3e0e545f88023055a2fd40cc9589026e04f409c92f9005e13bc5f3411380aa) (ReplayFast.packedGroup 6 0x1df43e182c50d561c842c98578828b1b1c1ce803f0d7e1a642cf82a5065a04fc1c885872b2e1df43e182c50d561c842c885930dc6196202ac14b028e05140af80550b4a068c35f859f0dd613aa0d1d2cb00aa1b1c0cf8cfb0dc20becad684b4833f199425984ee80ab4b2c0cf80d50dd601520afc65f028a134406a81a8828b00fc32f81a9007e143c1cd865f02be50e435786e105621f343c58144828f068c01f8146835333ec2ca41a39256052c33086bf01aa19f419c86c08297067c0a581a31256198435f86cb01aa19f4a1f87d9231e496427741a3807e1ce40a5c733028f24ac32f414587a213fa06dcec101b63f020a1c3af02960d8c0ca413d827e02ec7e093351e8904d639b80dc81df1c5c0a3871b1e390376000802b87720e02000c02b1f320ca401580ef077252a4a1780010db203741c88143151a04f409f85750269050e35c814281bb03bc06e86b9065200ac00086d902871cdc2de853110c90376077941d0056074c1dc94a901ba072439b902a827b377c01541359a62046e8f5887e81df507408d802b285e03bc19483b929522aa41cc80010db2479455292930055046e00086d900560ee407783171b4e034c13c83690e2903be7cc802b81de00ac00086d9283a04f42ff8d3110fe465409a802b283a000436c80ef0bfe34c443f9195192e194c8d286ab28861674440874f0ef616241cc853f02360af41e786430a861c0a09ec0ef023600aca0e8393027a050c35c91b910ea1f0c09f82c6827b000436c8d3110fe46548dc802a81df00041dc80ef283e23d48f98b28826b16bc90c85ac82375074076c341069214fa015c03f0056143a034c91f03da081c48c402ba83a00fc2ca80010db20ee401583690afa072403484ff0b42233c18b825704f209ec25680d30ce20ed43d28ca880d300fca0e85950002505ca0d938d09aa0c6c18b833d0e3100ae01f941d0b2a00041dc83d5062e0c6409f88f5095a00aca0b938d09a900ae1dc83db0b2a0e4436c92370d1615f44e882d50329000603481a9007e0004a0e80ef095a001427f802b007e165409f850f0afa051431080ed2926506c9458fcb0fd23f02076c03f0a1e07247de80ed0392151c81082870f7e1ffa076c50f09124c0c1d64069a83a0ee4a5480692526053c0768bf50e6e5462076c13f0e6e3f4206ecb11027e4a4c369814f016e3f32034d29300d100ae07680dd060500061de811b026a00041ed836701a606a403480ef09ba507412a810100560c9c13b8ce9027900ae0778589283a0ef40ab8315005654b482a8251208207f4815413581da034c0d4806901de1374a0e83bd04aa04041bb826f064e055c01581350ca604f209ac16707c500ae386874b111a1d343bc85a5034500060d483d3023600ac034941d077a176c0fc8315061609ec1c186870d1204242b7800100063e6c204813483f306a41e9811b00560ef42ed8589073250740fc827b03e20c3c00182e10c921a34329866905b21c4a0fcc069023603b4a0e83bd04ee1a1c3448109064e074c15781ab07c6104c09ac2d92912185208dc1a90e1a01a410c869506120c0c2c48399283a0ef408d83db06d250dc33f81f9023e048405980c50382026c26b80df026a4dd409b86ab23c606720fcc2d9192e469432986ab26ea100409086930c924d6a08dd41d0352046c386806904321a5418481f106060ef41e9825b03f212ea16cc5890e1a21dc1e68da30e9507e61e9811b0d0e1a2408f812105b202cc02081f901360b8420486150d5648ac8d2425b8d2a16241cc83bd023e048405980c50382026c0c884d70806495c09a8137033a1e0c43c8c97234a0bdc32986ab0cda4dd430a84010d190866a0e83bd062a09e413e8369023650e434492370ead03be07782570f72086209ec58907321c4c91a8b3910de04fc09e8139005e17fa128c53f0a7214ca034c70d283a053c369806904a21b7418f825b0b390c7ea0e870d0dba1b4c0a781411ff1095e1de80ef26920c54594425180d25074128825684b704fc7fc42578e1a4282128c3bd00d20f6c1b4942f035250740a783990e1a0ca412892430b7a074c29886b904ae05044c18fc104263ef212bcb5920aa47dc1bf406983521cdca0e870d0dba469443a874f0da6053c194831f04b601a412b425b85b21c3439b941d0da61b746c2825a85b3064c015845484b750740d4873703a61c3419486d30dba469443a874f07a60c7c1de825b12260c3c1c182d904f60abc3248687081a06aa12dd41d03521cdc0e983210e1a165c19486d30dba469443a874f029e0c7c1de8377046208cc22a847f01a609bc193833f04b604cc1068af50dda14fa19fc0690a321b44290820d02460134235432187a6063c07789410aca11541188912863f053c2a683330e0a3fb42f186430389074e0e9928b008a048a181c1a9283a527c076869483530c7c9368369286e034c1de83670642055c1f4839d013e0c0c3b187370a1e12b42be85a5076a06a43c3878b0f82221419f8d31027e1ffc4394763813e1cdc18f926d06d20fa41de8367064250dc06983030ddb055c35c91b910de21d48c787c3035214cc276857a8607027c39b831f24da0da4a1b80d3077a0d9c190815707d20e74181941d0b2a17fc2d781a90f0e1e2c8ca8885234a325c90c8d310dda1b7432985ad284a0ab406286d08e9b))))) (q (q (q (ReplayFast.packedGroup 6 0x50bc5bc8bb7092a310a0d4c1a903460bf41d4834710d6265405141a98346169c1d4886b05ba12e462541a38346101c1d882950176085c0e541a58b4612020d1c03f091212042d081a307ca040a0d1d4cb007e122430e843f07861b34051419f866e1b84213949710c6153c409419d9ff23fec3748ff48333368c5a941958e6e50b20c3c92b020505c62d283b5231e21ec0d241618e6a50b20aecbdf25ba30f20accae50b91028e1c683a907921f6443d919d0b4a463c6ed87ef0fb646543bd93df192e469467885f50d5a00d411c815d02b2028c36f864d0bd1057e09f828c82974f74ac7413382ae060a098c347097d040e331813317f2040c55583a702623034949923b2a7a3022081cc0702662fe40988c0d0206198ca178ba1071a4a4c14d8c088267198c39b8133061a3032099c6630e6e50b4099410382062fe40a58c0d14821b1c60284b3180d052e1cc8a4102963014676878310f248645b0414b82962aac2c48a411a1e301c6f987870ef652fc5b0414b8cc616a4a3f854502673d9c60441038752052c0998103155504ce0998c0d0296198c2d483c3247654f4604815b8a8a51fa0a5c3c3148230141d4923b120904ce5b08a41052a415439886628263198c398858f291a198a081c5a50cc62d841c4813102063032098c731040619ac3478bcd0a95040e33183a905fa21ac604407b98423d9c612403d862a01ec01e92da81d714ec52740c187520302062c4192b66105a058c1c527be2f9a01ec03d25860c5403d81dd06524f6c31f863d0c7203bc05885ab02ca14942ac84d3020604c4905856101d60adc091803f018a52f2098c69102020eec2d5920b07a6158471a917704de051c15941038b5616dc33183af0b82217c32e40b182ae0ca40b881330a4a16642d3861d0cc6487c3c487cb0e460c1201ec31500f620b490880b1007a15942b385a70b564eac670929b026247bc192884506a20d4c01f801f0b960ee41cd8383281e09bcaa0953f08061152058c31500f620b4099817102960c5403d813302e2134c90885cb105a47649618749108a040c3ce80b10839052e131809c828f035401441458e9a17fa0a1c2fb28421aba096c67d036e13ba089c02901aa04b4089867c825b00a408980d5009612d4a19887f0ef6374c2d74113a842012a014c1130ba600a449586be805304b401481430b3e50842688591073a167c1b68504828704b40148d34825b044c2e986cd0d3e009c3ec918f10f60c7426d40298226174c0a1869f0d9a0e9c1c581450052167c0a186cd0226174c34f83a707160f243ec918f0e7216940c391bd1d0e1afc3388157019204b433581e88053050c089869f056a076c0a186cd0226174c34f83a7071600a40a2c6bd18fa136a014c3bd02861b3408985d30d3e0e9c1c583c90fb61dec96e865928ba13443ec890d23ee09ac18b81f106d208cc01482c10259050e0a281430b3d05160a2941d0d7d050e3998142828b044c49585d28227532c075c11301d6167c1dd8d07028713442c491cd0d7221d43e1859109da1412075d41d02860e6c936804b01d61afca18887f232a325c1cc85890e221aaca218659110e0ebc0a181450736063c0a382eb05460dec2c885ab09a61f5490c8241048608f434c95051ea5051e64b86530732162438886ab288619640a283bb031e0b24118859127e6486434c94df093d050e1dd86bd0766050c44088830f961eb41eb832906961afc375850503be0ac4a30815706c206b406984db0cf609b20a2c3d701d604dc1a582d705b61afc375804b0a0a0ebc39585890732515c43f86590ef646540ce8c970ca61644242824b04920af4203809d07ed050e95b84da825b164434f85050e7a1a62093c1770fdd01fe37086608047008c33e40578dc218d2025c07f0096015c01f81138d3e0e2c35f83310d3e1bac25f80eb8b42136a02bc0eb009601fc06a812d024e04b402b85830176085a02bc12d06561f743bb87db0ef60e8c19c803f047e137c09f82b9257602cc2a0855d0cd63e5c02b8112825b035401f8557027a166a093c67d01fa12d2075c07f01aa03ac093832d054a04b42ab838f017604fc0a1412d81aa0a54096936d0aed049e2cd82950b5d044e2e081cb0cc608fc1d840eb8cc20a542c140c38332044a025c07f0cbe012c2e88331043e16541c384ff0b421744053c6e1097d01562d580eb035d012e02a84ad04c61abc03f85d1071613fc32f8331009501fe02a807f0e6612b432f83af0dc2029c27f85a10e5622043e5833704c6128435781570542143a053c6e1066e0ebc268821f0b2a04fc1c882a509fe1684395887f11021bfc3bd87c10eee030c9f386a280ff0154053807f0959030e2ca86dd00ae049c244407f8cbe38642ca857d00fe1abc23e84fe80ff386432f83af0afa165419682a5027e0eec37085ab04c606c4268813d02ae08ec03f40a780aa00fc36381451ade035432c86c30d7e1a642e9857f077605041d7836b019a02fc1ca85d90ef21dfc3be83cd10f61ff43a786eb09b60cdc29d853d059a11d42d0898302ae05840ad872f035a19dc33d867301a61af406186f7028e1c7c329848b07ea08b405341478d560b6c38082211e7905163638145033e051436381470aba12cc2bb4147828a051c36385ad096612d20a3c395007e1b1c24280cd073a0a94196813f032a) (ReplayFast.packedGroup 6 0xa5414b834315e50b5e06182d706862c9a16bc0c305260d0c5b941cb85ae072a16dd4cb05b5068e0a781a285cf04044fc42db83320d4c16d811503323b0a16dc10d2a02070c7c142d9833241641288ec285af12cc5b642d5800a240c37986f121090a26144853705261aea169c23f1f0902c62c584d328ca02c42b9429b84ae076c77d427980ca129413c925105350b3e83581db21090b3608091c1028e16b2164c1710fb10b1e1f787da858b15741a383a905ba217c3ed8b8107de1514a368b8484c33b0c82d817b1ffd01b60368cd102dd090e9f9935d196a4782101c1db1e1504ee34b84ee80b301844f8820300b20ffc56740598caa04ec56e8059151104ee386813b040701844f88295151106960568efe8257152404e8ec081bb04ac03089f114ee037455e8297027504ae1a1865481bb29dc03089f115120a4c177865480c32a24095820300c22af406e8d35152e29dc1308ab080c301840d242038caa1cdc3988abd034b04ec1488a7682571954552812b0e6e1cc455e946715b904ae32a812b159e1634a46865482570694030c6550b4e08c202cc7310752080c335812b154a053c355833b027e01647fb824b00c104ee56e8a890b120e341d488c528ce475479f88c302761f6c2fa865710f61dec9ef8cf115aa04e412185a10f9e0f94395872d0d3a1d1433b85848583188c95b84f0857b201c27442b984b608ec83442b3808e0312158c58b0a150abe893824b1ec50a8e88a90f503fa433a150d0f3221e07f4865408f8862023a14dc43109850a3621884ca851710c41fc428388620ff213cc4310845018e22480628117022c0314277897a018a137c4b700c509b6257806284d71114031425b8886018a12bc44f00c5094621e8062849f10ec03142418872018a11fc43300c508f622880628477113403142398c86018a11bc4430689030e08080c2806700cc3734231a50a00fa116d46d007d07160c68a52830f061c0e2422187ba071210fc6050df105461708150824f16942c48237024e226a10cc60504a5039600c80e483b71104031400b80161aec1458534829b093c0ed814c8227044c39c40898112018a10bd011228205ec78641f98b7e1c1a0f6c0130ad507a61a38a4a8397072c5758295163d072e149829716d501de0d5827c80db01b40e580768023004400c809a83bf1b548fd406d80da24dc0bb817b1d51001e235800700c5041631f86330209077669e806283b7007c00c80fe82df05bc2388062839705d40be81791d59072682c8f830d8a410a0e2c03f028d06de305923e835f0a4c2be41ad81aa16bc05d81010a7e0a4ca1a41a9827e05045ac41a595ba31b454441a38da6178c05b8fe0833f33d40cf8f57048e3dc20cfc245049243420cdd421096906661a486b2830f0e7c0b0c73107bd05762c18c6d0cc90236046806281df11bc077806282b71bf420d41598bbe120c7b541318e1a532c025410588da10d4031410387e6018a058c0af0c3d02b62a1806280f70ebc0cf406380f6040c05680630b8202c455b810525263094610944310de21eca198c1e8163061c03dc0ad00c61704a658ab70162309417e807a817b129483e40b180c602b42e08731015a018c18685c080c702f4031858b1a0602c2031c159026234a40318c3d1a8e2de2031c0b1017a532c08185fd0b5251fc28f806282b302f4058892902620692058c0b10d8e02f40588161033604c40ae85871a8e0662058c131016222346d1858718824b74625815b017902c60cd813117ce02c40ac82fd0179066e0ac81a3033604c4495810307ce069662585d916f9068e1a180bc82b304c40ac8acb1a52066c5634159826202f439a8159153e206456385d9150505660988da30b0e1b1c5614131817a0d0c05e8737017a50b40d181590ef606947b38ac702622f8a0d2c1a302b21dec5f381311595068e05e81a5034616f20d2c7370179068e05e85fd2996147c031810282b3056415a819b038a053c35486d3112a3f320acd30702060a941c882b50efa1f0c05e832f0bf6066c0e281591895066e0ca80bd834a066c3c380bd073634d49b781030346187205ec1a5079e50841e7813f091200fc36384070822140c04e80bd010e3a5c75994f90d4d066e3bd81a9079e04fc44695970912161c0cd41a9834a34d4081839b26de24ac30e41a58e661224a108f67079e072c32e839b034a1dec8ca93df234a04dc35582e702061c8c495861d07760f54002850304c6134c25093730f2a4d2c28f9237261a54da0d2c733091250841e7887f283a1204a1981028347069490f419b8d8e1042089c03f0225056e2d3815a826324ac167810281fb350c1af82d2815b03f40d483a9015a04c450a8a550b420fb43954131826206bc5bb4131815a06b48d985a1026102b60cd80ad01fa0ea42c488bd16ee2a0c0f2918f0fb2244414b8ae8833702b436c80fd03520ea40d18a1514aa27b42d08421144e162409d819b231e21ec0818ca91d0e1cb42d380d30952055c33882830ff647d426640ad835202b452a81a9142a12540db8a26815b03f40d78b77015a2d140dbc3c1034616a40d886e102da040a0d7c5d501fb06b48d981a9075229645be829507961f648c78c4724b203f456594cb020506a60d481ad8686068a0d4c1a3075206a4949886b189506a60d483a9068e54f40d19293158e)) (q (ReplayFast.packedGroup 6 0xe34021803f0e720ea400580ab0792034c3ec918f04be072c338868f0ca61712055c023008600a408f80b30d9a0bc2033d54f246d015e006934e8047010c1ac8043007e00a40c687390a1e0a4482a400b804614c400580430052532c025826300ae019c06a80e107760f5c49883290d16151c2508cf72602055c0b28005056e0f8c05580db011a062c3ba877b19e202cc05084cf04ca1a6a033c06700ae008c02180290a8e128467b81650a3a0adc06d82ca80cf532c366811300cd039606d956080af008c298800b2996012c1cc80e507ae128419481570a3e00148d3805681cb010c01494cb00960e6413187250d9a0b040b44023808600a406a80e1094233dc0b280e70042036c01180e505720ccc842906923fa03b611f907681cb0394011804300520354a658cf701ce038425081650042036c106846b0246148c1728005057a015a072c0232996010c025803f0d561a848fc80050282015a011c04300520354a65800b19ee039c07084a102ca008406d815700460ca402581490a1a1aac8d2887510ee1ddc1e68cf10166048c0418093067d036e023837881ab008c03fd4cb06a5019e021802904c61c94a65804b0d221a4c3388653192e1714437807f2639008e00583d7008600fc142400b808600a413180670016532c36d834d01aa0f1c01182a9258e079c7d040d581aa14fa011c0430052098c00594cb009616240b580230d920c1c2ad853e81ab010c01494cb009616241cc82630a6a14b429b822b261d019e021802903a6532c13180e103e6012c01f814301da0d4409684a1131e055c29a853f01560eaa021c06700860a2496581af284206b2033c29701aa06b4080813d01b6021c29a404381aa0d5414b86cd1f86019c0248043021d019e06a86cd052e3f0c0729323030a04040af806702610616080808911e105e6041826102f206120cac60b0c510546324868b0d1208d40a8418384ae076c76c81fd1dd5056e026815a82e31a3434a8682827f04fc12b823b191904fe1908c88814f029c4f7813f1256290a09fc13f146a05c4a0e8a4a82e30f0c0f480a713de0e2c01494ff0fb21f6c0b8877b27d6297209fc13f1496060c0e68a5c830700a405389ef027e0b24525413f814e27bc67d8a43076e50841148a60814f029ca658a42814f060c51a832d054a029c525813f005224a46898a608307029c5258029283a290c4948a610bfa055c0c1819514b9029ea658a430442029c51a422187520b1c530886b04422972163c3c30e1a07a45308589075200a444d885f0fe204dc52e86ab232d029e19883a307162b842a780a682670be401481330e62287a099c13314260ea41a38029071a54f41e482c714350be60998a1305f2021450d42f9a85a00a2164c2c929dd04ce0998a1f05f208a61ce94a7005104ce1a18a1b026627941148a1107ce50845074229845251e2099c029299617f40998a108687065401442f98052169c1b9837507420ee41dd83b7141a279450885a50dc20d0c39a872b143e21fc8ca94431436162c2a284d30ae611cc17c8a18868700a4a168a1b077627942d283b7142200a42d387e50aaa287a1a0ca61017e287a19fc0ad03150cf62bd80bf0c350996132866529960fac30d4265a56e220c3d6867b0aba099428341699ece18920b1c3bf02d21ee449780e702c6083421742c187921f6443d885f0581057e01480d50d9a057c0a783551f850cee0918e1b02dd0a0e146933d05050ce6174875d0ad505565018154866f1634994418989260622047c0310426023a035c06b0cdd0cbe2e5844686573b141289066858b09ac76642a3858a2daa150c2a1047e0a8a193c4a709463e1a192c25309f20bf62e582fd002e47ea155c2ab06a90c8611e8e5a863f31b40e2430f861e3c3c128823d227e4b648a6430d861a3b1412d8eca861b08f4186431d9d5e093c755431b9d8609ac82b430f9e1e09ac89b430d84d641aa185c30b047e094478d430b9e4609ac8a9430984d6095c8ab4305a6e20ba4a9f864a860705bc068856a82b3177c243815885fb1734207847e85f708f48b942f7857e0b5a177c0ad1d91018e0319074824f30a40938c5680c7423c0318ed285d71d6483a42d7a0ea08fc84142d1819203fa167c631088d049e1d4838b024d07b608c81ec85370a6c886826b1dfd0b3615c82ce85970b2c835823f20f10b2e12d824f20cd0b0e82e90571b663d1a142c6cd2645002e00584c50aae0a14294402785a2009a01fc03f00510a5e09f81ac852b24ac2c1407b8a7601ea0cdc19b09fd01a6034890b120d07de8d28c971ba6154a0f2c36525e5051e25184a51f5504c60988029096600740d6833903ed04c601485c702620a540f241318052051c2d6869b0b8e079416683d90d4604c430d41f78966194400e41af835e143a0f2c2c50b8d072e2f084c08067045401940c3852e0b5c16d810114de0b2c14980c316de16041a4853b0d6e2db406b81e5231a1e1c3c48671232a1d3c225870e81870b6c0808a6f01860a5c165829303962db40f287890eee035c2d283b5010e151426983491b4e1b64029815703ee2f0c16180ac85970b6c0808a6f052e0b5c06182cb05fa2c8a165c10105b629bc14b82d7076a2b9c1cb944510de463c3ad429785ae040416d8a6f01860a5414b83a7068e0b2ca9e87d902e22bba16bc0c305ae) (q (ReplayFast.packedGroup 6 0x28c62e8c4f01822e1a052c05900960882051c05902d50216070805980b2044c0fd808504b1016612c83a9057609641d4815d027a044c0528bc101460164a65826309ce305414786e1000a147c0d78284814705741a389c30145029612c815d068e270c05280a301b9029612c838d075205741a383c90fb221ec3ed89c32996305437083e504ba1ca42a782a70cf219d405282610d6a16e44048999098d0a3e53182bb14cd098612c828f0226098430881fa84c30a3c66387d9231e38ac1d4815d1c8e0164a658c1507ca153c3a98b8684b3039c089815d08ed07ee0ae8c5c812f09640ae82f104c202b494481e9027a149c04b845f03f65404171425982ba0bc413080ad03d204f4293938b08b20404944825905c50bc611580ac80af05bc02b80ee852f0ab414b42e5894e3ea2171cf4720ba08dc82b42cd816e178c7f98fdb1efa1b147f442c7814e04cc32d834113ea07142c38436830f125c0c386fa81d303a44f142a1a2d6094479a42858752313c2f28c14849f45a412d915282b70b1c128823d20f104ee78d823d22bd00960a080dc804311e423d8025085a008203ac075059a4c8428e82c680eb0b34990851d09fa01d4046804d026202240a08a0680eb0c7403a82511fcd03de07b9521082d03dea90926f01ee51ec1424075847a0c72026c2cd264204c4091804d083614549f48121000601d43b292df0276056a04cc0990bc5085610a82a104b6093c86442cd8a3a0b2a164c34924590b1e765824f1d8d0b161a98199061d05d60ba82c504a23cb2162c24f02e90b06818823f20650af6823823f20890ae6090811f00e622fa15ac3e1008a09020a9c32b047e054a14cc48704920a8a14bc1590545077e1a9819903bd0a2614b823f04b6445210ac2150541077e0ef823f04b644ea00fc00f002e007c04d842e8483126c120421981b6106a0efd133049e44ba0e7c04b0226180a0dfc21d04223b620a9c26b1d8d032e065823f04d63bf2065cefb04a2442a047c213006300c46778791011d031624182888037006c1288ecc8037006c83d4051833e04ca01bc01b006e3c841278f2a806f08f41289166805b08642b5401b858a014401b81bf019647d406281df21fa006c1039122803747d487e8d7f0532147428d9015212e006c3cd9201027a144c098817325be4f747f88f7521b2357401685eb0b96073c8fd82b502a50a6612b916c83bf03148fe800d02ba5582062c037019645749e69013018a05cc7f140c5806e45748fe80cb061204c48e24051806e06fc6bf906d027a0ae4062800f001a47ec14c85cb082a13dc02841bf9cd638cc30281be819700dc78b92d91e5500de11e8f17006e08ec79340378a3a00dc9ea862a806f04c49ee8ee10be6147475d851b212e144c09e8c910c8235fc96f8e9523ea00dc77980cb00361e6c90081cf056a1ba479792b503bd0ae6192874082eb45a411e8f22823716241cc9295233a05d408d42b386aa1a941a942b181ce038201fc2b1007e04f40ae81af057d014e1888052856300fc09182b1024a010c9f4403f859a0b3c01f42b1827a030a154d06f20ce12ac7c242a597660baa14dc083047a1c7214bd10f049e442a129d05d04b6415a0eac9e7144a28b451483a7057504fe0c78169036201e41e0931f27b1015e09f805723f904fe14b800309a604f4092813f0ae60bf420c8253001a075214bd213082a0afc20b85cb132203ba14ac26f04da029a0d0c52b0c5e04f40d04289851a4cf4a2f4241814223e415141838536060c76e42038c0a07e20eac125048204fc00786668327010c0c991ba81db03b4135820281db3c2412b9130807f00fc0769068800307540004285866e0002132d1df0001058e0b1800084bf0acc000424384860002095c12b0001095667f800084830ac40004235a6be0002058c0b1000108ae171800082ff05fc000416182c20002114d35d00010316062800080a301440004135826a0002110d48d000107e60fc8000841b23ec00041f38a1200020f4c5610001076e280800083a7179c00041cd899200020e5c3fb000106ce1f7800080a7014c00041afa8fe000201dc03b000106b644b800083371e4c000418b91fe00020c2c7a1000105aea16800082d34c54000415f9f3200020aed2930001055e0d98000829349c400041458dae00020a1d1e1000104f62d38000827716c400041318a8a0002096c549000104962c5800082271cc400041078b520002073c737000103862de800081ab16ec00040c38b6e000205fc5b5000102ae2d980008097163c00040438b1a000201fc24103b6419a01ac63123ea0bb413e402f820e51ea014c0012526163401d91e1093a036ca3d40239a2e000200ec0c3014e02fc099400b8002169c31e863f0a5d0006000804b0016007430484c1286621fc3bd8cf1001615ec01f833c803b000402580430732162400e8295007e21fc3c38023233a32a474382550f3219c406980290ca62ce491a8c97024a00d44378877005e0f346944029808600a41e2868c807f16243bd919519e2325c05986530936275412593f32035008e2d2887f0f0e32a4a18800b02750076495815c800300040118557008600fc39c800b0bde071482a837f050e0072000d41d0016010c01f80ab028a00a4000814307d6066a055c023008600fc0e294210b35008e1e186cd0046) (ReplayFast.packedGroup 6 0xbc15a403f806e00bc0a94037859e003e01b801b005e0b2c15c80732bce046404d91f5001e48dc073802f059647ec30b82b9007e01d4098804301fe0dc4064819906a6094a021c02f299601fc0cc82c2806f0c34017c02f007e4f5412f804c805f00fc02f813d0006036c2b6802f006e1a3402f80db007e13d4001813d0ada00bc079812f009a070c92d86130b9a172c26c80092546066c02180370d0608c4073807705d20b3202fc03f0006013409e80db006e03ac03883e1091e4b7c0c4837306fa5022026c043006e056a021c03f02620cbc10c403781d60392014c059028e0b9489e401b81c2006c2318467005204647a8909520ea040411b402980523e4c25280588053006c22e90828037004428e801b07e208fc01b824e8037006c008851d008600a408091531f5a019425284c7100648e428f84290c4e4582021c26d00b100a60b584e303e600a417b403787e2038423382d680434fcc003401180220084039933327161a42010c2d70022006e09e816b03360afa008c0610022006c11e825b1e3619040ba851b1e6a47ec95a802080370044030823d0c8205d431d8003193e3cd412d8f1b003600863748f328037172c2eb84fb0daa1b3c20a804b04ca12349ec401180c2401c01b8f2d002218c4010830b0262484a008c0371e5a00440218f2305da00dc796801b0d0a3cc40318ea2803700dc796801100863c8c0268f1b0036120c34793fd29f604840534043883e01341854011806e3cb40088061008601a2010c5d70c6618b4318862f00123bdc7988f2305420bfc2518020806f401c01b805f061609ac8fe816b02e647147f240698a2e0352031c4a700b1017e803806125820bd201bc26b00c204ec01b93d5053500de135813b00c2401c73b8175000604f40b5851b0a264b7c9ee917b09223ddc86d91f500be00da030c06300c201a411d82571e5901a6031806105f63ca2030c13d02d602fc021921280bf43fc2fc824b03d50156024958b018d01360b59212808f147409f404185a63e1a010d2c5256201aa00fc41f05961a2402c823f0551006611682b10032063400f8f6700c1007e09e818480330ea4435815d01b9002e2d08058801301140968009001600640ad400982fe007c005801900121a243168011a5ae0c2a004c01f00224b5c317863302625584006800f2582552c09e818700b200840058019001201a44c3835306aa0aac13795411d220d3c13d851502da1384248811d021612940284011803e04f402c8021001600640658041020a017c00d874300220d4c18b92c30a5d0106065804104a209ac10390f08083010476d81fd1dd90106251823f1e3100460ee8011037e084411f8eda804300840058043003e006c34582208043194c098801f27ba393c24d401f88c20102008c213043a00cc860400b8086002c01d809c8017010c00f8107001600640e680210022532c02a809b0382011c24d80a503bd00860e680430292058c23384631c1a0d4c0ff8021281e553c2e58312803f010c09e801f01850106323864900f9007e0268171027a002c00c804308ce027402c939b01aa007c34484530082070c9d782bd05520b0411f81fd203d01c60db842b247d01360228131025a006416593dd26a601c491b4045827a06ba005c00b008a013406f808d08c601da046c0df001601349f98045011a00fc202810906a61a3402f81f1246d037e00593f3008e02340ff80710136118c201840501be0424089868d0d9e017c31e81ee80ef011c008803f01364ebc0d58131256a07940e393dd055501360058047013a1e746b58405021209f2022c135013a039c06f400b80160064046812d08d1002e046809d002200fc026804500e207040a1856900160932022c09d007e04f42988019011a01341448011042a011404d80770ce2090ca9685690a5e1b648e3891700b20ca411c87030b421c9a046c08d02e3119410f809d01d704c401f408d811a0424075827d084a18cc1de827e81d7010c0e1849b0286158c052c68b01a9023602186010f3e126c0e1808d00e209f434480d4811b010404d8467035d0066115801880fb010c0de4021808611e48bf8cb5028500668fa80210032579c26a4019804247d400c817f00fa027411c808d16563b7a03ec5130a3a146c09e91f503fe0d4c1aa82b329960dd40c982b905da01e41684019807e027400c816f004318c4325860700320b3c8fe863105da4f349c591f50306042c09893b7253a146c2e68af500b2073c13784a724ba05fc4c3835303ea1a0c4fc808d1e05006696c819123ea010c00c803f00d20964247812280330064246860b27e247d40c8806900863c0444f825903f6023476f40198d1a47d40c893830c6e4ccc9fe807d192600642e6840f0c263c0408686fd01ce0d4c0b8851b0266029414880ea80334ccc0068019027a47d40c88069083600843848e1084b3064409893dd08164f620fdc23b014b3bbc052911a832301cc0bd4009832200240e0857082f711649a9415f8a763d2a081cffd02f64122052c23b047a3bfa051d3e5067102166198c2d0966071202cc059010a010c1104085814a028c042805902063174627812d0549040e0fd80a50146021409681030652057c23b4103810a14c402c825918a6040c175425982821adca2184f310ea205412d828083f70ea44358347014a)))) (q (q (ReplayFast.packedGroup 6 0x6ec2f840138006006429d80128033000c043800f020e00540e582e7004e21fc44187710f5a016400c80d90966045c05d8267272606e40f1822f005a30dc0148084805b46543bd91a50d5a07da014c20b16e5009e001800f020e00540e58059256e00665d88bad041612cc5d54001800a003c0838125017e0efc0c784d3003e05b4712800104aa1b9402980790ec2348407c80b1015e0b840a8840902dd002e0059486802b001400a813100060b9c00c8b2302823d9c593811315ce3f7405d80551ed1006600a81310a62000c0438013175a00640138c29025a09da013c00900b2177433d8ece80330014096809c8027021c1a481411ece260c1808385072a1dcc3ba887b0ef6223c00c8013176100660b084b0802b04c4001834705ce183c1ab87d910f6006409680148033004c57f4015800a022c0954003800604b4002800f020e072c00c800f020e061400a401f800a04942698094802b00141c583a900220f243ec887b10be005200cc1c50032293c0a086b700f6532c51f4019820e061200aca2900274adc02c4011800a0b22001c005001e041c04e80030022044c0098015026202ac0d894cb008e0dbc1b28353033207740a5873a802b004c00a8005013a003c00f8e2506a6066400c80ec803f001404e800f2b2a007c013819903424b64076402786460b7c372821b25ae03b200fc005013a0d4c1aa83bf0d4a1b9496b82ed000d0056009800f2996001404e83530332085c056823d1e15004e002800f00260274083816d06a6066400a80ec80331a2496c8028802b06bc0c2802d0605004e0028113013a04c428e8075299605941a9819903ba1cec93293dd06090046002809d002205b4162400f800a0054007805902fe04b414a400f800a007c0138015026203ec02c80131f02415434480192096003c0968238804f044c82a401f800a27e200ac00501f6016407080e702260054344868b002627ac09e81af030a00647c78f8d052a0c9c22f84571d3200cc7c24015802a0014070811301ce07a407d805913d60ed42d1813d02ba055400c8f8b034e3dfc8c782090fb20b743854019800a038c06b81d4802b03840898059000a03ec7c08013094a177482382050c6e4144341815d1375004e7c084a7209d003e06e8a7b14e60e947234005800a00bc007812d045608340ae80590d16039c00c85a306760654a618015023e034c009959f003e0ca403380270e15007e00a811f005e003c096820d002605740a680050d1608ac19d819508d24a2400dc52305a9004e002800f02ba04b4106868b0676553c002800f025a0574106868b067600ec0099237009a1d42009c00f000a04b40ae820d0d160cec0498015023e06ac069822b0d0e00bc00c80e70076012c1b8801b2552007c1a98167262e004a00fd3b31d3609ea00dc04b02ba01349548832802b003c096800504560574106868b06760654a6186870232005413e937b077a12ea00ac005001e04b40ae820d0d160cec65a811904560654a618687005e0064073803b0096194c1da959f0036126491b832916061c2ca9e8afe80270ef43064005803e00e40908123000a3b2400a805b00ba400481a8013007a15aa00ac005003e005401c8ec9210e003c080808f2042001400f801500723b24843803320d2036c30981f8800b00e4091801f000a0a7402481210152003c11580ce800b00e400f803101b6001410180ee806300e400f803702460484009829f0062060407081db03d200bc007803f04523b1411a803b09ca012c07381270031001601c801f006e048c0908013053e00c40c08523000a003c22b86ef1d9500c601c81210246007c01e8013002a003c0808ea71f7e00cc103805d1f8a00c49f98fbc8073003c00f80e1005e010422f811301ce0064346867100720d1c08d818c8073003c020803b0aea007c22f868d0ce200bc00c80590072047c0598043050e4a543bc8177032d013601e932d0d61010e0078091008200ec2af845f0d1a007c07080e702f600e408090690ebe416c84380c5140609d413881b506a901060208059094e129400f80e120fa1a2483c9077005e006401c929501ce05dc0be8fc703924bac37a907e808300e400f802f00823e1a01cc039003e034c017868d003219c48c64039801e117c2328119003e03840738021048100560078101209a0054825804308ca117c82284830bee01347c081191e8a00e4141404da08e003c08082788087007c824812102463b04081818100263f0200ac01f2092003c32080430242048c76080a911c6040c0c080151f81010e82685ed003e412400781010122010c823817b208a120c146880523b614ec1454043803e00bc08081e7008301646528018807f3b342418ec4805f00bc115800e805f007c158801f299600fc017835302f2066404b8f0a805f00fc0b494cb01c200bc00781d30202024c08c819906a6025c7b680411a1a1a2c8988237228101067b691030532450a01fd4cb020e00bc025855904c6003c0e9816502520d4c0cc80370106024c0e382b7023e4fdc0ab80b306de51bc74981a303fe4e2c0264037824207b4091402f803e0522010d39b0041007e096800e8037047c05981ff093248d4581400f801e00bc01b803f00361a24021811900b2010400f88a8809b006c073868906aa086c0144043801e00fc00d80e70d16) (ReplayFast.packedGroup 5 0x41c0a280150022033405384e70e76005c0ac80d1025a028a00bc01906d200040d6810709ce0f04343801680330014089800b020e051400a80110e76004c00080cd014e139c00c85cf0b9600840ac86872552083a010d3f301a255141744019800a044c0058107028a0054008873b002600040d6818b09ce001c0008019046609cca5d401980020f040c782f30212005e13d800b025a05b4288800e802b001416d80130016041c0a2800109ce06b40038015025a05b400783530a221e9c181401580b212cc30c40138456002a007c005000e002c99880ee801b00140538133149e030453540078026000400680072996002c0cc835308be116c115864f0ad6013c00a400d800a004c003800f00f2002c22b86492a4249bc0eb800c801f0014005800708be115c22d80e103b61a2c1149193014e03340504007801604b4003400d8d160902003c005001a002c324805901c21a240078e1f2a4207e4003400f864e02f47c7400d800a016400680130d121a2c0078021002e008c0138d6b01e212cc1518019033d009e02c80130d121a2c0078021001a005c71a8023800a04cc0288019894600640118f79048e3d62011c249048a437200cc2af2035005e00281c304d2001a00ac0050d16033415681330d16043c0b8829680270384007c12d001500360c5800080170014005809d001a011402b400d800a002c07081e9013a00043448035000e4b5c31780228017001404e800100160034007815302b6548496b86810e8d0036002800b013a532c1a982d8801704f4000851d09ce001428e851b23ea04c404e80010026005c006957b00f2002c088869501d206649c192d90635004e00291fd066a03dc186400f82b6080c0a9400b80020d4c1aa86d1010207d2000c00f0002039c1dd94cb0701000e233938d01320672000c00f020e00540e5800305ce000400595930032000c00782e7002a041c0e580010016004c02c401995ee2c0c30892cf15fe082c57d40138b4212cc95b80d90cf621fc44380f50ef61d541ad93eb05ba2c9c591820b163d002e00a8003000a022404e82ee8003001400a800305ce021c000809d034900061a48003010e0b9c009861103b21f6c3ef877b232a1e8c00c800119e24f7c6e991a5036602d405c81390dea089411381b903a21e3c2e181e116950006001801303b21f6443d800f05ce184408380150396002c3708059256e2f240008ba88033000c00981d90fb61dec95d87dd0eee1f6443d800f05ce1844083801503960c0409b801900b24adc5e492f9177d0066001801303b21f6c3bd92bb232a1f641c58dd3234a325c35a86ad00b221ec1d485a10e5a)) (q (ReplayFast.packedGroup 3 0x2c369873e801f000400380e70055003600280cc8017000496580068007000400380e702ba000c005948529321b4a001c00701ce53f40028003000e039c70f85508017001400a8e3c8007001c005800101ce05741dc84a1013e526407083811c6a0c5418c814f0005002e002829500b1001e005820d000e002c006800f025a08ac0ae830300da20ca007c0051caa0034003800b027a04b400f81c7251201bc00d800e801b002c115815d000a0ca400881130016004c0538133058e003407e831e801b001400680cd003a04b40af4013800a00440668013002b387c71a4013800a1912008c07f000a004c08980010016) (q (ReplayFast.packedGroup 2 0xc36386d3039a021c0d482931f4a387c7824009800e039c69a815d00061b1c3698008801b001c0738d350016057400186c70da6053c0068009816e088c004400d800a001c00181cd1fb6043408a8f7d1c3e3ac2005c00502ba001c00186c701ce0d72001c005001a000c00380e702ba003c69a814f0402) (ReplayFast.packedGroup 1 0x380e7000600ac0004003800e039c69a8003039a057402c800b001a002400280d7004900260ae85e2800b001400380e71a6a002c004800d02ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32592 : (runProg 6 (evenMask 217) (s32592,get4 s32592 0) p32592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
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
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h40 h60 h63 h64 h76 h78 h80 h84 h86 h88 h103 h104 h107 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R (R Z7300 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z992,(R Z4789 u84 84),Z992,Z992⟩,⟨Z1737,Z5658,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z6478 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z139,Z3883,(R (R Z7459 u16 16) u80 80),Z139⟩,⟨(R Z1199 u88 88),(R Z5211 u86 86),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R u120 Z2820 120),Z6692,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z353,(R Z4332 u86 86),(R Z7634 u88 88),Z353⟩,⟨Z1382,(R Z5335 u84 84),Z1382,Z1382⟩,⟨Z2179,Z6142,Z2179,Z2179⟩,⟨(R u60 Z3076 60),(R Z6823 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4535,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1498 93),(R Z5474 u86 86),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7404 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1008,Z4813,Z1008,Z1008⟩,⟨(R Z1786 u43 43),Z5710,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u49 Z2586 49),Z6524,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z4029,(R (R (R Z7487 u16 16) u64 64) u80 80),Z194⟩,⟨(R Z1227 u56 56),Z5238,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z1976 u104 104),Z6030,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4373,(R (R Z7672 u64 64) u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R (R Z5365 u84 84) u103 103),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z6182,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3207,Z6851,Z3207,Z3207⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4582,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6368,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3506,(R Z7107 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z1102,Z4839,Z1102,Z1102⟩,⟨(R u40 Z1829 40),Z5759,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2628,(R Z6566 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z270,(R Z4223 u103 103),Z7512,Z270⟩,⟨Z1327,Z5266,Z1327,Z1327⟩,⟨(R u40 Z2048 40),Z6066,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2978,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4416,Z7712,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5410 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z6236 u16 16) u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3320,(R (R Z6932 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5559 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6404 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,(R (R Z7441 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1167,Z4874,Z1167,Z1167⟩,⟨Z1858,Z5845,Z1858,Z1858⟩,⟨(R u120 Z2762 120),Z6638,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z318,(R Z4270 u84 84),(R Z7567 u88 88),Z318⟩,⟨Z1353,(R (R Z5313 u84 84) u86 86),Z1353,Z1353⟩,⟨Z2145,Z6102,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6801,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u12 Z520 12),Z4486,(R Z7768 u64 64),(R u12 Z520 12)⟩,⟨(R u29 Z1477 29),(R Z5444 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z6973 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z942,Z4704,Z942,Z942⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5609 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,Z7245,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,Z7318,(R u1 Z11 1)⟩,⟨Z996,(R Z4794 u84 84),Z996,Z996⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3983,(R (R Z7470 u16 16) u80 80),(R u12 Z159 12)⟩,⟨Z1204,(R Z5215 u86 86),Z1204,Z1204⟩,⟨Z1943,Z6002,Z1943,Z1943⟩,⟨(R u120 Z2871 120),Z6704,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z359,(R (R Z4338 u86 86) u103 103),(R (R Z7642 u64 64) u88 88),Z359⟩,⟨Z1388,(R Z5343 u84 84),Z1388,Z1388⟩,⟨Z2184,Z6152,Z2184,Z2184⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6829,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4553,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5483 u86 86) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6344 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3463,(R (R Z7075 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7409 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1042,Z4819,Z1042,Z1042⟩,⟨(R Z1791 u43 43),Z5718,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4044,Z7494,(R u65 Z221 65)⟩,⟨Z1278,Z5245,Z1278,Z1278⟩,⟨Z1993,(R (R Z6042 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2942,Z6753,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z420 1),Z4382,(R (R Z7684 u64 64) u88 88),(R u1 Z420 1)⟩,⟨Z1413,(R Z5373 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z6190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6868 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4590 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5530,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2412 109),Z6380,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7119,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1111,Z4849,Z1111,Z1111⟩,⟨Z1833,Z5769,Z1833,Z1833⟩,⟨(R u120 Z2666 120),Z6580,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4227,Z7522,(R Z295 u78 78)⟩,⟨Z1335,Z5272,Z1335,Z1335⟩,⟨(R (R u40 Z2055 40) u56 56),Z6078,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨Z2990,(R (R Z6786 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z505,(R Z4440 u103 103),Z7720,Z505⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5423 u86 86) u103 103),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u107 Z2273 107),(R Z6246 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3327,(R (R Z6936 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z894,(R Z4624 u103 103),Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5570,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R (R Z7195 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R (R Z7446 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1172,Z4884,Z1172,Z1172⟩,⟨(R Z1865 u104 104),Z5960,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2772 120),(R Z6650 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z329,(R (R Z4284 u84 84) u103 103),(R Z7576 u88 88),Z329⟩,⟨Z1357,(R (R Z5317 u84 84) u86 86),Z1357,Z1357⟩,⟨Z2156,Z6114,Z2156,Z2156⟩,⟨(R u60 Z3054 60),Z6807,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z555,Z4495,(R Z7786 u64 64),Z555⟩,⟨(R u93 Z1486 93),(R Z5452 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,(R (R Z6981 u64 64) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z959,Z4771,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5617 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6448 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,Z7262,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7347,(R u65 Z21 65)⟩,⟨Z1000,(R Z4801 u86 86),Z1000,Z1000⟩,⟨Z1756,Z5675,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6498,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z174,Z4006,(R (R Z7476 u16 16) u80 80),Z174⟩,⟨Z1212,Z5223,Z1212,Z1212⟩,⟨Z1967,Z6012,Z1967,Z1967⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z6716 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4349 u86 86),(R (R Z7651 u64 64) u88 88),(R u40 Z366 40)⟩,⟨Z1392,(R Z5350 u84 84),Z1392,Z1392⟩,⟨Z2188,Z6160,Z2188,Z2188⟩,⟨(R (R Z3181 u61 61) u64 64),Z6839,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4558 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5509,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),Z6352,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R (R Z7080 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R (R Z7413 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z4827,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z5727 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6550,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4198,(R Z7500 u64 64),Z244⟩,⟨(R u93 Z1293 93),Z5251,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2032 40),Z6050,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2952,Z6761,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),(R Z4392 u103 103),Z7690,(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),(R Z5380 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R u120 Z3304 120),(R Z6880 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4594,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),Z5540,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,Z6388,Z2467,Z2467⟩,⟨Z3545,(R (R Z7173 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z1119,Z4854,Z1119,Z1119⟩,⟨(R u40 Z1837 40),(R Z5791 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2731,Z6588,Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4246,Z7534,(R (R Z299 u78 78) u86 86)⟩,⟨Z1344,Z5280,Z1344,Z1344⟩,⟨(R Z2107 u43 43),Z6086,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R Z2994 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4450,Z7739,(R Z509 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5432 u86 86),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z908,(R Z4644 u103 103),Z908,Z908⟩,⟨Z1639,Z5593,Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R (R Z7450 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1187,(R Z5194 u84 84),Z1187,Z1187⟩,⟨(R Z1870 u104 104),Z5974,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2787,Z6662,Z2787,Z2787⟩⟩,⟨⟨Z340,(R Z4296 u84 84),Z7588,Z340⟩,⟨Z1362,(R (R Z5322 u84 84) u86 86),Z1362,Z1362⟩,⟨Z2160,(R Z6122 u88 88),Z2160,Z2160⟩,⟨(R u60 Z3061 60),Z6812,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4507,Z7821,(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5459 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z7004,Z3395,Z3395⟩⟩,⟨⟨Z980,Z4777,Z980,Z980⟩,⟨Z1712,(R Z5630 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z6456 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3642,Z7278,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7398 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1004,(R (R Z4805 u86 86) u103 103),Z1004,Z1004⟩,⟨Z1761,(R Z5685 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6516,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4017 u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z190 u84 84)⟩,⟨(R Z1223 u56 56),Z5230,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1972 u104 104),Z6020,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2902 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z380,(R Z4362 u86 86),(R (R Z7659 u64 64) u88 88),Z380⟩,⟨Z1396,(R (R Z5355 u84 84) u103 103),Z1396,Z1396⟩,⟨(R u107 Z2222 107),Z6170,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4564,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5513 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,Z6360,Z2382,Z2382⟩,⟨Z3498,Z7091,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R (R Z7418 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1096,Z4831,Z1096,Z1096⟩,⟨(R u40 Z1823 40),Z5745,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z258 14),Z4211,(R Z7506 u88 88),(R u14 Z258 14)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u40 Z2039 40),Z6058,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u60 Z2959 60),Z6772,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4403,Z7698,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u12 Z1425 12),(R Z5388 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2257 12),Z6218,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6900 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4603,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5551 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),Z6396,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3551,Z7181,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R Z7435 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1155,Z4866,Z1155,Z1155⟩,⟨Z1848,Z5809,Z1848,Z1848⟩,⟨Z2752,(R Z6598 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z310,(R (R Z4256 u84 84) u86 86),Z7552,Z310⟩,⟨Z1348,(R Z5290 u103 103),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6094,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2999,Z6796,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z513 12),Z4470,Z7750,(R u12 Z513 12)⟩,⟨(R u29 Z1469 29),(R Z5436 u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z6955,Z3351,Z3351⟩⟩,⟨⟨(R Z933 u84 84),Z4667,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1655 u80 80),Z5601,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R Z7233 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R (R Z7455 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R Z5203 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5982 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2805 63),(R Z6672 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4318 u86 86),Z7613,(R Z349 u103 103)⟩,⟨Z1370,(R Z5330 u84 84),Z1370,Z1370⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨(R u60 Z3068 60),(R Z6818 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4521 u103 103),Z7840,(R u12 Z573 12)⟩,⟨(R u93 Z1494 93),(R Z5466 u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7027,Z3451,Z3451⟩⟩,⟨⟨(R Z986 u84 84),(R Z4785 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1733,Z5653,Z1733,Z1733⟩,⟨(R u49 Z2529 49),(R Z6470 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3651,(R Z7291 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R Z7302 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z993,(R Z4790 u84 84),Z993,Z993⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z6480 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3884,(R (R (R Z7460 u16 16) u64 64) u80 80),Z141⟩,⟨Z1200,(R Z5212 u86 86),Z1200,Z1200⟩,⟨(R u40 Z1936 40),Z5992,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6694,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,(R Z4333 u86 86),(R Z7636 u88 88),Z354⟩,⟨Z1383,(R Z5338 u84 84),Z1383,Z1383⟩,⟨Z2180,Z6146,Z2180,Z2180⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6825 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4536,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1499 93),(R Z5476 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6336 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3458,(R (R Z7071 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7405 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1009,Z4814,Z1009,Z1009⟩,⟨(R Z1787 u43 43),Z5712,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4031,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1254,(R Z5239 u103 103),Z1254,Z1254⟩,⟨(R u40 Z1983 40),Z6034,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2927 113),(R Z6747 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4374,(R Z7673 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1410,(R Z5366 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6184,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3208,(R Z6855 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4583,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5523,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6374,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3512,(R Z7112 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨Z1105,Z4840,Z1105,Z1105⟩,⟨(R u40 Z1830 40),(R Z5761 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u60 Z2648 60),(R Z6568 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z277,(R Z4224 u103 103),Z7516,Z277⟩,⟨Z1328,Z5268,Z1328,Z1328⟩,⟨(R u40 Z2052 40),Z6068,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2979,(R (R Z6782 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z475 12),Z4422,Z7713,(R u12 Z475 12)⟩,⟨(R u12 Z1430 12),(R Z5420 u86 86),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6238,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3321,(R (R Z6933 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4621 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z5561 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2491 49),Z6406,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,(R (R Z7191 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R (R Z7442 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1169,(R Z4876 u103 103),Z1169,Z1169⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨(R u120 Z2763 120),Z6640,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z320,(R Z4276 u84 84),(R Z7571 u88 88),Z320⟩,⟨Z1354,(R (R Z5314 u84 84) u86 86),Z1354,Z1354⟩,⟨Z2150,Z6106,Z2150,Z2150⟩,⟨(R u107 Z3041 107),Z6803,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z550,Z4487,Z7776,Z550⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5445 u86 86),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3366,(R Z6978 u88 88),Z3366,Z3366⟩⟩,⟨⟨Z943,(R Z4768 u84 84),Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6442,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z7252,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7330,(R u1 Z18 1)⟩,⟨Z997,(R Z4797 u84 84),Z997,Z997⟩,⟨Z1753,Z5667,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z160,(R Z3986 u84 84),(R (R Z7471 u16 16) u80 80),Z160⟩,⟨Z1206,(R Z5217 u86 86),Z1206,Z1206⟩,⟨Z1949,Z6004,Z1949,Z1949⟩,⟨(R u120 Z2877 120),(R Z6706 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4340 u86 86) u103 103),(R Z7643 u88 88),(R u40 Z360 40)⟩,⟨Z1389,(R (R Z5344 u84 84) u103 103),Z1389,Z1389⟩,⟨Z2185,Z6154,Z2185,Z2185⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6832,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4554,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5486 u86 86) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z7076 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R (R (R Z7410 u16 16) u64 64) u80 80),Z35⟩,⟨(R u29 Z1044 29),Z4821,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u107 Z1799 107),Z5720,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u49 Z2591 49),Z6542,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4190 u84 84),Z7495,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5248,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R (R Z6044 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2946,Z6755,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4386,(R (R Z7686 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1414,(R (R Z5374 u84 84) u103 103),Z1414,Z1414⟩,⟨(R u107 Z2239 107),Z6192,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6869,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,(R Z4591 u103 103),Z767,Z767⟩,⟨(R u29 Z1564 29),Z5533,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6382,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3536,Z7124,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z1114,Z4850,Z1114,Z1114⟩,⟨Z1834,Z5772,Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),Z6582,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u86 86),Z4234,Z7525,(R Z296 u86 86)⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨(R (R u40 Z2056 40) u56 56),Z6080,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨Z2991,(R (R Z6787 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4441,Z7721,(R (R Z506 u76 76) u78 78)⟩,⟨Z1440,(R Z5424 u86 86),Z1440,Z1440⟩,⟨Z2279,(R Z6248 u88 88),Z2279,Z2279⟩,⟨Z3328,(R (R Z6939 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z904,(R Z4631 u103 103),Z904,Z904⟩,⟨(R (R Z1630 u16 16) u64 64),Z5579,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R Z7197 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R (R Z7447 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1173,Z4887,Z1173,Z1173⟩,⟨(R Z1866 u104 104),Z5962,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2774 120),Z6656,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z331,(R Z4286 u84 84),(R (R Z7577 u64 64) u88 88),Z331⟩,⟨Z1358,(R (R Z5318 u84 84) u86 86),Z1358,Z1358⟩,⟨Z2157,Z6116,Z2157,Z2157⟩,⟨(R u60 Z3055 60),Z6808,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4496,(R Z7796 u64 64),(R u107 Z556 107)⟩,⟨(R u93 Z1487 93),(R Z5455 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z6982,Z3382,Z3382⟩⟩,⟨⟨Z960,Z4773,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5620,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6450 u88 88),Z2522,Z2522⟩,⟨Z3635,Z7274,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7357,(R u65 Z22 65)⟩,⟨Z1001,(R Z4802 u86 86),Z1001,Z1001⟩,⟨Z1758,Z5678,Z1758,Z1758⟩,⟨(R u113 Z2558 113),Z6508,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z180,Z4008,(R (R Z7477 u16 16) u80 80),Z180⟩,⟨Z1213,Z5224,Z1213,Z1213⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6720,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4350 u86 86),(R Z7653 u88 88),(R u40 Z369 40)⟩,⟨Z1393,(R Z5352 u84 84),Z1393,Z1393⟩,⟨(R u107 Z2217 107),Z6162,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6841,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4560 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z6354 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R (R Z7414 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z4828,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1819 40),(R Z5730 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4202,(R Z7501 u88 88),Z247⟩,⟨Z1304,Z5253,Z1304,Z1304⟩,⟨(R u40 Z2034 40),Z6052,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2956,(R Z6763 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u65 Z447 65),Z4394,Z7691,(R u65 Z447 65)⟩,⟨(R u60 Z1420 60),(R (R Z5382 u84 84) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2254 60),Z6210,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u120 Z3305 120),(R Z6882 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4595,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5542,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2473,Z6390,Z2473,Z2473⟩,⟨Z3546,Z7175,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z1120,Z4857,Z1120,Z1120⟩,⟨Z1838,(R Z5794 u103 103),Z1838,Z1838⟩,⟨Z2734,Z6590,Z2734,Z2734⟩⟩,⟨⟨Z300,Z4247,Z7546,Z300⟩,⟨Z1345,Z5283,Z1345,Z1345⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6088,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R Z2995 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4451,(R Z7740 u64 64),(R Z510 u78 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5433 u86 86),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z6270,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z6947 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z4655,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1645,Z5596,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,(R Z7203 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R (R Z7451 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1190,(R Z5197 u84 84),Z1190,Z1190⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R u63 Z2801 63),Z6664,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z343,(R Z4306 u84 84),Z7591,Z343⟩,⟨Z1363,(R (R Z5325 u84 84) u86 86),Z1363,Z1363⟩,⟨Z2162,(R Z6124 u88 88),Z2162,Z2162⟩,⟨(R u60 Z3062 60),Z6813,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4515,(R Z7822 u64 64),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),(R Z5462 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,Z7007,Z3432,Z3432⟩⟩,⟨⟨(R Z983 u84 84),Z4779,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1723,Z5633,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z6458 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3644,Z7280,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨Z1005,(R Z4806 u86 86),Z1005,Z1005⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6518,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4020 u103 103),(R (R Z7484 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1224 u56 56),Z5233,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1973 u104 104),Z6022,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2907 49),Z6734,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4364 u86 86),(R Z7667 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1406,(R Z5358 u84 84),Z1406,Z1406⟩,⟨(R u107 Z2223 107),(R (R Z6174 u16 16) u80 80),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3199,(R Z6847 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4569,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z6362,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3500,(R Z7095 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R (R Z7419 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1098,Z4833,Z1098,Z1098⟩,⟨(R u40 Z1824 40),(R Z5753 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4215,(R Z7509 u88 88),(R u14 Z261 14)⟩,⟨Z1321,(R Z5260 u103 103),Z1321,Z1321⟩,⟨(R u40 Z2041 40),Z6060,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u60 Z2962 60),Z6774,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4404,Z7699,(R u14 Z466 14)⟩,⟨(R u60 Z1426 60),(R (R Z5392 u84 84) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6220,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3317,(R (R Z6902 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5552,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6398 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3559,Z7182,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3840,(R (R Z7437 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1158,(R Z4868 u103 103),Z1158,Z1158⟩,⟨Z1852,(R Z5818 u103 103),Z1852,Z1852⟩,⟨Z2754,Z6630,Z2754,Z2754⟩⟩,⟨⟨Z314,(R Z4258 u84 84),(R Z7556 u64 64),Z314⟩,⟨Z1349,Z5293,Z1349,Z1349⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6096,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6797,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u12 Z515 12),Z4477,Z7752,(R u12 Z515 12)⟩,⟨(R u29 Z1470 29),(R Z5438 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6282,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z6956,Z3352,Z3352⟩⟩,⟨⟨(R Z934 u86 86),Z4668,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5603,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7235 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R (R Z7456 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R Z5206 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5984 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2807 63),Z6676,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4322 u86 86),(R Z7617 u64 64),(R Z350 u103 103)⟩,⟨Z1374,(R Z5331 u84 84),Z1374,Z1374⟩,⟨Z2176,Z6132,Z2176,Z2176⟩,⟨(R u60 Z3072 60),(R Z6819 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4524 u103 103),(R Z7842 u64 64),(R u12 Z574 12)⟩,⟨(R u93 Z1495 93),(R Z5468 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,Z7028,Z3452,Z3452⟩⟩,⟨⟨Z988,(R Z4786 u84 84),Z988,Z988⟩,⟨Z1734,Z5654,Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z6472 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3665,(R Z7292 u64 64),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R (R Z7305 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z994,(R (R Z4791 u84 84) u103 103),Z994,Z994⟩,⟨Z1750,Z5663,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z6484 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u12 Z155 12),Z3885,(R (R Z7468 u16 16) u80 80),(R u12 Z155 12)⟩,⟨Z1202,(R Z5213 u86 86),Z1202,Z1202⟩,⟨(R u40 Z1937 40),Z5994,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 Z2867 120),Z6696,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z356,(R Z4334 u86 86),(R Z7637 u88 88),Z356⟩,⟨Z1384,(R Z5341 u84 84),Z1384,Z1384⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6826 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4547,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1500,(R Z5479 u86 86),Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R (R Z7072 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7406 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1014,Z4815,Z1014,Z1014⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨(R u49 Z2588 49),(R Z6530 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4032,(R Z7489 u88 88),(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),Z5240,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z1984 40),Z6036,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2933 113),Z6748,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4375,(R (R Z7677 u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1411,(R Z5368 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2236 107),(R Z6186 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3209,Z6863,Z3209,Z3209⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4584,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5524 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6376,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3527,(R Z7115 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨Z1107,Z4842,Z1107,Z1107⟩,⟨(R u40 Z1831 40),(R Z5763 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2651 u56 56),Z6574,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z286,Z4225,Z7517,Z286⟩,⟨Z1330,(R Z5269 u103 103),Z1330,Z1330⟩,⟨(R (R u40 Z2053 40) u56 56),Z6074,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z2982,(R (R Z6783 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z478 14),Z4430,Z7715,(R u14 Z478 14)⟩,⟨(R u60 Z1431 60),(R Z5421 u86 86),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2269 107),Z6240,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3323,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4622 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5564 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2494 49),Z6408,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3569,(R (R Z7192 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z1170,(R Z4878 u103 103),Z1170,Z1170⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨Z2768,Z6644,Z2768,Z2768⟩⟩,⟨⟨Z323,(R Z4280 u84 84),(R Z7572 u88 88),Z323⟩,⟨Z1355,(R (R Z5315 u84 84) u86 86),Z1355,Z1355⟩,⟨Z2151,(R (R Z6110 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u107 Z3045 107),(R Z6805 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4493,Z7777,(R u107 Z551 107)⟩,⟨(R u93 Z1484 93),(R (R Z5446 u86 86) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z6979 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z954,(R Z4769 u86 86),Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6444,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7256 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7341 u88 88),(R u65 Z19 65)⟩,⟨Z998,(R Z4799 u86 86),Z998,Z998⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6494,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z161 12),(R Z3990 u86 86),(R (R Z7472 u16 16) u80 80),(R u12 Z161 12)⟩,⟨Z1207,(R Z5220 u86 86),Z1207,Z1207⟩,⟨Z1956,Z6006,Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6708 u64 64),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4342 u86 86),(R Z7645 u88 88),(R u40 Z363 40)⟩,⟨Z1390,(R Z5345 u84 84),Z1390,Z1390⟩,⟨Z2186,Z6156,Z2186,Z2186⟩,⟨Z3158,Z6833,Z3158,Z3158⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4555,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5489 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R Z7077 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),Z4824,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u107 Z1811 107),Z5723,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4194 u86 86),Z7496,(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2003,Z6046,Z2003,Z2003⟩,⟨(R u60 Z2947 60),Z6757,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4388,(R (R Z7687 u64 64) u88 88),(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z5375 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2240 107),Z6194,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6873 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4592 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),Z5535,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3540,(R Z7136 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z1116,(R Z4851 u103 103),Z1116,Z1116⟩,⟨(R u40 Z1835 40),Z5781,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4235,Z7532,(R (R Z297 u78 78) u86 86)⟩,⟨Z1337,(R Z5277 u103 103),Z1337,Z1337⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨Z2992,(R (R Z6788 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4442,(R Z7722 u64 64),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5426 u86 86),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6254,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3331,(R (R Z6941 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z906,(R Z4642 u103 103),Z906,Z906⟩,⟨(R (R Z1631 u16 16) u64 64),Z5588,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,(R (R Z7199 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R (R Z7448 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1174,Z4896,Z1174,Z1174⟩,⟨(R Z1867 u104 104),Z5964,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2777,Z6658,Z2777,Z2777⟩⟩,⟨⟨Z332,(R Z4288 u84 84),Z7582,Z332⟩,⟨Z1359,(R (R (R Z5319 u84 84) u86 86) u103 103),Z1359,Z1359⟩,⟨Z2158,Z6118,Z2158,Z2158⟩,⟨(R u60 Z3056 60),Z6809,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4505,Z7818,(R u107 Z557 107)⟩,⟨(R u93 Z1488 93),(R (R Z5456 u86 86) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,Z6985,Z3385,Z3385⟩⟩,⟨⟨Z962,Z4774,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5625 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6452 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,Z7275,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7383,(R u65 Z23 65)⟩,⟨Z1002,(R Z4803 u86 86),Z1002,Z1002⟩,⟨Z1759,(R Z5680 u103 103),Z1759,Z1759⟩,⟨Z2574,Z6510,Z2574,Z2574⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4012,(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1215,Z5226,Z1215,Z1215⟩,⟨Z1969,Z6016,Z1969,Z1969⟩,⟨Z2893,Z6726,Z2893,Z2893⟩⟩,⟨⟨(R u40 Z372 40),(R Z4351 u86 86),(R Z7654 u88 88),(R u40 Z372 40)⟩,⟨Z1394,(R Z5353 u84 84),Z1394,Z1394⟩,⟨(R u107 Z2219 107),Z6164,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3183 u61 61),Z6842,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4561,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5511,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),(R Z6356 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,Z7082,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R Z7416 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),Z4829,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4206,(R Z7503 u88 88),(R u14 Z249 14)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨(R u40 Z2035 40),(R Z6054 u88 88),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u60 Z2957 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z455,Z4395,Z7692,Z455⟩,⟨(R u12 Z1421 12),(R Z5383 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2255 12),Z6212,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3306,(R Z6883 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z776,Z4596,Z776,Z776⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5543 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2482 u104 104),Z6392,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3547,(R Z7176 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3824,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z87⟩,⟨Z1148,(R Z4860 u103 103),Z1148,Z1148⟩,⟨Z1846,Z5797,Z1846,Z1846⟩,⟨Z2742,Z6594,Z2742,Z2742⟩⟩,⟨⟨Z308,Z4248,Z7547,Z308⟩,⟨Z1346,(R Z5285 u103 103),Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z6090,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R Z6794 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4452,Z7748,(R (R Z511 u76 76) u78 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5434 u86 86),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6276,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3339,Z6948,Z3339,Z3339⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z4656,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5598,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,Z7216,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1192,(R Z5198 u84 84),Z1192,Z1192⟩,⟨(R u45 Z1873 45),Z5978,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2802 63),Z6668,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z347,(R Z4308 u84 84),Z7599,Z347⟩,⟨Z1368,(R Z5328 u84 84),Z1368,Z1368⟩,⟨Z2164,Z6126,Z2164,Z2164⟩,⟨(R u60 Z3066 60),Z6815,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4516,Z7823,(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),(R Z5464 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R (R Z6316 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3433,Z7022,Z3433,Z3433⟩⟩,⟨⟨(R Z984 u84 84),Z4782,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1729,Z5636,Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R Z6460 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3645,(R Z7282 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R Z7400 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1006,(R Z4808 u86 86),Z1006,Z1006⟩,⟨Z1763,Z5700,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6520,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4023,(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1225 u56 56),Z5236,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z1974 u104 104),Z6024,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2908 49),Z6735,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4369,(R Z7668 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1407,(R Z5363 u84 84),Z1407,Z1407⟩,⟨(R u107 Z2224 107),Z6178,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3205,Z6849,Z3205,Z3205⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4571,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),Z5519,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6364,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R (R Z7420 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1099,Z4836,Z1099,Z1099⟩,⟨(R u40 Z1825 40),Z5754,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2616 113),Z6562,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4216,(R Z7510 u88 88),(R u14 Z262 14)⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨(R u40 Z2043 40),Z6062,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2965,(R (R Z6779 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4414,Z7701,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u12 Z1427 12),(R Z5398 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u60 Z2259 60),Z6224,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,(R Z6905 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4614,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6400 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3560,(R (R Z7188 u16 16) u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R (R Z7438 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1161,Z4869,Z1161,Z1161⟩,⟨Z1853,(R Z5821 u103 103),Z1853,Z1853⟩,⟨(R Z2755 u56 56),Z6632,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z315,(R Z4262 u84 84),Z7557,Z315⟩,⟨Z1350,Z5296,Z1350,Z1350⟩,⟨Z2136,(R Z6098 u64 64),Z2136,Z2136⟩,⟨(R u60 Z3003 60),Z6799,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4481 u103 103),Z7754,(R u12 Z517 12)⟩,⟨(R u29 Z1473 29),(R Z5441 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z6290 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R Z6959 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z936,Z4702,Z936,Z936⟩,⟨(R (R Z1657 u80 80) u88 88),Z5606,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R (R Z7237 u64 64) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R (R Z7457 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R Z5209 u86 86),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1917 109),Z5986,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2810 u56 56),Z6680,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4326 u86 86),Z7618,(R Z351 u103 103)⟩,⟨Z1376,(R (R Z5332 u84 84) u103 103),Z1376,Z1376⟩,⟨Z2177,Z6134,Z2177,Z2177⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6820 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4527,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1496 93),(R Z5471 u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3454,Z7050,Z3454,Z3454⟩⟩,⟨⟨Z990,(R Z4787 u84 84),Z990,Z990⟩,⟨Z1735,(R Z5655 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R Z6474 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3675,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z995,(R Z4792 u84 84),Z995,Z995⟩,⟨Z1751,(R Z5664 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6488 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3886,(R (R Z7469 u16 16) u80 80),(R u12 Z158 12)⟩,⟨Z1203,(R (R Z5214 u86 86) u103 103),Z1203,Z1203⟩,⟨(R u40 Z1940 40),Z5996,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 Z2868 120),(R Z6698 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4336 u86 86),(R Z7638 u88 88),(R u40 Z357 40)⟩,⟨Z1385,(R Z5342 u84 84),Z1385,Z1385⟩,⟨Z2183,Z6150,Z2183,Z2183⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4548,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5481 u86 86) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6342 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3462,(R (R Z7073 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z7408 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1015,Z4816,Z1015,Z1015⟩,⟨(R Z1789 u43 43),(R Z5717 u103 103),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2589 49),Z6534,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4043,Z7490,(R Z218 u13 13)⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z1987 40),Z6038,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u113 Z2939 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4378,(R Z7678 u88 88),(R u1 Z414 1)⟩,⟨Z1412,(R Z5371 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2237 107),(R Z6188 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6864,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4589 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6378,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3528,(R (R Z7117 u64 64) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z1108,Z4844,Z1108,Z1108⟩,⟨Z1832,(R Z5766 u103 103),Z1832,Z1832⟩,⟨(R u120 Z2660 120),Z6578,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4226,(R Z7521 u64 64),(R (R Z294 u78 78) u86 86)⟩,⟨Z1333,Z5270,Z1333,Z1333⟩,⟨(R (R u40 Z2054 40) u56 56),Z6076,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨Z2989,(R (R Z6784 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z495,Z4434,Z7716,Z495⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5422 u86 86),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u107 Z2270 107),Z6242,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,(R (R Z6935 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z883,(R Z4623 u103 103),Z883,Z883⟩,⟨(R Z1628 u64 64),Z5567,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2495 49),Z6410,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,(R (R Z7193 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R (R Z7444 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1171,(R Z4881 u103 103),Z1171,Z1171⟩,⟨Z1864,Z5958,Z1864,Z1864⟩,⟨(R u120 Z2771 120),Z6648,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z328,(R (R Z4282 u84 84) u103 103),(R Z7575 u88 88),Z328⟩,⟨Z1356,(R (R Z5316 u84 84) u86 86),Z1356,Z1356⟩,⟨Z2152,(R (R Z6112 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6806 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4494,Z7782,(R u107 Z554 107)⟩,⟨(R u93 Z1485 93),(R Z5449 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z6980 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z958,Z4770,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6446 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3632,Z7259,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7346,(R u65 Z20 65)⟩,⟨Z999,(R Z4800 u86 86),Z999,Z999⟩,⟨Z1755,(R Z5672 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6496,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z164,(R Z3992 u86 86),(R (R (R Z7473 u16 16) u64 64) u80 80),Z164⟩,⟨Z1209,Z5222,Z1209,Z1209⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6710 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z365,(R Z4343 u86 86),(R Z7646 u88 88),Z365⟩,⟨Z1391,(R Z5347 u84 84),Z1391,Z1391⟩,⟨Z2187,Z6158,Z2187,Z2187⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6838 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5501 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6350,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R Z7078 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R (R Z7412 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),Z4826,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1814 u103 103),(R Z5725 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4196 u86 86),Z7498,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z5250 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2031 40),Z6048,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u60 Z2949 60),Z6758,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4390 u103 103),Z7688,(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),(R Z5377 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2241 107),Z6198,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6875,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4593,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5537,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6386,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3542,(R Z7157 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z1117,Z4852,Z1117,Z1117⟩,⟨(R u40 Z1836 40),(R Z5789 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4236,Z7533,(R (R Z298 u78 78) u86 86)⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨(R u45 Z2089 45),Z6084,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2993 u124 124),(R (R Z6789 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4443,Z7730,(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5429 u86 86),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2297 45),Z6258,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,(R (R Z6944 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z907,(R Z4643 u103 103),Z907,Z907⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5590 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R (R Z7200 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R (R Z7449 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1186,(R (R Z5193 u84 84) u86 86),Z1186,Z1186⟩,⟨(R Z1869 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2785 u86 86),Z6660,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z334,(R Z4294 u84 84),(R Z7587 u64 64),Z334⟩,⟨Z1360,(R (R Z5320 u84 84) u86 86),Z1360,Z1360⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨(R u60 Z3060 60),Z6811,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4506,Z7820,(R u107 Z558 107)⟩,⟨(R u93 Z1489 93),(R Z5457 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3392,Z6987,Z3392,Z3392⟩⟩,⟨⟨Z979,Z4775,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6454 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,Z7276,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z1003,(R Z4804 u86 86),Z1003,Z1003⟩,⟨Z1760,(R Z5682 u103 103),Z1760,Z1760⟩,⟨Z2575,Z6512,Z2575,Z2575⟩⟩,⟨⟨(R Z189 u76 76),Z4016,(R (R Z7481 u16 16) u80 80),(R Z189 u76 76)⟩,⟨Z1218,Z5228,Z1218,Z1218⟩,⟨(R Z1971 u104 104),Z6018,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2895 49),(R Z6730 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4352 u86 86),(R Z7655 u88 88),(R Z374 u16 16)⟩,⟨Z1395,(R Z5354 u84 84),Z1395,Z1395⟩,⟨(R u107 Z2220 107),(R Z6168 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3195,Z6843,Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4563,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2381 u78 78),Z6358,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3496,(R Z7083 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R (R Z7417 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z1091 u86 86),(R Z4830 u103 103),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1822,Z5736,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4210,(R Z7505 u88 88),(R u14 Z255 14)⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨(R u40 Z2037 40),(R Z6056 u88 88),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u60 Z2958 60),Z6768,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z459,Z4402,(R Z7696 u64 64),Z459⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5385 u84 84),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u60 Z2256 60),Z6216,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u120 Z3310 120),(R (R Z6886 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5544,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6394,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3550,Z7177,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R (R Z7434 u16 16) u80 80),Z88⟩,⟨Z1154,Z4863,Z1154,Z1154⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,⟨Z2743,Z6596,Z2743,Z2743⟩⟩,⟨⟨Z309,(R (R Z4254 u84 84) u86 86),Z7548,Z309⟩,⟨Z1347,(R Z5287 u103 103),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),Z6795,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,Z4462,Z7749,Z512⟩,⟨(R u29 Z1468 29),(R (R Z5435 u86 86) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4666,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1654 u88 88),(R Z5600 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,(R Z7227 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R (R Z7454 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1193,(R Z5201 u84 84),Z1193,Z1193⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨(R u63 Z2804 63),(R Z6670 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4314 u86 86),Z7612,(R Z348 u103 103)⟩,⟨Z1369,(R Z5329 u84 84),Z1369,Z1369⟩,⟨Z2170,Z6128,Z2170,Z2170⟩,⟨(R u60 Z3067 60),(R Z6817 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4520,Z7830,(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),(R (R Z5465 u86 86) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7026 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4784 u84 84) u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1730,Z5645,Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R Z6468 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,(R Z7286 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7402 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1007,(R Z4811 u86 86),Z1007,Z1007⟩,⟨Z1765,(R Z5709 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6522,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4024,(R (R Z7486 u16 16) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1226 u56 56),Z5237,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1975,(R Z6026 u64 64),Z1975,Z1975⟩,⟨(R Z2916 u61 61),(R Z6736 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4370,(R Z7669 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5364 u84 84),Z1408,Z1408⟩,⟨(R u107 Z2225 107),Z6180,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3206,Z6850,Z3206,Z3206⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6366,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3505,(R Z7106 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R (R Z7421 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1101,Z4838,Z1101,Z1101⟩,⟨Z1828,Z5756,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4220,(R (R Z7511 u64 64) u88 88),(R u14 Z267 14)⟩,⟨Z1323,Z5263,Z1323,Z1323⟩,⟨(R u40 Z2045 40),Z6064,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2971,(R (R Z6780 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4415,(R Z7704 u64 64),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u60 Z1428 60),(R Z5401 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u12 Z2260 12),(R (R Z6234 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3319,(R Z6920 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4615,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5557,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6402 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3563,(R (R Z7189 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R (R Z7439 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1164,Z4871,Z1164,Z1164⟩,⟨Z1854,(R Z5830 u103 103),Z1854,Z1854⟩,⟨(R Z2757 u56 56),Z6636,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z317,(R Z4266 u84 84),(R Z7565 u64 64),Z317⟩,⟨Z1352,Z5305,Z1352,Z1352⟩,⟨Z2144,(R Z6100 u64 64),Z2144,Z2144⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6800,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4482 u103 103),(R Z7758 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1474 29),(R Z5443 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z6971 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z941,Z4703,Z941,Z941⟩,⟨(R (R Z1658 u80 80) u88 88),Z5608,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6438,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,Z7241,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R (R Z7458 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),(R Z5210 u86 86),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1920 u103 103),Z5988,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2817 120),Z6690,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4328 u86 86),(R Z7622 u64 64),(R Z352 u103 103)⟩,⟨Z1380,(R Z5333 u84 84),Z1380,Z1380⟩,⟨Z2178,Z6136,Z2178,Z2178⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6822 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4528,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),(R (R Z5473 u86 86) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R (R Z7069 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z991,(R Z4788 u84 84),Z991,Z991⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6476 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3682,(R (R Z7296 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32592 ok32592)
