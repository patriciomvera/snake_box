import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 9396125708) (lf 57349)) (node (lf 8412490009117514285188) (lf 1135030264486920288) (lf 1153040263003439142) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 7084360464600666636328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1130485979774369812) (lf 1925351) (lf 1925351))) (node (node (lf 40133852274697) (lf 3473791) (lf 1153056754067488782) (lf 40133852274697)) (node (lf 7315234853) (lf 1008885487811084304) (lf 1071971073811923014) (lf 7315234853)) (node (lf 12322848423038629232654) (lf 8265060173910305767468) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7315693645) (lf 91269867864102) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 1153040261929697302) (lf 96217938911367)) (node (lf 134702322573477) (lf 95662343831576) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 8265006135112823734324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577872086) (lf 140751985139800) (lf 16577872086) (lf 16577872086))) (node (node (lf 86871553228934) (lf 864790095440904244) (lf 134154915053656) (lf 86871553228934)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 117653516173384) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 9076536749378697986056) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 891789699281633292) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 6420178585559972954128) (lf 972891881070067768) (lf 1035923583015338118)) (node (lf 126458200121538) (lf 1134999473396187176) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315693605) (lf 10403102742) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 89619861930000) (lf 134150351650836) (lf 1138699)) (node (lf 61026049810471) (lf 7896125277042280857616) (lf 9003083073541012045894) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 9297969756748374245422) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040902830) (lf 140754334187576) (lf 16040902830) (lf 16040902830))) (node (node (lf 79724123619464) (lf 878296496611885096) (lf 17181212708) (lf 79724123619464)) (node (lf 31339772796967) (lf 4832280600) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 9298122882434240004148) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338057388088) (lf 140754334679156) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573011789929414664) (lf 117658683621430) (lf 6789149506826970382372) (lf 10330573011789929414664)) (node (lf 499757) (lf 9297969747952281223198) (lf 499757) (lf 499757)) (node (lf 761933) (lf 9298167937122211463254) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 7969876220142187741192) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 107761669537806) (lf 10000375941)) (node (lf 57727112224777) (lf 6420241635954756255760) (lf 936857587298123844) (lf 57727112224777)) (node (lf 12101460469257547055112) (lf 7084360466799689891884) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6912794663) (lf 1704091) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489029) (lf 94560953065496) (lf 140751448211476) (lf 5167489029)) (node (lf 3154452497) (lf 86866250678296) (lf 134154378182764) (lf 3154452497)) (node (lf 102762974726248130400632852) (lf 918829986596061230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 140754334285892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 107213927022636) (lf 12348915768) (lf 1220629)) (node (lf 35737953558569) (lf 123151745351704) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106505241) (lf 1008918473160097846) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652350) (lf 6789068426640514777096) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288081174635470862) (lf 112155286896707) (lf 8781541981979301953572) (lf 1288081174635470862)) (node (lf 516151) (lf 954849988058873886) (lf 516151) (lf 516151)) (node (lf 6375989279) (lf 1130531058946473992) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 114358336978952) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 1153022669206519822) (lf 4764917767)) (node (lf 1044936279962468516) (lf 783705505234534416) (lf 972885278900027460) (lf 1044936279962468516)) (node (lf 114912724082829) (lf 864785691287486508) (lf 114912724082829) (lf 114912724082829)) (node (lf 860201) (lf 828752501791981604) (lf 860201) (lf 860201))) (node (node (lf 25840603766799) (lf 5235040280) (lf 135249997512726) (lf 25840603766799)) (node (lf 16308920467) (lf 1008898681950502936) (lf 1153052360986968152) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 9298113871936450363438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 127557308735592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 107214061092910) (lf 127556637229126) (lf 954862087049461892)) (node (lf 12886417588) (lf 6346436652957855711262) (lf 12886417588) (lf 12886417588)) (node (lf 15034163412) (lf 918839882334961728) (lf 15034163412) (lf 15034163412)) (node (lf 3260675) (lf 108860778528776) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1135019269370642508) (lf 936856485773213734) (lf 1351717)) (node (lf 140750441922744) (lf 9298122870339612098590) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345474265) (lf 1044920335097200652) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375425) (lf 1098953083654602760) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 6789140486433576091660) (lf 1204357)) (node (lf 30239724216359) (lf 783705503086870544) (lf 1153049059096592422) (lf 30239724216359)) (node (lf 1026937276964839618) (lf 92363809013800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990891) (lf 882790749048438804) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605864921497911300) (lf 123158389325859) (lf 7969669061156398088212) (lf 79791760605864921497911300)) (node (lf 103365704237220) (lf 864770298527350800) (lf 8560262136579375169606) (lf 103365704237220)) (node (lf 100949364644899552838074382) (lf 1008900880974069804) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429645) (lf 140754334040102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 783713206245908618) (lf 86866250981406) (lf 1153052356557783062) (lf 783713206245908618)) (node (lf 134702859493557) (lf 963865983540641816) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415315) (lf 963869282075738164) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913369) (lf 1071984265065775208) (lf 7986913369) (lf 7986913369))) (node (node (lf 117658348609670) (lf 954862082686738484) (lf 130857453863016) (lf 117658348609670)) (node (lf 2056371) (lf 7084333437505344225310) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1135023662652096584) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 7969741112153366380552) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 972891878117277708) (lf 2483101701)) (node (lf 57727112241189) (lf 7526983229984559317008) (lf 1107999869891428408) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 7896161319033439420456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 138002669158422) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 79170072240144) (lf 936839991890591764) (lf 11476787339)) (node (lf 131403384971407) (lf 963849490866487312) (lf 1153056757825585222) (lf 131403384971407)) (node (lf 14430134419) (lf 95662746550318) (lf 14430134419) (lf 14430134419)) (node (lf 909417) (lf 138002669535300) (lf 909417) (lf 909417))) (node (node (lf 114358941221000) (lf 92369915920424) (lf 13960003622) (lf 114358941221000)) (node (lf 65424633258023) (lf 123151745204248) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 954868679756480566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 936825697433911304) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560971784) (lf 123158389325878) (lf 9076545771971115532324) (lf 10330573028832560971784)) (node (lf 12953559213) (lf 954849988058726430) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 10402988040) (lf 16980386013) (lf 16980386013)) (node (lf 3473695) (lf 9002893888271801679880) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 127552879132686) (lf 13221666949)) (node (lf 57728185999369) (lf 774698305577123856) (lf 8781541999571487998020) (lf 57728185999369)) (node (lf 7181279307) (lf 7822230229749414133804) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 15570526312) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 95668450738200) (lf 1153049057888632852) (lf 112709673787531)) (node (lf 385041) (lf 963857187447488536) (lf 140753864622196) (lf 385041)) (node (lf 134704470319301) (lf 1135002771931070510) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679221) (lf 1130522267014070342) (lf 7852679221) (lf 7852679221))) (node (node (lf 3556974613) (lf 107213927071788) (lf 17181376568) (lf 3556974613)) (node (lf 3825655833) (lf 1008918473160097816) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 138546787237942) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224555201) (lf 666607518889443336) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999886538786652302) (lf 116561319460936) (lf 972867686713983012) (lf 999886538786652302)) (node (lf 12953575599) (lf 918821190637289502) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1130537656016338952) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 140751448113160) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 114358739632142) (lf 11208302727)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1044942872938086468) (lf 1400875)) (node (lf 121510062301325) (lf 7896071249239915102252) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542568) (lf 972867689868099620) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43432789794827) (lf 116561319460888) (lf 936839992024809494) (lf 43432789794827)) (node (lf 31339638464533) (lf 94561624227864) (lf 1099005860212736104) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 864790088797044788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 138004682899566) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238247673875) (lf 918841538044854318) (lf 135253218738246) (lf 30238247673875)) (node (lf 516157) (lf 756691603649003550) (lf 516157) (lf 516157)) (node (lf 778323) (lf 954868679756595264) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 9127690248) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 117658683621454) (lf 7969885243834116915238) (lf 88255274414891845003001860)) (node (lf 581699) (lf 774711498508697640) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 140747891376140) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522881) (lf 1153056753664835592) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1153011673955860492) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 79169669234704) (lf 936856486981173304) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 864783492264230952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 114359612375060) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 774708755769425936) (lf 101165002326036) (lf 92918464454791)) (node (lf 103365704188044) (lf 918813493921644560) (lf 9076770970644182138950) (lf 103365704188044)) (node (lf 123159329734800) (lf 9298122878036193493036) (lf 123159329734800) (lf 123159329734800)) (node (lf 909359) (lf 138002669436984) (lf 909359) (lf 909359))) (node (node (lf 9346855575561) (lf 107212987547678) (lf 107763145932836) (lf 9346855575561)) (node (lf 103915996881045) (lf 864790088797028376) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 8265060178308352278580) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986683961) (lf 140753058881640) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759301641) (lf 1135006073083625524) (lf 16375513196) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 7895990176750040891422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 963882476215320652) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 9002758780282980319240) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 140751448145932) (lf 4630618117)) (node (lf 31338833174537) (lf 8264852992934283558928) (lf 9002983986652628320312) (lf 31338833174537)) (node (lf 57730333745223) (lf 7084333445201925619756) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 11141341222) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 1008885487811190800) (lf 9076626827968315326484) (lf 1155085)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 1098997070293794904) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1135002771930923054) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 1130531062973005892) (lf 7852679251) (lf 7852679251))) (node (node (lf 10109185075051545919507) (lf 1134999476013858856) (lf 130853024677926) (lf 10109185075051545919507)) (node (lf 93696104730989123407855638) (lf 105558351282200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 112155286896694) (lf 1777753) (lf 1777753)) (node (lf 1711436585126035516) (lf 6124958618387998687240) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 156134677839884) (lf 105557948653632) (lf 828752498637864996) (lf 156134677839884)) (node (lf 16980091053) (lf 864777994706092062) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 747682759421771784) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 7969885227341442498568) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3457387) (lf 17181032462) (lf 1006706695)) (node (lf 101716168335497) (lf 7895981161854204739600) (lf 972891881875374148) (lf 101716168335497)) (node (lf 1679437) (lf 864785690750533676) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 16846274670) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 10939187224) (lf 1153055654958497812) (lf 112711552835717)) (node (lf 532521) (lf 783718697226534936) (lf 9003056061838852423768) (lf 532521)) (node (lf 121510599237781) (lf 8265060175009817395246) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 138001997725766) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 127556503011396) (lf 5704687637)) (node (lf 3825639465) (lf 123151745400856) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1135024762163740726) (lf 6510288969) (lf 6510288969)) (node (lf 141304157438144) (lf 7231799291609604079624) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 123158389325896) (lf 9076843009546522525732) (lf 303139)) (node (lf 1581121) (lf 9298077834343338311710) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 698136016963354636) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359031) (lf 9002983960264349253640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 972855592086077454) (lf 13355835527)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 1098986069003436100) (lf 11611234443)) (node (lf 936861435992506508) (lf 94563235069996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15638233256) (lf 1098968479434702884) (lf 15638233256) (lf 15638233256))) (node (node (lf 81604190059559036492267526) (lf 138549404860440) (lf 936856484699471894) (lf 81604190059559036492267526)) (node (lf 93089501971846011145191444) (lf 94563234840600) (lf 1153055660595642472) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 963869282075590708) (lf 65426915254295) (lf 65426915254295)) (node (lf 974951) (lf 17181573275) (lf 974951) (lf 974951))) (node (node (lf 30238247673863) (lf 954858784151855150) (lf 1704044) (lf 30238247673863)) (node (lf 1414164371881738282) (lf 9297915704756752678942) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827037) (lf 7896161332227578953792) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 17180983304) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 138549404860494) (lf 972891879862108198) (lf 125905692598437)) (node (lf 1630403) (lf 8264916056523206393896) (lf 1630403) (lf 1630403)) (node (lf 1153045214430691536) (lf 882790748645785614) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227973) (lf 7969669056758351577100) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 828739304498331660) (lf 1335435)) (node (lf 127005338427527) (lf 963849490866044944) (lf 936857586492817464) (lf 127005338427527)) (node (lf 98531217785703672605851654) (lf 918826688061177896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1098963531162615828) (lf 7047258181) (lf 7047258181))) (node (node (lf 756683911430455428) (lf 79169333936144) (lf 118757188632596) (lf 756683911430455428)) (node (lf 3154436111) (lf 1008885487811231760) (lf 1153049061244076102) (lf 3154436111)) (node (lf 5839167571) (lf 810743595270570030) (lf 5839167571) (lf 5839167571)) (node (lf 16040935654) (lf 1130534360702631992) (lf 16040935654) (lf 16040935654))) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 127554355527716) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 963869282075574296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 1135006070466002996) (lf 135804116164807) (lf 135804116164807)) (node (lf 7047159865) (lf 138005084799084) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945329673) (lf 10939383862) (lf 17181818990) (lf 48929945329673)) (node (lf 8389140541) (lf 810734799177547806) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1135023662652096590) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 936849886690082824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 936830095883141134) (lf 9463472261)) (node (lf 2751766537) (lf 7084306408210998558736) (lf 140749837271096) (lf 2751766537)) (node (lf 48933166948361) (lf 7822203208151649861676) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 13154607172) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020038157) (lf 1135014318145765392) (lf 1153030366190682132) (lf 3020038157)) (node (lf 8781505959233624260750) (lf 783713199668314136) (lf 1071984268622545000) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 7822284274044454305838) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1098986071620747332) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 878300894926897196) (lf 108863999754296) (lf 12013723795)) (node (lf 35737953558581) (lf 1135012667535654936) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 123151745351734) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345000124) (lf 5534689829625983565832) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 963875879145463872) (lf 9002893903664964468772) (lf 1302559)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 114359612276744) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 9002902895471056437256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3457393) (lf 7969741115451901263886) (lf 1543626759)) (node (lf 128105521160357) (lf 783705503623921680) (lf 1098992671441977412) (lf 128105521160357)) (node (lf 12249124504285601153092) (lf 954857684640120876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1908841) (lf 2097307) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 4832387096) (lf 118757322850326) (lf 918828891648401546)) (node (lf 1466419) (lf 92363808899096) (lf 1098997064119713880) (lf 1466419)) (node (lf 134705007206597) (lf 1008901980485697582) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 1130538759688732742) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 98966046916740) (lf 1135014320024813612) (lf 135253084520516) (lf 98966046916740)) (node (lf 3825541145) (lf 1135023662652096536) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509781) (lf 954868679756546112) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 90169080578056) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 112155421147203) (lf 8560118003799113007142) (lf 1351843)) (node (lf 106115624304824) (lf 1134993975838097438) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025179345) (lf 738675560435449868) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 9003056017858387312648) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 1153049057485979662) (lf 7305658333200028598407)) (node (lf 1417261) (lf 918813493921497104) (lf 1153056757691367492) (lf 1417261)) (node (lf 61028197556239) (lf 1135001672419442732) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772246187) (lf 138002669289510) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 774708756708950046) (lf 1044949472826425366) (lf 87420906365063)) (node (lf 101716973740197) (lf 1135001672419213336) (lf 1153056760509939822) (lf 101716973740197)) (node (lf 52232641372183) (lf 7527136372163099492404) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986896983) (lf 138003205685336) (lf 7986896983) (lf 7986896983))) (node (node (lf 47832447049751) (lf 1008913530592428078) (lf 2097360) (lf 47832447049751)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 9298122889031309770816) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 8560027915313891016712) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 1135023662652096579) (lf 140751448358950) (lf 125906229502117)) (node (lf 46734412161093) (lf 783718698971414568) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1130531059349127182) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 108861046964236) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 130851279847436) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 711647907975200784) (lf 1044926380263669798) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 7822230227550390878248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 10403086356) (lf 1990887) (lf 1990887))) (node (node (lf 40134926016521) (lf 3506559) (lf 82473304375316) (lf 40134926016521)) (node (lf 7315234829) (lf 1134986279256506384) (lf 1098992671576195142) (lf 7315234829)) (node (lf 12322920480632667160590) (lf 9298077842039919706156) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501005) (lf 1071947981182058534) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 89620801306654) (lf 1044917584170647574) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 918829986595848216) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511405016791359471638) (lf 9298023803242437673012) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135805928259798) (lf 140754334449752) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963857191810515078) (lf 107214463893556) (lf 135254426697816) (lf 963857191810515078)) (node (lf 2056383) (lf 8264916051025648255006) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 123151745400904) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1153011673687425032) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359063) (lf 9002902897670079692812) (lf 1089541)) (node (lf 1384489) (lf 6641539514444890226704) (lf 1044949475108126776) (lf 1384489)) (node (lf 117661100425350) (lf 8265060171711282511912) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852564549) (lf 738675561106538518) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 107212047974416) (lf 135249863294996) (lf 1006739467)) (node (lf 61026049777679) (lf 8265060158517142978576) (lf 9076870049835984470086) (lf 61026049777679)) (node (lf 14430150867) (lf 864786790262161454) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 891820488761327684) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 936828446616682632) (lf 783718705078321192) (lf 101166210285606) (lf 936828446616682632)) (node (lf 31339772698647) (lf 112155286749208) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 140754334695542) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560988180) (lf 117653516083254) (lf 7969741127546529169444) (lf 10330573028832560988180)) (node (lf 8389107757) (lf 864777994169139230) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 698134917183275016) (lf 1024093) (lf 1024093)) (node (lf 3359007) (lf 8560172030501967134728) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 108861181181966) (lf 11074117765)) (node (lf 3825541129) (lf 6641602564839673528336) (lf 7969885260326791331908) (lf 3825541129)) (node (lf 12101532535098123517960) (lf 810742495758942252) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 2056400) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 94568939094040) (lf 8781623037976501747732) (lf 5167751181)) (node (lf 385065) (lf 918821190502694936) (lf 17181573228) (lf 385065)) (node (lf 119311307530437) (lf 95662746697774) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 114362498113606) (lf 2007157) (lf 2007157))) (node (node (lf 1677893651) (lf 918828892922937388) (lf 130854232637496) (lf 1677893651)) (node (lf 35737953558553) (lf 138546787188760) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 116553870327862) (lf 5973401625) (lf 5973401625)) (node (lf 210014640521278) (lf 7305577260705321746440) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10551960982613777367054) (lf 112163272884296) (lf 9002902910864219226148) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 963857187447832606) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 85221278842888) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 1071971069651173384) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 936856484162600974) (lf 4765048839)) (node (lf 1044928033423917192) (lf 7895990169053459496976) (lf 8781623064364780814404) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 7527136367765052981292) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 882795697320525860) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 13086867480) (lf 17181098006) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 1134999473395925016) (lf 9076897081329353392216) (lf 1089970077883973778)) (node (lf 9003002018649834406036) (lf 8265105211006091182126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980628) (lf 138004280246376) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116560313360516) (lf 864786796906020910) (lf 13288439878) (lf 116560313360516)) (node (lf 12416614568) (lf 6420223629252828135454) (lf 12416614568) (lf 12416614568)) (node (lf 778333) (lf 7822338327135587500096) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 13959757832) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 116559171977294) (lf 882796793678037030) (lf 88253503491431971867082756)) (node (lf 140750441906360) (lf 9298167906335885885470) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345474257) (lf 85221547278348) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408193) (lf 140746616045576) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 7231862344203410636812) (lf 1335429)) (node (lf 56627600613383) (lf 810727101253746704) (lf 140748629311526) (lf 56627600613383)) (node (lf 954875284410613892) (lf 954855485616865320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925315) (lf 1130511268542185492) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869319544422404) (lf 79169333690384) (lf 675621315213967380) (lf 79791760605869319544422404)) (node (lf 95119165653132) (lf 7822284257551779889168) (lf 972886378411655238) (lf 95119165653132)) (node (lf 123709085556881) (lf 1135001672419491884) (lf 123709085556881) (lf 123709085556881)) (node (lf 68726792233005) (lf 882806692436803640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908614) (lf 107212987498526) (lf 1153056754604359702) (lf 783713206245908614)) (node (lf 101716973625493) (lf 1008901980485435416) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1008905279020531764) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913337) (lf 1130534363923857512) (lf 7986913337) (lf 7986913337))) (node (node (lf 13745439023113) (lf 1008905283517022260) (lf 134155988795496) (lf 13745439023113)) (node (lf 1400987) (lf 783713201413275678) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1135024762163740744) (lf 1663131) (lf 1663131)) (node (lf 3522835) (lf 8560036922513145774088) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1044949472155336716) (lf 4630585349)) (node (lf 3825541159) (lf 711647911196475408) (lf 140751448506424) (lf 3825541159)) (node (lf 48933166964805) (lf 9298167911833444024360) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 107212048023568) (lf 7969822183543728963604) (lf 13624270987)) (node (lf 131403384938639) (lf 1008885487811280912) (lf 1044953874765250648) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 954858784151748654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 893033) (lf 972885282054144068) (lf 893033) (lf 893033))) (node (node (lf 1204243) (lf 92369916067880) (lf 118758396592166) (lf 1204243)) (node (lf 65424633258007) (lf 138546787041304) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 963875879145439286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 8559919828922833928200) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 138549404860470) (lf 1153012775078117412) (lf 1302683)) (node (lf 16980123837) (lf 963857187447685150) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 16845438984) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 9076680864566774104072) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 9530343438) (lf 13221798021)) (node (lf 101716168335525) (lf 7527046280379342618640) (lf 9002902928456405270596) (lf 101716168335525)) (node (lf 15772262603) (lf 7896017206044386557996) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 16846225512) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 107214061027352) (lf 140747421351956) (lf 95117487743109)) (node (lf 368681) (lf 1008893184392282136) (lf 140753998839926) (lf 368681)) (node (lf 117112149942421) (lf 918829986730311726) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 1044943975603830854) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704458261) (lf 954857689941966892) (lf 108864805060676) (lf 5704458261)) (node (lf 35737953542169) (lf 1135019264605519896) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 1008922871206674486) (lf 5973385289) (lf 5973385289)) (node (lf 17249042656) (lf 8781316786604770230280) (lf 17249042656) (lf 17249042656))) (node (node (lf 999903581552459926) (lf 117653516124227) (lf 8781623046772594769956) (lf 999903581552459926)) (node (lf 12953575583) (lf 7822338308443889827870) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130538755527983112) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 8560262102494514708488) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 1071971070053826574) (lf 13355786375)) (node (lf 3154485291) (lf 810727102596153360) (lf 8781695121958818873412) (lf 3154485291)) (node (lf 121509793800333) (lf 8265006130714777223212) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542568) (lf 1044925283906158628) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863536651) (lf 123151745048600) (lf 8560036930209727168534) (lf 43433863536651)) (node (lf 64325255864357) (lf 864785690750451736) (lf 140753058496616) (lf 64325255864357)) (node (lf 1761367) (lf 98960878780468) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 134154378502260) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17044108140551) (lf 95662746656814) (lf 17181491270) (lf 17044108140551)) (node (lf 499763) (lf 756691604051656734) (lf 499763) (lf 499763)) (node (lf 778315) (lf 963875879145553984) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 130851011411976) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 117653516173379) (lf 891803992932794406) (lf 88255274414894044026257412)) (node (lf 614467) (lf 7084324435803647606824) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 10403037198) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 78074720927756) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 8560036924712169029644) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 918813493921251344) (lf 882806689282687032) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 864783492666884136) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130522263658627092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 774698305241579536) (lf 107762072190996) (lf 92918464454789)) (node (lf 1433647) (lf 79170072281104) (lf 1153040265150922822) (lf 1433647)) (node (lf 15034097808) (lf 9298167914032467279916) (lf 15034097808) (lf 15034097808)) (node (lf 7449731119) (lf 1130522266074546232) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 954849988058832926) (lf 108862657576996) (lf 1140973581)) (node (lf 134702322458773) (lf 98960878764056) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 9298077846437966217268) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597337) (lf 140754334580840) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945346057) (lf 105564055535670) (lf 16509747308) (lf 48929945346057)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1135019264605536332) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 1153012773199069192) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 972854492574449676) (lf 2483200005)) (node (lf 57728185999399) (lf 9297870661063897497616) (lf 9076770962947600744504) (lf 57728185999399)) (node (lf 48933166964745) (lf 783720897994670124) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 16845684774) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957195) (lf 1008913528579162128) (lf 936856484565254164) (lf 1140957195)) (node (lf 1071952929991475342) (lf 9298122862643030704144) (lf 1108004269548552280) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 864786790799114286) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 107762542280772) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 135251071254566) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 954868679756480536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 5235081270) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088509751603462204) (lf 8559928836122088685576) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 156136825323532) (lf 107215269199936) (lf 9076626836764408348708) (lf 156136825323532)) (node (lf 1564735) (lf 864777995108745246) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 1130494775062216712) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 8560181037701221892104) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 6125057700878335901710) (lf 1543577607)) (node (lf 128105521160359) (lf 8264916043329066860560) (lf 1044949475913433156) (lf 128105521160359)) (node (lf 59928551710733) (lf 94562832269356) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 16846323828) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 13086670872) (lf 101165136543766) (lf 774698310208405636)) (node (lf 335889) (lf 810740295393411096) (lf 9076843038133824847960) (lf 335889)) (node (lf 134704738771141) (lf 9298077843139431333934) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 1008900880973979692) (lf 13154222148) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 138546787237912) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 1135030259721961526) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248813248) (lf 7969669054559328321544) (lf 17248813248) (lf 17248813248))) (node (node (lf 319523) (lf 138549404860488) (lf 1153049058962374692) (lf 319523)) (node (lf 1441187619047702584) (lf 954849988058923038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 698139315498287116) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408183) (lf 1153040260990173192) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 8781623034677966864398) (lf 11208417415)) (node (lf 15772000427) (lf 9297969740255699828752) (lf 140750642577476) (lf 15772000427)) (node (lf 990906280989769868) (lf 954857684640268332) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723237347941498886) (lf 138546787147800) (lf 936857584211116054) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 954857684640038936) (lf 1153056760107286632) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 1008905279020384308) (lf 65426781003847) (lf 65426781003847)) (node (lf 974935) (lf 17181925584) (lf 974935) (lf 974935))) (node (node (lf 47832447000599) (lf 954870335063883822) (lf 15973613678) (lf 47832447000599)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 8265096213702441074752) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 138546787237955) (lf 1044949473900167206) (lf 99517145063557)) (node (lf 1663171) (lf 9297933724652820332584) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 891797947900542990) (lf 843843) (lf 843843)) (node (lf 3293509) (lf 90169349013516) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 936856484028383244) (lf 1597579)) (node (lf 783718705347707014) (lf 1008885487810838544) (lf 7969885253729721565240) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 92364211814440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149))) (node (node (lf 92368171745412) (lf 864770297587589136) (lf 127553281785876) (lf 92368171745412)) (node (lf 7449468967) (lf 1134986279256653840) (lf 1071965570348187718) (lf 7449468967)) (node (lf 7718215763) (lf 810743595673223214) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 1098979474550980664) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059469) (lf 1134993975838007326) (lf 11006738468) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 1008905279020367896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 8265096207105371308084) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825560) (lf 1130537662861443182) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846101) (lf 13086867510) (lf 135256305746036) (lf 48932092846101)) (node (lf 4094074925) (lf 810734799580200990) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1008923970718318670) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 7969822176946659196936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8781325797102559870990) (lf 10000343173)) (node (lf 7046766629) (lf 756683907067609104) (lf 9076897063737167347768) (lf 7046766629)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 16845930564) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167521805) (lf 89620801110040) (lf 1044949472692207636) (lf 5167521805)) (node (lf 3154485289) (lf 810734797835190296) (lf 1108013065641574504) (lf 3154485289)) (node (lf 64327135043605) (lf 7896071250339426730030) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 94568939175980) (lf 13960151096) (lf 14161207443)) (node (lf 31339772813353) (lf 5235081240) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288983) (lf 138546787188790) (lf 6510288983) (lf 6510288983)) (node (lf 1153060609606779068) (lf 81372987424776) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1288063580368977934) (lf 1008911880586788928) (lf 1153029267752779812) (lf 1288063580368977934)) (node (lf 532543) (lf 9298023791147809767454) (lf 532543) (lf 532543)) (node (lf 778327) (lf 138002669043720) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 1153030365385375752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8560036925811680657422) (lf 2617368583)) (node (lf 128104447385737) (lf 7084333429808762830864) (lf 1107999870696734788) (lf 128104447385737)) (node (lf 12249052438445024641036) (lf 963864884029079596) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 860263) (lf 2097403) (lf 860263) (lf 860263))) (node (node (lf 918828891447050372) (lf 13086818328) (lf 127553416003606) (lf 918828891447050372)) (node (lf 3691421747) (lf 918826688060915736) (lf 140751984754776) (lf 3691421747)) (node (lf 121510330671253) (lf 1135002771931119662) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 140754334302278) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558232961156) (lf 810743601377476654) (lf 17181474884) (lf 116558232961156)) (node (lf 106115288703145) (lf 1008923970718318616) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866687700) (lf 963875879145504832) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 954875276826345539) (lf 828753598149492774) (lf 1368227)) (node (lf 1153027620231151800) (lf 8265096195010743402526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 747682759690207244) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 9076842994153359736840) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3383707) (lf 140747018698766) (lf 1122313)) (node (lf 3020251173) (lf 79170072133648) (lf 972891882009591878) (lf 3020251173)) (node (lf 52232104501263) (lf 918828887218683948) (lf 52232104501263) (lf 52232104501263)) (node (lf 1126030764498567338) (lf 1130522264866586662) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 96216999387271) (lf 878296495940796446) (lf 114359276503062) (lf 96216999387271)) (node (lf 101716973740181) (lf 810743593928343576) (lf 1153056760912593012) (lf 101716973740181)) (node (lf 65426780905495) (lf 864790089736650804) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1130534362850115672) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1135002774548742190) (lf 127557845188696) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 774706002158518302) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 9298167925027583557696) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 738665112927502344) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436549) (lf 1008923970718318659) (lf 8560262118987189125158) (lf 125906229436549)) (node (lf 55531042086981) (lf 783718699374067752) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1071941932995690510) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 13959790604) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1106053) (lf 3375437) (lf 135249326424076) (lf 1106053)) (node (lf 8412526040113556504708) (lf 756683904919994384) (lf 9003056034351061729318) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 8264952085320225423400) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 738675560972320788) (lf 1892547) (lf 1892547))) (node (node (lf 40134926082057) (lf 3539327) (lf 6789077440436839301140) (lf 40134926082057)) (node (lf 59926403915789) (lf 864770298124697616) (lf 1107999870830952518) (lf 59926403915789)) (node (lf 12322920488879339945998) (lf 954857684640317484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389500973) (lf 1130537658029604902) (lf 8389500973) (lf 8389500973))) (node (node (lf 711647915559436422) (lf 864780749256523806) (lf 1153049058022850582) (lf 711647915559436422)) (node (lf 103916265447589) (lf 95662746484760) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 98961281581108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577773782) (lf 127553751580776) (lf 16577773782) (lf 16577773782))) (node (node (lf 117658348609682) (lf 918841538447507508) (lf 17181638744) (lf 117658348609682)) (node (lf 1466539) (lf 9297933719155262193694) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 138546787237960) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3408215) (lf 9076689873965052117004) (lf 872488965)) (node (lf 2751782949) (lf 711647909585862672) (lf 114361558204472) (lf 2751782949)) (node (lf 126457193447558) (lf 9298077839840896450600) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 918813493921603600) (lf 17181081620) (lf 9597722763)) (node (lf 96218744414351) (lf 9298077826646756917264) (lf 1153052359779008582) (lf 96218744414351)) (node (lf 16309199059) (lf 95662343897134) (lf 16309199059) (lf 16309199059)) (node (lf 7449976937) (lf 1130512371275055172) (lf 7449976937) (lf 7449976937))) (node (node (lf 114358941237388) (lf 878297596123529256) (lf 107763280150566) (lf 114358941237388)) (node (lf 65424767508519) (lf 5234933784) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 105557948629046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 76974940848136) (lf 2072827) (lf 2072827))) (node (node (lf 84628054252196339615170568) (lf 117660831105078) (lf 8560036937906308562980) (lf 84628054252196339615170568)) (node (lf 1024061) (lf 86866250874910) (lf 1024061) (lf 1024061)) (node (lf 15101305045) (lf 1130481580922486792) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 882780301003620360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13959806990) (lf 13221601413)) (node (lf 7046897705) (lf 774698304369164304) (lf 8560181070686570725444) (lf 7046897705)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 14496784472) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 107213926793240) (lf 1044916484659019796) (lf 81000834017446539126980612)) (node (lf 4362461201) (lf 86866653331480) (lf 1108016364176457838) (lf 4362461201)) (node (lf 134704738771155) (lf 954858784151896110) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566579) (lf 138002669551686) (lf 8389566579) (lf 8389566579))) (node (node (lf 3556941843) (lf 918841537910636588) (lf 134152767569976) (lf 3556941843)) (node (lf 4362543159) (lf 112155421147160) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 117653516173366) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014103650366) (lf 936830095480487944) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 105014031999119) (lf 13086867528) (lf 1153030367264423972) (lf 105014031999119)) (node (lf 516143) (lf 1008893184392626206) (lf 516143) (lf 516143)) (node (lf 15101321431) (lf 137997836976136) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 1098992667415445512) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 1153030365788028942) (lf 9597689991)) (node (lf 1044936279962468488) (lf 9297942718657935556624) (lf 9002983993249698086980) (lf 1044936279962468488)) (node (lf 121510062301381) (lf 864785691690139692) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047028777) (lf 891802896575283236) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863553039) (lf 116559171977240) (lf 8560027923010472411158) (lf 43433863553039)) (node (lf 1482805) (lf 783720896249823256) (lf 1153055659521900632) (lf 1482805)) (node (lf 9002984002601856041108) (lf 9298122879135705120814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980596) (lf 13959913580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 864786790463569966) (lf 130855172161606) (lf 1237015)) (node (lf 12886417576) (lf 756691602441043998) (lf 12886417576) (lf 12886417576)) (node (lf 761939) (lf 8265060184905422045248) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 118756383326216) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044227608610) (lf 116553870327875) (lf 8781532975879558823974) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 6420241649148895789096) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1071941932861472780) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440961) (lf 9003083039456151584776) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 7305649320498383061004) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 79168461275152) (lf 1153052357631524902) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 963862685005824040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 891797948303196180) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209030) (lf 711647910458277904) (lf 90169885884436) (lf 79791760605869320014209030)) (node (lf 103365704237196) (lf 7896071233846752313360) (lf 8781623065464292442182) (lf 103365704237196)) (node (lf 15034097868) (lf 9298113870836938735660) (lf 15034097868) (lf 15034097868)) (node (lf 1957999) (lf 1130511270958104632) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 918841536971112478) (lf 91270471270436) (lf 783713206178758790)) (node (lf 134702591025317) (lf 1135002771930857496) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1135006070465953844) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986815065) (lf 1130537662458789992) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759301653) (lf 1008905279020490804) (lf 135255500439656) (lf 31337759301653)) (node (lf 2056363) (lf 783713201815928862) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1135030259721961544) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 747672312182259720) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 114358605414412) (lf 1409392645)) (node (lf 2751782921) (lf 7822131135164449013776) (lf 8560262128882793775160) (lf 2751782921)) (node (lf 57729259987013) (lf 6641611587432091074604) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1130537656955863062) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 954842291477438480) (lf 8781478922788425629716) (lf 13624500363)) (node (lf 131404458745999) (lf 1134986279256702992) (lf 118761215328344) (lf 131404458745999)) (node (lf 1744981) (lf 963865983540707374) (lf 1744981) (lf 1744981)) (node (lf 202317522370664) (lf 1130522266879852612) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1543675923) (lf 107213658587176) (lf 127554489745446) (lf 1543675923)) (node (lf 65424633159703) (lf 105557948629016) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1008911876090232886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585663037500) (lf 78074452492296) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1269907) (lf 138551552344118) (lf 7231952429390097743908) (lf 1269907)) (node (lf 12685058221) (lf 1008893184392478750) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 738675560167014408) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1153029265873731592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 130851414065166) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 774698305979777040) (lf 9076689904751377694788) (lf 92919941079177)) (node (lf 13758980235) (lf 8264952087519248678956) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1269868) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 98966985670680) (lf 9003083046053221351444) (lf 112709673787525)) (node (lf 532525) (lf 1134993975837704216) (lf 1044953868054364248) (lf 532525)) (node (lf 134704470319253) (lf 7822338317239982850094) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389566517) (lf 1130531063107223622) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 954857684640227372) (lf 13960249412) (lf 46732801155093)) (node (lf 4362543157) (lf 116553870327832) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 1135023662652096566) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249042624) (lf 82472499068936) (lf 17249042624) (lf 17249042624))) (node (node (lf 999903581552459918) (lf 117660831105096) (lf 1153040262869221412) (lf 999903581552459918)) (node (lf 12819226783) (lf 7896125284738862252062) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 140747891343368) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 972852293551194120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 1098992667818098702) (lf 10134610055)) (node (lf 3154468875) (lf 7527082309176361648144) (lf 1153049061109858372) (lf 3154468875)) (node (lf 990906280989769924) (lf 9298023798844391161900) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 128108541542568) (lf 90170356236324) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43432789794823) (lf 123151745310744) (lf 9076545764274534137878) (lf 43432789794823)) (node (lf 64325255864341) (lf 94562832187416) (lf 1153052362060709992) (lf 64325255864341)) (node (lf 65426915254343) (lf 98961281433652) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041811574325428) (lf 138005085552756) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 30238650343447) (lf 107214061289518) (lf 14497218648) (lf 30238650343447)) (node (lf 516147) (lf 7822176178857304195102) (lf 516147) (lf 516147)) (node (lf 680011) (lf 1008911876090347584) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 134149546344456) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 123151745400899) (lf 8781541983078813581350) (lf 99517413531813)) (node (lf 680003) (lf 774711499716657192) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 738675560569667598) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 9002650696090946486284) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 9002758782482003574796) (lf 1597575)) (node (lf 96218610196615) (lf 79170071887888) (lf 8781532985775163473976) (lf 96218610196615)) (node (lf 47834058006599) (lf 7822284270745919422504) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1044920335634071572) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 878296495001272336) (lf 108861583835156) (lf 756683911430455428)) (node (lf 3154468903) (lf 954842291477479440) (lf 1044943972449714246) (lf 3154468903)) (node (lf 123159329734800) (lf 810743594062610478) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449960527) (lf 1130531062167699512) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973577) (lf 963857187447791646) (lf 13959987236) (lf 1140973577)) (node (lf 6936804533563976614036) (lf 918833285130780696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 963869282075787316) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 130852286480492) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846103) (lf 105557613084726) (lf 2097260) (lf 48932092846103)) (node (lf 4362575925) (lf 810734797969588254) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 8265105227498765598796) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 7231952413996934955016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 1153040261258608652) (lf 4630683653)) (node (lf 57727112241161) (lf 6346436645261274316816) (lf 9003056044246666379320) (lf 57727112241161)) (node (lf 57729259986953) (lf 7527055302971760164908) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 12349300792) (lf 1892455) (lf 1892455))) (node (node (lf 5167489035) (lf 1134996725959720976) (lf 936857584076898324) (lf 5167489035)) (node (lf 1071961176664260750) (lf 756691601501437976) (lf 140751985573976) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 7527136368864564609070) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 138001863508036) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 17181229094) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 963875879145439256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 116553870278710) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606975708) (lf 639585921125171208) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 156136825651220) (lf 105558351306816) (lf 1153022670682914852) (lf 156136825651220)) (node (lf 4362592311) (lf 7822284265248361283614) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 1130511267736879112) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 891787500258377736) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 8781388847497343172622) (lf 2617319431)) (node (lf 128104447402121) (lf 9297933711458680799248) (lf 114362363510852) (lf 128104447402121)) (node (lf 59929625468997) (lf 918828887084285996) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 16510050422) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 105557613084696) (lf 108861718052886) (lf 918813498284261508)) (node (lf 532497) (lf 92362600939544) (lf 1153049062452035672) (lf 532497)) (node (lf 119311307415701) (lf 954858784151945262) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 1098987171132375110) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283283) (lf 1008913530458210348) (lf 130855037943876) (lf 117110136283283)) (node (lf 4362543145) (lf 963886874261880856) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 918839882200711232) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 8559964864919107715080) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 352291) (lf 138546787188803) (lf 140748495093796) (lf 352291)) (node (lf 141300197744825) (lf 963857187447881758) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818520) (lf 10403020812) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424567) (lf 1044909887589253128) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 1153040261392826382) (lf 13355901063)) (node (lf 11745452171) (lf 864770297587744784) (lf 1153052359644790852) (lf 11745452171)) (node (lf 990904631520952460) (lf 963864884029227052) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13355938164705535279146) (lf 891803996086911014) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 87420906365067) (lf 138551552344088) (lf 1153030366324899862) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 963864884028997656) (lf 140753461166188) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1135006070465806388) (lf 47834326425623) (lf 47834326425623)) (node (lf 974903) (lf 1044953871208480856) (lf 974903) (lf 974903))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 16376266868) (lf 30238650327059)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 9298113881832055013440) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 7305649318299359805448) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 1008922877850550356) (lf 114360350244902) (lf 125906229469349)) (node (lf 1728707) (lf 783718697763455016) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 114359612325902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 101164465455116) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 936857583540027404) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1134986279256260624) (lf 891813888537444408) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 954855485617012776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 1130538756333289492) (lf 7852630117) (lf 7852630117))) (node (node (lf 92368641532038) (lf 864780748316999696) (lf 9932996628) (lf 92368641532038)) (node (lf 7449468943) (lf 918813494055895056) (lf 1098987168515063878) (lf 7449468943)) (node (lf 5704933395) (lf 7896017207143898185774) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877742) (lf 1130537659237564472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 1135014319085289502) (lf 130852890460196) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 1135006070465789976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 9298113875234985246772) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338862825528) (lf 1130538762373087342) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846089) (lf 116559171977270) (lf 17181868148) (lf 48932092846089)) (node (lf 499765) (lf 7822230222052832739358) (lf 499765) (lf 499765)) (node (lf 761941) (lf 1135024762163740750) (lf 761941) (lf 761941)) (node (lf 3473693) (lf 7305793433487435923464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 91268994875406) (lf 11074084997)) (node (lf 31338833158153) (lf 7822176171160722800656) (lf 1153055657374416952) (lf 31338833158153)) (node (lf 57730333745161) (lf 8264925065921484406828) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 13288824902) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 107212987154456) (lf 114359142285332) (lf 42334217707533)) (node (lf 3154485265) (lf 86865042718744) (lf 140753059315816) (lf 3154485265)) (node (lf 102762974726248130400632900) (lf 8265006131814288850990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 118759604551736) (lf 14161436819)) (node (lf 31339772813337) (lf 116553870278680) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 112155421147190) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054572732) (lf 6051198663690790535176) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1288081172555022350) (lf 1008913531800387648) (lf 7969885242734605287460) (lf 1288081172555022350)) (node (lf 4228309039) (lf 918821190503039006) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1130522262853320712) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 972891877848842248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 1153012773601722382) (lf 4764852231)) (node (lf 128105521160329) (lf 783705504831881232) (lf 140751448604740) (lf 128105521160329)) (node (lf 12249124504285601153036) (lf 1008900880973873196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 860261) (lf 747687708499165220) (lf 860261) (lf 860261))) (node (node (lf 918828891648401540) (lf 112155286855704) (lf 10067214358) (lf 918828891648401540)) (node (lf 12148170899) (lf 954855485616750616) (lf 9003083083436616695896) (lf 12148170899)) (node (lf 134704470204565) (lf 7896161322331974303790) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 118761215713368) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116560313360530) (lf 878300895061114926) (lf 13960265798) (lf 116560313360530)) (node (lf 105565532881064) (lf 1135024762163740696) (lf 105565532881064) (lf 105565532881064)) (node (lf 14564376788) (lf 1008911876090298432) (lf 14564376788) (lf 14564376788)) (node (lf 3219847) (lf 101164197019656) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 1008918477656555596) (lf 9076626837863919976486) (lf 1400995)) (node (lf 1153027620231151800) (lf 9298113863140357341214) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 882790748511567884) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 1153049057083326472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541666164743) (lf 3408255) (lf 9076870019049658892302) (lf 22541666164743)) (node (lf 3020251149) (lf 954842291477331984) (lf 1044949476047650886) (lf 3020251149)) (node (lf 61028197523471) (lf 7822338316140471222316) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742797) (lf 1044926383417786406) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 1098992668354969622) (lf 96217938927759)) (node (lf 134702591025331) (lf 95661135872024) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 7822284277342989189172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259798) (lf 1130537661385048152) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532435) (lf 1135014320159031342) (lf 14496399448) (lf 118208171532435)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 954875276826345544) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 8781388844198808289288) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 1135024762163740739) (lf 972868786225610790) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 7822203205952626606120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 1130534357884059662) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 118756651761676) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1138821) (lf 3391821) (lf 17181016076) (lf 1138821)) (node (lf 1368103) (lf 774698303697911824) (lf 9076843010646034153510) (lf 1368103)) (node (lf 117111747289221) (lf 864783491727278120) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 828747553519894548) (lf 1892515) (lf 1892515))) (node (node (lf 79790579942186610048679940) (lf 13086818339) (lf 936831195797438484) (lf 79790579942186610048679940)) (node (lf 846771849111306380) (lf 7527136352371890192400) (lf 140751448621126) (lf 846771849111306380)) (node (lf 12322920488879339913230) (lf 963864884029276204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7315497005) (lf 1130538757541249062) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 864777994370547742) (lf 140747555569686) (lf 783705509597364358)) (node (lf 103916265447573) (lf 954858784151683096) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 954862082686779444) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913385) (lf 138004279427176) (lf 7986913385) (lf 7986913385))) (node (node (lf 117657878806662) (lf 954862087988478004) (lf 15570141288) (lf 117657878806662)) (node (lf 1466523) (lf 783713200205316126) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1008922871206674504) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 936839991085285384) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1153030365653811212) (lf 1409359877)) (node (lf 22542605918217) (lf 711647910793822224) (lf 1071971072872398904) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 1008898681950814248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1130512368188047382) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 918841536031588368) (lf 738671709997269012) (lf 13624254603)) (node (lf 131403384971431) (lf 954842291477528592) (lf 1153055658313941062) (lf 131403384971431)) (node (lf 14295916691) (lf 918829986595913774) (lf 14295916691) (lf 14295916691)) (node (lf 909421) (lf 114362363895876) (lf 909421) (lf 909421))) (node (node (lf 114358941237384) (lf 810740302842593320) (lf 108862791794726) (lf 114358941237384)) (node (lf 65424767508503) (lf 117653515976728) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 105558351282230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 6124949611188743929864) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560988168) (lf 123151745204259) (lf 9002758795676143108132) (lf 10330573028832560988168)) (node (lf 12953559221) (lf 918821190502891550) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1130485978969063432) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 8781532959386884407304) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 118756785979406) (lf 11074183301)) (node (lf 7046766601) (lf 7084324422609508073488) (lf 891820485607211076) (lf 7046766601)) (node (lf 5302231115) (lf 810742496161595436) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 16846094424) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 95660598911000) (lf 9003056024455457079316) (lf 95117487743115)) (node (lf 532527) (lf 954849988058529816) (lf 140753461969006) (lf 532527)) (node (lf 119311307530389) (lf 1008901980485648430) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679253) (lf 972886381565771846) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677893637) (lf 94563235029036) (lf 135252279214136) (lf 1677893637)) (node (lf 3825655849) (lf 963882476215304216) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 123151745400886) (lf 6510288981) (lf 6510288981)) (node (lf 1720439936224313406) (lf 7969660047360073564168) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 855771350710796430) (lf 116553870278723) (lf 8560262117887677497380) (lf 855771350710796430)) (node (lf 516127) (lf 1134993975838048286) (lf 516127) (lf 516127)) (node (lf 15101321375) (lf 1130534357481406472) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 1107999866670202888) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 972891878251495438) (lf 10134560903)) (node (lf 1044936279962452104) (lf 810727101388193808) (lf 1153040265016705092) (lf 1044936279962452104)) (node (lf 114912724033677) (lf 7822284272944942678060) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 1130512369127571492) (lf 15638249700) (lf 15638249700))) (node (node (lf 25840603750411) (lf 116553870237720) (lf 9076536757075279380502) (lf 25840603750411)) (node (lf 64325255864371) (lf 810742494416699416) (lf 1153056759033544792) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 9298167915131978907694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 16846028908) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044108140563) (lf 107214061240366) (lf 134153707094086) (lf 17044108140563)) (node (lf 105565532881064) (lf 7084306415907579953182) (lf 105565532881064) (lf 105565532881064)) (node (lf 761931) (lf 9298077853035035983936) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 127552476479496) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 117653516173347) (lf 936857585284857894) (lf 88255274378863047984037892)) (node (lf 565315) (lf 6641602578033813061672) (lf 565315) (lf 565315)) (node (lf 9445746397716005191888) (lf 1098963530625744908) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506497) (lf 1153052355618258952) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 9002749775282748817420) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 864770297587499024) (lf 1153056755678101542) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 1008898681950617640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209028) (lf 878288798419763216) (lf 91269397528596) (lf 79791760605869320014209028)) (node (lf 846771849111306380) (lf 9298023783451228373008) (lf 9002983994349209714758) (lf 846771849111306380)) (node (lf 14027423888) (lf 8265105209906579554348) (lf 14027423888) (lf 14027423888)) (node (lf 909391) (lf 1130512370469748792) (lf 909391) (lf 909391))) (node (node (lf 1187857) (lf 86866653634590) (lf 101166076067876) (lf 1187857)) (node (lf 134702591025301) (lf 98959670804504) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 7896125296833490157620) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986815033) (lf 1130538761970434152) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945346069) (lf 1008913530995081268) (lf 17181769832) (lf 48929945346069)) (node (lf 2056347) (lf 7822203200455068467230) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 954875276826361932) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 8781397851398063046664) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 1107999866938638348) (lf 2483134469)) (node (lf 7046766631) (lf 7895918111459421437968) (lf 972878681830260792) (lf 7046766631)) (node (lf 40136939708425) (lf 783720896786710572) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 11007123492) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 963877532305375248) (lf 9002839851673342902292) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 9298113855443775946768) (lf 1071975472529522776) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1008901980485500974) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 1044942876092203076) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 1008913530189774888) (lf 11140956198) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 918839882200645656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1135012667535654966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585662906428) (lf 6051171642093026263048) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269899) (lf 105564055601216) (lf 8560118002699601379364) (lf 1269899)) (node (lf 16980091061) (lf 1134993975837900830) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130493675550572552) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 936857583271591944) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3391851) (lf 135249460641806) (lf 1105927)) (node (lf 128104447402149) (lf 7822194185559232315408) (lf 1153030369411907652) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 9297969755648862617644) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 15973179502) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 107214463729688) (lf 1153052356423565332) (lf 112711552868493)) (node (lf 368657) (lf 774711497837576216) (lf 8781695132953935151192) (lf 368657)) (node (lf 134705007239381) (lf 7896125293534955274286) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852564533) (lf 108862053908550) (lf 7852564533) (lf 7852564533))) (node (node (lf 3556941829) (lf 1008900880973791267) (lf 118760409858116) (lf 3556941829)) (node (lf 31339638497305) (lf 117653516173336) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 1008923970718318646) (lf 5973385241) (lf 5973385241)) (node (lf 141304157438144) (lf 6789077433839769534472) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8191210140077751713934) (lf 123151745351747) (lf 9003056033251550101540) (lf 8191210140077751713934)) (node (lf 105565935485086) (lf 8265060166213724373022) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348696) (lf 140754333794312) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506485) (lf 8781623031379431981064) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 140751448162318) (lf 11208351879)) (node (lf 11745468587) (lf 810727102998806544) (lf 1071964470836559940) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 918828887084433452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638249640) (lf 1130534359360454692) (lf 15638249640) (lf 15638249640))) (node (node (lf 43433863667727) (lf 123158389325848) (lf 7969822184643240591382) (lf 43433863667727)) (node (lf 64324987297813) (lf 918828887084204056) (lf 9076897090125446414440) (lf 64324987297813)) (node (lf 48934106488855) (lf 954862082686631988) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 138005219770486) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 954858789453594670) (lf 15570960488) (lf 47830836387863)) (node (lf 417835) (lf 8264898036627138740254) (lf 417835) (lf 417835)) (node (lf 1558297154291384394) (lf 1135012667535769664) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3514795) (lf 135249057988616) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 123158389325902) (lf 1153030367398641702) (lf 95119098552453)) (node (lf 1614019) (lf 7527046293573482151976) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 747682759824424974) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195205) (lf 1152999579327774732) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1153012773467504652) (lf 1204363)) (node (lf 127005338443943) (lf 954842291477086224) (lf 1153029269094957112) (lf 127005338443943)) (node (lf 56630151028807) (lf 8265006128515753967656) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349))) (node (node (lf 79174032212100) (lf 878297594512916496) (lf 13959856148) (lf 79174032212100)) (node (lf 3154468879) (lf 963849490866438160) (lf 8781695123058330501190) (lf 3154468879)) (node (lf 1728595) (lf 7084360467899201519662) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 138001058201656) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 1008893184392585246) (lf 118758262374436) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 98961281417240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1008905279020580916) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852466233) (lf 138004682096748) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759285257) (lf 4832387126) (lf 135255903092846) (lf 31337759285257)) (node (lf 532541) (lf 7084360459103108497438) (lf 532541) (lf 532541)) (node (lf 794717) (lf 9298167931624653324364) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 7305739390291907379208) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1153049057351761932) (lf 4630814725)) (node (lf 3825541157) (lf 6420223621556246741008) (lf 9076843020541638803512) (lf 3825541157)) (node (lf 57730333745221) (lf 783720898397323308) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 16845832248) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957189) (lf 1134986279256612880) (lf 9076689878363098628116) (lf 1140957189)) (node (lf 1071961176664227982) (lf 774706000279355416) (lf 127557308350568) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 864786791201767470) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1130534361507938372) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 107764488110136) (lf 14161191059)) (node (lf 1515577) (lf 1008911876090232856) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 117653516124214) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609606975676) (lf 9002650693891923230728) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 156136825651212) (lf 954868679756505152) (lf 7305793448880598712356) (lf 156136825651212)) (node (lf 4362592303) (lf 7896071241543333707806) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1130512367248523272) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 8781541966586139164680) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 1153011674090078222) (lf 4764803079)) (node (lf 101716168319113) (lf 6641611572038928285712) (lf 1071971073677705284) (lf 101716168319113)) (node (lf 59928551661581) (lf 94563234922540) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 16846340214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 4832124952) (lf 13959872534) (lf 7527046280383705464964)) (node (lf 11215908652483279650832) (lf 864783491727163416) (lf 1071975465952837720) (lf 11215908652483279650832)) (node (lf 134704738771093) (lf 963865983540903982) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 1130537660177088582) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283269) (lf 1135001675037114412) (lf 134153572876356) (lf 117110136283269)) (node (lf 4362543129) (lf 1008922871206674456) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 105558351347776) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 675614718144200712) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 138551552344136) (lf 1153052357497307172) (lf 417827)) (node (lf 141300197728441) (lf 1008893184392675358) (lf 141300197728441) (lf 141300197728441)) (node (lf 193520556802136) (lf 16845471756) (lf 193520556802136) (lf 193520556802136)) (node (lf 3506487) (lf 8781695088973470040072) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 8781695092272004923406) (lf 13356032135)) (node (lf 15772016811) (lf 79169669480464) (lf 1153055658179723332) (lf 15772016811)) (node (lf 990906280989720716) (lf 1008900880974020652) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040943819) (lf 1130512369261789222) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387275) (lf 756694358199435294) (lf 972891878788366358) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 1008900880973791256) (lf 140753863868524) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 864790089333997620) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 1130531064315183192) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650327047) (lf 1008901980485607470) (lf 16510484598) (lf 30238650327047)) (node (lf 1548459) (lf 774706000950558750) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 8265105220901695832128) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 1135023665269669972) (lf 1071971071664439334) (lf 99517413499013)) (node (lf 1613893) (lf 7084333443002902364200) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 138002669092878) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 107761535320076) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 7969885229540465754124) (lf 1597587)) (node (lf 1035920284480454790) (lf 6346391609265000529936) (lf 1153030368606601272) (lf 1035920284480454790)) (node (lf 127008023044231) (lf 1008898681950765096) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637))) (node (node (lf 92368641532036) (lf 864770297789153296) (lf 130851816718356) (lf 92368641532036)) (node (lf 25841409253391) (lf 7822338300747308433424) (lf 140750776795206) (lf 25841409253391)) (node (lf 7718232147) (lf 8264952088618760306734) (lf 7718232147) (lf 7718232147)) (node (lf 16040935598) (lf 1130538758749208632) (lf 16040935598) (lf 16040935598))) (node (node (lf 114908697043081) (lf 774711505823563816) (lf 135250937036836) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 105557411676184) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 8265105214304626065460) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862694456) (lf 1130538762775740532) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330428896601853558792) (lf 116553870237750) (lf 17181884534) (lf 10330428896601853558792)) (node (lf 8389107765) (lf 8264952079822667284510) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1135030259721961550) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 936856483759947784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 101164599672846) (lf 13221568645)) (node (lf 57728185999397) (lf 9297915697060171284496) (lf 1153056756886061112) (lf 57728185999397)) (node (lf 12101532535098123534404) (lf 810742494550982700) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7986798631) (lf 16845946950) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020005381) (lf 92369915805720) (lf 1107999867475509268) (lf 3020005381)) (node (lf 385069) (lf 864777994168942616) (lf 130855843250284) (lf 385069)) (node (lf 102762089264516544363790356) (lf 9298023799943902789678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 140750642962500) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 94562832375852) (lf 127555697705016) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 117653516124184) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 963882476215304246) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652382) (lf 6124985639985762959368) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1288081174635470870) (lf 1135012670153392192) (lf 891802893421166628) (lf 1288081174635470870)) (node (lf 4228309023) (lf 86866653675550) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 1044920334828765192) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 1044949471886901256) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 828740404009959438) (lf 2617434119)) (node (lf 828755251310133384) (lf 7527055287578597376016) (lf 8560262135479863541828) (lf 828755251310133384)) (node (lf 114912724082885) (lf 1135001672419295276) (lf 114912724082885) (lf 114912724082885)) (node (lf 860233) (lf 1130494776941264932) (lf 860233) (lf 860233))) (node (node (lf 1171471) (lf 112163272884248) (lf 130851950936086) (lf 1171471)) (node (lf 16308936883) (lf 963862685005709336) (lf 9076870059731589120088) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 8265096203806836424750) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 138003206504536) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 95668450803758) (lf 118760544075846) (lf 954862087049461892)) (node (lf 105565532881064) (lf 1135030259721961496) (lf 105565532881064) (lf 105565532881064)) (node (lf 15034163414) (lf 1135012667535720512) (lf 15034163414) (lf 15034163414)) (node (lf 3227907) (lf 107761266884616) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1153022670817132582) (lf 1466531)) (node (lf 140750441922748) (lf 8265105202209998159902) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709890961617) (lf 114359612309516) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 1071931485487726600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 1153052356020912142) (lf 22541666230281)) (node (lf 3020201997) (lf 963849490866290704) (lf 114362497728582) (lf 3020201997)) (node (lf 12322920488879339946054) (lf 7896125292435443646508) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792478797) (lf 1130531060959739942) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911371) (lf 878297595452440606) (lf 140751448227862) (lf 96217938911371)) (node (lf 99517816152213) (lf 864786790262095896) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 7896071253637961613364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577872102) (lf 1130538760896692312) (lf 16577872102) (lf 16577872102))) (node (node (lf 118208171532423) (lf 98966985687092) (lf 130856380121176) (lf 118208171532423)) (node (lf 1564843) (lf 7822194193255813709854) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1135019264605519944) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 9002749773083725561864) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 1135024766928781398) (lf 8781623047872106397734) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 8264925063722461151272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1130538755930636302) (lf 1876131) (lf 1876131)) (node (lf 3375433) (lf 127552744914956) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p34658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5760ae800902c50f860ec803d0c620c3412b8202813f0f8c1b983e0813b027c002809ca7ef0124205475d8952007c00885290a4e1944212475b80061d743ad53f58cee113a214c07508514fce2e993f18e8a1e5698688388a47218c3ca442987e2148c3288428a7df18ac204466b8c5a093c33553ed83b6094c10f53eb8c36079a9e9c3f127a54fa6289842689b3132426c858ca7cf192410f5229a7ce4884911870d24514f9e9f392ab0e224aea9f3c7190e1e4aca9f2c01703054f8e099818688470fc421153e187de07640258020a7bf128c2c653dd84de0a1a3c6c8690f1937ee6fe8dfb0b194f6e319804b08191fce41b87f2a7b321a43d853d78d6a1c0a211c51508454f5632393c8a7a7145421353d1826a0e429e7c0470626057a3dcc5130e051d9e3b387b8815f06bc05753cd815604129e5c3f108454f261f88424a78f19349e2c65505614efe1f893bea78707bc01047718f5a174c3b88844a76b168c2cb8c928f474ed43d153278d1a0ad23d4c76d0f51204e9938812a783203443553bf8caa10929dec653043d4eee0ed8220a77304e40c053b7826606029dac87b10714ece13782b4a76316ac27053af87e210a29d6d39b0ba54eae1f8865508514ea60ed865504411e0e42e8782901b21ec406478f90a61e3a9d3c5a708dd4e962d483af27471c9439d53a190d21fba9cfc655043d208e43d8822a73b1e6441d476d8eda204a9cdd319107520a64218828a7331dac41347d79052210c3eb537d8fe620dc3db4bf98b5e11d251dc3a926e5211e3e688630f351dce13793568edf06ac0d781048d43122c350876f108e1d244238a3b14ba330c1698bf9260e1dcc64c4a3b878a1a4416482c315262a6c51d85bf260e4df2423d399108e2a129ccc2d5058e29729cbc6cd073e1cba9cac33707b14e4e325938d0dfd4e46325869890f321e443d87c8a71f09bc1584ceb8c8a199a4d7c26f03e20a22450c6290dca180c33346718bee1bfa337c66f0bee19c23b7c9af0e92122c450876f19d54e3630186090d311e7e2fb85f90d311dbe1ce87731b0a168c9af887516761dbc0a4879f03694e262df9320a67b4c0443a4773873a16fc347933d15362d0c69d814907821d1443c88810ee61db43cb8813036a06c42b3811309094cf61ce85a326be21ac43a87730ede21e43cf81b502924cf2675ca6b1a0a34342df868f0b460e941678c43075233ac1e0874510f21dcc9a5c797268f06dc9a2c0b126e524ae32586fe9143122c4d7874911420e941d08c7926b64d12450c9af074e1a8445083d890ab21e443d88549143169c2ee85e509161a844d7874906b624ac9c49345266e21ac3b9887911424e1a9a2d3471535228634785bf0356073407f935501be22849a382d3266e302443583c10ee621e43a2492b874e1b0c9a281ab0396073407f935501be22849a386cb271216fc34782d3125624b46048c1d07824e0c3a2802110fa04ec3b4934aa717190c337534785a630829a2d345153636145e3934726254d169c4934526fe4e1a9c4ca9305a6306a9a2c5a326864e1c43c87730f2e06dc058937316f64c4c9a28a48a70f1a3c2df93770e8a1bd49c2c3c717494e0e0ab840709d121663b68858a6870e849a153818e864dfe986886aa6fb1d14535937b90fa4de698c935ea67b4cf49bbc5bf0d1e1cfa9b1c3a907b14d7e1ce9362a67b1bd459048a195262a6c2df868f11421cfc37a8a7691430e9445088a310f24c243b9868510d6292499b83a926e61b0c365846701a22a5426f84a700414cbe0ee81df072126be3a686a10916177499e8a85265e06ac0e581cd01fe04044d989af0e4a0b3c63083b104de0a249b98391008604e4010533d872e122c9ba933d05a20b549af834d0b7e0eec3479371a6e20f4a9bac2d515254dce137828ca6e34c0c3a2536f8e161c2489e536d889a16329b5c37705614da639283b10e794d9e384870722f54d963b987d106614d8e2d186cd0e5d4d8699d83d2a6bf122c535935b14754d763f1879990de1e629adc3ad04de4d660f68288a6af07b41d68286a6ab04040e653538276072a3e5c86f0f954d461f983f50b194d3e16d82f4a69b1264280534b8b461e644369349836a1cbc0a086c309c54d1e6c280e3178d4d165bd80e318e14d0e2d186850e614d0613783ad07214cfe2d181b4a67b0b3416a8a48a6774c643f15339952603bc51353378b461cba99ac6290ccd4cce317840ea6631ebc3ddc8670f751a8624586a115260ecc34785bf0e8a21e43b987e126620f245428a77068a0e5c1e95331952629741638a850796289c994c0ef26251a8616a93288d3f1a7c30086a0a6534ca499783c926614ca60dc83cb26514cc699882c917154cc608582c919854cbe6ab8bb10217038c98941098212003c08547e98ee21fa2996c6910dea1d02995c68f0b7e1bd439f532997620f34423c2c919651d663ac88470be94c9e42d8880a64b1a44991c5c30e894c863478744a63f04cc010531d8356073298dc4a309c54c66437886ca62f1f8498ac87b0f454c4e2e0868f078e1d14988c1c1261f220c3d5c8430f554c3643d8878a61702c4146530990f222043b9876d10d6204c398856709094c1e1ad83a707b14c161d68288a60721e443d87e0a6031dbc3cf52ff8b66174a97ec597072e06d22ebc44b08d917562eb85630ba9) (ReplayFast.packedGroup 6 0x19d642d86749013216c404480390b6200a3e6c8630f9920c643788308f1721bc3c5437190de0dc2403c86f100d205643d88148fa321ec3e8476190a61d823c0c8690f011d5e43387568ceb214433a4831909e19d22fac84d0be920be42585f4905b21242fa456f906a15ba415c82f0add205e418856e902b20ac2b747db906615ba3c5c82d0add128640b84a08ec3205425043718fb60dc2098c78b0261000e3b080028ebf1d7c00147578eae000a3b1c76300051d963b28002a9bb193421054638ab2518aa44c06329110c7e1f8831ea8a70764a2946c18e4e1b020f3c62103cd509e1fa94268833018c20c53f587e64fd20b1c72502c54fe62e093f8a7ef0fbc9fb536387924d8a211c07508454fbe1f793eea7a701d49e9466b8c9219aa09fc1ad027d08760ed821c889f0fcc227420583b20812101c1d9040507fe0ec81fe84030764100421b83b6086a205c3ef081510461f784108cf71ca433d47398e4a1ce239bc7250e6d1cd6392873485c7077c17144ab87ea12aa0fec1d903f907260d581c8839f06ac0e741c78356071a39ec7250e794cde1d29336881b0fbc206440987de10229f6c07327d94ea603b93a8a7b70fbc9ed53698b5e4da2a6dc467081953661b183a706c9535e010860504390a46251852485170a2c1bb8290a9ab01aca69c64d2791109e1f88513084d534612894cf80d2087e0ed864f043d5336172815e8f8b1f7c3e254cb889a11caa64c64b0df9531e01f9472a98b02ac08353f38b6a4fcaa61c007020d4ef60ed93bc903721bc40d54bd85ca054a9d5c3e92979136e03b93aa8997136c26554c183a60a8c107440187ce1002108c1d3042152fe0888088a97b13bc20d452d83a614b2a5dc4d50ab9209e2b7882710c620baa5cc071275d52de08b8088a96b194c37e54b3a852021a28cc51f0a3152c63e285f50fbe2132a4bc075292d131e263858ca95f01c4a1c546b80be51aaa56c5ab09c552ae323842587e201ac212478790ce1e1aa34c057031604b419684fb28d25222a54c03b0135522e31584d529151f6643d87d906e1529e323945ca94b0c8ca4454a38076025a9f3c6b50dfd4e7e0ed939e89d3076c9f344e589ca15cc27454a18c52503a207c3ef081d527e3228668a93b0ddc157549b8cda17ec37e54998c92095497142fb860e0bec1c8408d83a602320bdc12d02f5525e32393d2a92b0a4c083547da8fa1fea235c46b08c6163228cc5190b194fa61f8864527d1524e0ed821ea923191c971c62b0cd9023e0e98055011b18fc9714001811a0004047548f87ce00ac200548b87de522aa0ec7990f491fbea0e87eea91b074c31f832d0421522e024840ea913074c3208210a7db19249f6548787de18ac207548587d218f4276841aa907001400a862f09a6103a3fbc7f70322219c3ba808aa90313540ad547fa7421fe2a3ec8370f8551ee2be846c8a231444285858c8a5b0a6c107452b8a5615ec29653bf80ee4efaa3cc4a30a5151de31784d328254cce1f79332a8eb18f427d841a8ef720dc3bd547380ce026a213c65100d6109aa36c6290cd921760e9946c8f1321743c45471801200140c0546f800a060aa36c63900be0842210c3f1084151ae0e9812d031a0c8c108946982f61f043c8c8530f21519e12e809c863f01c4212431b863e0dd418d5465a61e06faa31c5a528c317142f4539f80ee4e7aa2fc5c90a5151763158666831306248488199227906260cb819d213106160c48011030908fe11f945d223208f489f545d84820924887423f9ece3d7411f8f58a8b7467489082ef214951661ac83551621515ea2b9099227a063486c5457a8ae42440ca9082a8af066c0c790d28ddb04cc0ac46e78dda17ec37354558d9a1b446ba54538c660812265c4cb0b19514605280d2839b0de41b985c70399513e2d4874ca89b2afc55d83391579512e0998182a89317dc2fc869aa0d70394349906a83cf0744017828503cd511e05281028e0b1c943a747018e02180c382535383564d4c2c6422183b6194c110544587924ecaa21c10704e20294147544186fe0a222f8c3ef0b4a169c20845ef8be215c42f747dd910a0dc43f587dca87f0cc443f87d590c61f52a1ec5c70bd150ee05280d48d8312943605439814a0412a1bc1dd04e20082a1ad30702b150ce3218698a5c70c94108523b87920f6220cc64107d21062919d23b0e2a1c4c919523ba4761c6497154318c9a1a62a17c3e900c6106aa16c05500c63ee2916c70b0e1248b2a15c04902b550a63dd8774a84f04ec28584aaa84b0a4c34f5423a84629cc3658a70a8471b343688aaea843130ca09541f81121ec63d8941d90d21dda3e3c85d0f8d506e0088017020950663838eeea82f09bc1575415897a21c440ec8631039504e1f7803f081d504630987270d761632a07c6430cd121b61a483571a49218600187af10ce1d5a0f5c1d126fa07aa3b4c86d0ed220ec2e8476b8ed621821ffc3e707fd503643387f6a817502c89682252231502e11d822f221950260e881e6a80f019c04b5405855e1a72a01c6430ccd4ffe39393fea8031e0c3d953ff8d6e16329fec26f0152040a06ec6df0e71036606c800701b94fee1df816d037d4fe61e180ef0381210636d86d50c251f9e379873e8d170e8c34587308e77210442187e6839706ac0e543e3a7321e9a0b1c5af0e75)) (q (ReplayFast.packedGroup 6 0x1d249d1564f8b3e1cc2b26c6f505b61f743a1564b84f60bc2b24c3a707b9591e1d395a6ac8b1c7cad68742ac8705e40e1c747261e070a993c0df264d56562d29594ac8321fc438959f0ac61cc2aeac6f5171657543488740ac7f4c349c4468b8b3e1a2a22ec44708b958f624c85350a0158ee2ae96398b8a17b2b1bc3bb2c0716ecb01563587761d0ab19c8772b6d58c64148500ac5f4c34b16c5b52b3d58ae37a871eac5316f49869627878e580a9c0c5bd078e1bcc9c095b6ac4b122c2d385e8ac3b032cb0e5623a61a4c862e083c7264158863248666ac3f1a443a2561d818e0082b0dc48b019e57bab0cc86b261a585e2e1959eab1f166c38f958f0e5d1f7e3ef8458ac2b122c0678128ac27111c22c485590aa1ab2b08c4470d1e1212b07c207065d57f61cf95fcac1b18bc206560b90d620342425609894e04fab03c0fb055d581608f828c90cb1fa443256038de61d0ab00c86b272d57fe2e080ef038557f617a87cd10e21cbaafdc3a92b4d57e62518526abef1b0c18c55f585b61bd4104832f0faa21fcacf55f38de634de37a8d36abe3111c24255efa99211caaf6c59f0d0657ae1d28730abd301bc01055e7891e17baaf2c6cb0d9a341aaf1c295065d5786032810cabbf0d2437a959f0d96153cad755dd84ae562aaedc0cf051957662cd9396abaf1bd419855a98df60b6cad455d5878a0f1c5c555d38756569aaccc3cd2b31574629d85d4ab9f0f1c9888742ab9b194421055cb902611faae4c5bf088e5702ae3c6970e8956d6ada847eab8b05240da55c390fa4c649cb55c18e8a204c24255bf851a02b433c844eab7b51041ec55bb8dea1b2c2df83c10e864dfc99b55b98b361b2c39755b78d964cdaadac8130e8d56ce37a92f8ab634dfc39755af8e3e56b63b5887e892f125c3c547db8fb6220aad5c81d097956a63ee8746ab4f0f241ef55a587920ad2262c4c50b19568e37d8742ab434c34acfc3c10dea1d0aacec57b09bd56562e29594ab37563422d559981fa216aacbc5a50bd556562ac85eaab2703f415a5591840e0ac2ac7c76b10e1067eabf819eab1b20243ce558b807a026a414c8291105562632884248fbf1f7c43a55878c6207faac2c8710ed61c8aac1c39f272e052443a930103695606227858caaff1e643c95567808e559aabec4d70dcd55ee02381fcaaf318b40ff557780ea4f2aabac6272a4d55ce50a8a0901de280aab8c62d2adf00f4100556d846e549a938c6290c5649c2ab5c051022a021a98fc06d263d55a6320820ea83f549c08b941ea9ff01bca7f53cf89ae4f3aab3c13702b1000608b8000aacb01c4a6954e9897653a2ab1c63310912146037885085d301d429441e385d2078aaa4c6332a9155863d881e8aa83011caa054cd8c4e5332aafc5c926395576316940eaab71ae4171555980e6524aaabc0470c620c4c1015555808a102a290c521275d186e30d9526aaa718cc0258410aaa3029c9fa554f8fc60f4aaa6c02b0115552e30485f90dd152fe0128051297d5526025840e8a1b1434283858caa8f117c2c647b58f6a07a2aa2c4d527ed550e3158848a66701249994849808a212240bc45d1012205a274c24f09d114b631d852caa830964316953f8616080aa9ec07727a954de1759536aa7701d49ea55398c4e0ffaa9bc62503d154d6225867aaa67191c18f47b58f6a054a3c7c78f0f8154c6111866e8cdb191c336552f8c9219b2a96c069013554ae3ab877f018954a602d933129c9549e017827f2811549601a82e903d1548e02f8323042154863188202aa3f17dc9e4551d875a4dcaa8dc0cf08e154661e49306aa2f15ec2f45515806e189ca8882e90fea1d9c0f4551380c619042965511896e1002a87c62728124df4200550d8c66080aa85c3a907b254261bf828caa0f18cc100550580ce02523dac78f0f69540e1918c0ca99b00dc20081e9095a533223bc639046a083a238c4710aea11daa4ad4952a03005c0c354958c82018c3dd9495041d53fe15594fd8c9e4eea428c2ab10a1131e26884c6a75701849d553d78ca64f5aa7dc4f30ba21e2c41d54f984ee184aa7bc6f3169d53d61e583dea9e71e1c07854f18b521cd2a77c3c907b953b62d3846ca9d7055409f54e98c461002a73d4e7178605b469b54e782e605bc5d254e58532083a3afc255013503ce3af80f2a9c700fca70c62b0819537e2be85eca9370f2c0e3487b864621ea8d7c6452935468666b81791951214e537834d15111e2642991af045e46823afc7890ebd536ea3f841aa99315f42f447ad8f5a15baa52c5c703914cce26e9332a8eb01ac9e553eb80d62132733ce651cce16329c1c7630f854d5629d8555167d48b602d82990c72083a8d2c64d275d21ee20c886fa8fa5222434c40d09cd219e3cf940290c74e34a64485b8b8e4c72429c24504564692428c64f0439213e3c78002909b191c9d7484b8ca61bfa424c3ef29b5210e1f49474906f018ca5248358e0e48b2419c1d127d5037639280dc8fcf16ec3f3480b8b564e0a0f2c1d103c9078e0e881e283d307440f443fd87ce0ff2201c3e70805084e0e98212841b074c106441b87d2106a107c1d3041d1fae1e69354883b0fa420e41318fd604c23d6c7eb0f591e863f587a08fb7210c3ed47df9086202a3b2c7df0ec91df63ef877c8ec720dc3b147fb906e1fea3c2c8370f09) (q (ReplayFast.packedGroup 6 0x3abc2188eaa9bc7378c7654de58bfa17fc01047798ef238e26f1c42b1de9078e36981e287fb1fbc1fe4de180aa52cc2964ddd86f20e041ec4ddb8c8e199a6ecc2590cdd370e6e182c7057e291a6e9c5971ba34bfcb1188389b8729041668a5a9b4750040624c6f84a619ba5f3c38b070206bc0d5810d278a0c7a4b4c115022e374230dc23b0c35250e02b841a926b07dc143489580ae08f444a48fb846222560ce808a8f6318aca9746d38f62021a000c0011c99090e029818b010d048e0518113018900061bc838b051a225447d80011b52048c01f8e390af2162c01f8475007600f414184570486115c2bc858b08ea0de41c394d318de38342168e150c864cd418e86d30f0309743374243a9a631bc12187799c7a10b47244243807e00f401d87790c86090ca36477986f215e41c38587063a139c622815118f9090e01d803d06f20e1c12e8aef062a052462241239b4600fc01e803b1bf61aac6f082431ba637646ee83790af20e1c2c38de7063a139c4a140019baa0004011c6ab1c91000608b828311f62254011837907160a342c58579070e00040f081d10c4208e4a9387af0f6e1dec121893508e6048c1f48057283e021c2178ea71dd6012418e8e1105de311405a81430ead048e2c5857908e6090c11c86212a4e1edc3bd87af03a2190c08b828300f6008c1bc838b051a1de40438969024655943c049698046292c4498ddf016a01243ab81431c211de60288778926b000411c86212a4e1edc3bd88fb112a008c0d781ab27aa25a4a0f94bf00ae01546f989351ce925a612186430f0210bc219896928ba3aaa4b4c5790c86162ca2e84751d7e179424647818af20de439e82390c42549c3db87f30506008c1c5828d1daa162c2bc945d08ea3a8c22b84030d96320a3bccdf52aca3b0a10ec64328b9000647d8283112a0de41c5828d035a06bc000821d27c2011c0f9825904861b4e2bc858b08ea0de42c3873d09ce1de46228c8318fa1b4c0a88e188ef3115c7458eb91c120bb43418c4e843b0a0c1bc838b051a15e4121873d1ce20874321807b0b1615e43bc945d08e91de6641945d0d9a1b2c0268c4502ae31f2121c62928050876321845728ba398a000c001050601ec47d837907160a3410e969b2942190c2c583790af21cf45f9868317de4b8c23a421daaba23ea000c8fb112a0de41c5828d12d21e04aae8643043a0a4c1218337022e0a0c1bc838700021de4a5087c7062e0b5c1a68be68f0323ec1278781035e06ac49ac2ab02191e064b48117050622540118ded222a028c49a87770f02370c062493580a2090c0118089126a55aa6e1c07b08a2048424749698cde093c1298e60928712ec1778c488003045c011858b0b0215e42c389430112000402b8053033a399c71194971cd1250e08b80230b1616042bc8587126a55ac0438ded00ae54cc7334935832e06740c88e051cd2388c02494971cc610bc732417b80a6062c0bd492182861d8a47dc6a71c9d22561bc838b051a06b40d796a1112a07649f096a3004223ec49082831b8524862bc858b08ea0e2c1c08de31e2a24841588e810536030c4b44921849e1aa478248fb9c9a0de41c5828d0af2162c0d781ad112a4f8423a81d900420784b5083812d320ac447d4895ad420de41c5828d035a0e040d78ddb1bf6250c49a82b50562076c01088951242370e3538de492430fbc22b8e38912b37ec6f18e6d01762254b4e8ee51e0a047449082391b8524d66fd81ad035e24d474188fb1e2a39b414d8e8103b60084302969d043a3c14111892091f724d40d781ab021a06b40d78def03b600841f788fa9d0724d40d781ab1bca0a740868dd09bf737ecb4b8de29bb75a841bc838b051a162c0d683810af206bc23a83ef0042076c15896a51bde24d46fd8ddb1bc537ee13f82831cd937be6f7829d05323a0a6f7c58b0b0215e42c38def053637eab52c1af035604326edcddb1ba2376414c828112695a8e0d681af040207642fe8020ad4306b40d7969f00423ace3028eb2ad3f181c30686989be30ee41e94943835a06bc4a189450041377e6ef84571d4d23ee0d58949128a23ec0778df108ae3742b4dd69b044a08e46d8569b9cba08b46d64ecf8c0e17fc3334eb38c161a62490c3ef1d66189c13f803107e23b3c49082551b8610bcb4d569d87e23b3c1f78eb3085a2502b4dc057283d5a662fe83ef2d320a0c4a284571cc6080412786ab1d5d5a666ec8201049e1aac6f04935835a06bc49a893300415a5e1408dd881bb16b41d780dcad2b030c0db56938e5219dc2c656918b2e5712b47c17d02fe0082b46c5b50b2e1e2ab45c3ef07e611b2b44c6d70dba184ab43c5b52c5a5a163ca85d0ad07180c2fb86e8ad03165cb39567f8b2e59cc9ce85d0acfb16ccb3dc5972ce659e69ce85d2acef160c2be8528aceb1e8c2e85673874202e40db5671a4a63efc217927cacdf02440935607893214dc2605551aaa2163215bc37706e60854b0342b3856e0dfc15956278b7a589ab36c6a1091d59ae379963cacd3209498c95b6accf1bd469255918fb20cbc1349590accb1b343688d88aca316a4b2856638d1a081cb30c3c90561597e254813eacbb0eac9d1565b875659663a483deac87170c1e386fb2c85595e037821aa6470f1c99156558e96027a992c3c32649594e3479309271157de0a095f6aca3) (ReplayFast.packedGroup 6 0x3d32babc1cb00da4c72baac86b261a5492ba9c3ad2ea31d2c1ef574f80720252ba6c06703015c9e1609726ae971bd4ae7574785aa5d1aba4c039012d5d1e1d683d92e8b0b2465e571dae3a3e4aba1c6450dfd58ce1d2933f0f4258caba0d4712a0909262de83c72a4a05e4a324233849208cc1188f66849344b41248f5aae4f2ffc6078b6f077a5c9ab9fd17d22fe1a948bd419f874a067c99f573d8dea467ab9dc3c32e4d5ce60338186ae6f0d2459b57358faa0ccab95c2d51af65cac1ad82d318555cce01c8286ae575cac16a8d7b26c65cca987c26f055e4e3c06f868d261e3812b99cc2b0582339ab98c3cb07b1533e15a94cf055d5cbe0349492ae5b086cb2b8073038d5caeb958be31aa61bd4ae780e31b3d5cae16a8d7b07964c1aa7ec06929f95ca601d831aae4f1a44b5d930fa61e4c8a9a6c5bb2c3d14de29b934cae4b05b419857238102155c0d457218b864feab8fc00504355c767c182291fb95c6e1da834307a55b1e99f933702825b1ab8cc1730df60ccab8bc2dd02660c52b8ac3990e5d5c4e377956885430a843a05703ae0606dab88c5bf19b15c3e10b82b0ae1b07b4145570b875e4d62a0ed41d2d595c263a99148ae0f0e5c78a55c78b7e571ab82cc0f2656309ab81c5630e855c06b538884adff4e7c29556fd8ae6160c23a56fb83be5b22b77c3bb2ddd4c9e99193271c095be62d187312def4cf482d56f58f32416c058951cade70df418a55a38f320eb4985d5a320b60e1498556f18e5209cc1c856bb8b865aeab77c86b10ee0c9cb53409980ca0262150c36f05420cba9a0c1ad05ba4d02b76c5a3074a5ba40da56d182025b42ac7c6cb0a9e563ab75c0e31ad95ba699e9336adcf3c546a056e5a63a0294b5956e1975a351c2e096e0adc71b8c18d56e1975a5b0c0e056df86ae0d1459456dd87720d5c6f79428adb70d541ab8ae0adb3006c08256d7ad1e072aa7cc38506ee0e2ca7c56d596b605e456556d3870a0ddc18b56d181fe0082b67c1cb26a6061ab66cb291a9e05bc5d656cb92a225543094c818d0a3202b64c2dd004152ce03494b2ad8f1b0c18e56bf85625afc15a56c5a2de44541149128a9f34cbca7c8390ad87351c0718bacad830ee41da8bacad7b0edcb5e53bd80de4ef2b5fc06f29255af61da8caead7703840e056b98bf617dc381428f851e0c72b54c3ad2d515ade78a8c22ad6b37bc9fd56b383964c740368106ad634eb49a056af80d2086ab56c0e30b820702b55c1f705155aa614482f985f20e42b53c7e907a55a961dc81c0837705b40dd56a384e619eab50c58308d9593e341964ead3b168cb395699a686168c99e9672851f0e14147569784de0a22a0fc239283d0cd621683349bc308b46f0420d80aa083247dc05511f522562198894ac3716a4b0d561f878a587a755c6251d5559be07d966e8487009c12155cf8b86573aae2c39d2b89543e01b950eaa2300d4a8856238272061a9aac55126a9539602d94e48ec30fb43b044a187da1282af4c3a12c4555a62e195e8aa4b0f04a92505b874a416aa9cc0372a7153a60319568a7af00d4a7445218c9a1482919c067289548b628b93d6908708bc916406180c2210a918c3cb10b53bae91987070e1e1c3491847eb83561faa181c3031dd5541e0259506aca30eacb28557184b655c2a29c04b28a55a562c985d2ac471684b4a55f78b2e0e742aa85d1273a5a42af5c5c310d64c5498681c1053a4c8aaf4c3c70e85568e1d285a30f324c640da95f7266d55762cd814b074a06d2a92c5bb2b45536e23684710b0602c42738141036153362ce9672864f170c98a930d037e0c9c3a14f158b423c52a5fc5b50ba152ce03282b2a94320e42e854818b62165c2e84329a61a1d0419487d8a8db0dfc1b98288909f028c016884ea85316f40b781bea80316dc2e993f310721a3498a944501be07029c2c3c127094f8e2e893e18f2a1d0a9e2c4470b3215ba9d6c38506ea4d6299cc2b1056a0294af451a1873256e282dc5a3036d3cce05d8d549e2b02ec0db44f389e61e2a782c1ed04cd0cd601586190c6e0cd404587770eea4e84a0684010a6a250a19ac637005618642a7854329b61002199c33506da0cca775c1352ab511de02a84769dcb4e849ec94cc9dab00dc31384009d8f019c9f14ec39d86091c116905a9d873cc41178f329d7f3cc41128f2e9cd306b40d78e689d73144c3804eaf8bca1d2a755c2ef03d13a9e00293c89d47520c9e44e8b80da0432711c0651c453a0e71c8e45085638f2740c16d1c4139f699c8a5c9ceb00dc31394089ce3189ca924e6d82a2052c5054e6b800a4f52734c1d900860082733c11501113996002876e9cc718641ff4e5da75a1cc26f6c0491bd936b672e8dad1b7d397672e8e7d044e39aa72ec235048239726d6cdb1045236b2711c11900013866151847d23422e32708c039013537960d681af1bc93836111809c8f6b189417787b48cdb0964336420d845a0a640c883232ad650a41064e09a66250223c3c38b06f206bc06a80d900860a222f9c62d0cd903c60e987870f76083c10680f10be605d43ab4e058b8607026fdc005021937d6037810c9be7168caf54defa62e0f4a6f6c1ad290137ae11682471cf9379e2e19617261e4fea427c84f02a537560008dd50226045c6f580651b51378e6f38de3085a10dc7634de79d46)))) (q (q (ReplayFast.packedGroup 6 0x5d661ca89528fbb1f741649758ae2316ecbc747ddb00e05c4c0c82210fba5c441628c9eae230e541628caf06721bd4be687e1261a5c44b1a42a185b60a823eec3b12fe2088465e8d011a5a0e7416d833f05421e5c3e48f151aca4da436182f303c20a2413487dd2ec16066c03822130326074c0d8c9eb03b601c1629818b037339c1cb97eeb03308846808d7b26be168c43a93012b8a2cdac0bc3391aa560561cf964eabb35f3c99e95d8a67f0e9499f56a786964d74ae2533f90fa221499f96a6b02707640ed8260b00f0884c0382c9193d601ec0397e73026043c34f8491301e45cac09d7f102e24da4361839d059232bc5858cd90dea5f2c99557b782a25edac08c1ef01a20a2ac07c6910d1e3362c06c1ef01a9602e01c80d4b00f1d2cc03580982e65fa2ac1c5a32b062d42c03c171300b0f2cbf6c3a907bd0a8637a82a0aee3354c594960f8b46560a4a9c3bb2fd9253e3f0930d2c051b3e37a960e82e30b3c62e83c10442313416d839d12a6253c57b8149067a1bd4bb8887d10fe5f2c3cc87cb0faa1b3c0d882f10662549c05980b702e14e0e1f49382ae1f1ad437f892b2e1d600e1b09708b00312447fd57ff869a2ee2b07c3c1067e0b6c2e195692b9e593443f80df04d21f54b0782aeaffb2e7c0858d16aff71c0432b57f99e2a06c40a48b488d931b2436785f4afef191c30957db8d865f6abfac34519e55fce2d686e8afe30f141e08caea707018c9c194e8aeff5dfc3cd57ef87764de69bc87e32fdb0d341e9533f874a4cfa252c4a7094a0b8a1dec3bd0d2216ecad457eb86ee0f62bf4c3c10df650fca9257e786a60cfc59457e58cb201ec197820704c55f8e13793730512010cbf0c62d04055f7e9af8b9eafbb09bc9a3887d0f4a4c9abedc1e105e55f663d08877272d5f5e9af937f2c055f56316828aafa71e8443b935ea67f1e6498c933f05da4cdabe8d63f26bd5f3e1ce859d02a206d2be6c3b507a54d1e1d285a30f324d1a993c3c7264d5f2e16d887d10fe1f2c3ea876b05ea0cc40c7871eaf9300ec0ac57c7ae8e4cf4b2757c58d9a5ba2be1c5f70dc94d2e1d285a32695570e2d195c32c2d5f06a1d8286af7f04e417157bd8f3206d2bddc04b2a195ee631486e4af6f211c17a40958012004404a55fd8b4657f2bdac28d05125e760219520ae4f1bd4b93577b8d1e16fc379930d0e7d0886110977b2f395ddebbb87e0aef70884bbd835b2f155eceb0b8bd6af630eec9c457af8a9e068abd6c00502b55eae15a82b100de50e206bc00f000a035a193c3c1064e1e5abd4c5c3078e06fabd3c3af0dbe16b439e4e05878e38129d8c40702ae4ec2bd2c5ab08ea160c27357a38d1e27bab9bd7372f4521864308095007e11c26c3d7a50aae153c6c357a596ae152c5a05737adbe5cdabd1d6df1a594c5e1e993172e415deebbd97a1874e48eabcfcb2926562d42bcec2d5059e31aabcdc3bb0b7e0f4c981959eaf3305cc0b68bdeaf2f1a3406f82b2af2b07740ed82b0a6234c8c1e385c326215e4e57b8b831bce3172bc8d38917ad5e3e37d874686574c34195868d26450cae1df9315261a381419580df0fb209a415a578d843e01cc157432b8782170cab4832b037d58feb1f886aaf170b4c1678bf0843f0ad410f82aea7bf16ac9ef5789800a041a430d74f0072003c069417182e205a443057878dea451abc2c82909f95e0e254858caf031e9cbbfc523034527764ee89df00415df61e396acaef70b2411082cf18795d66bac8b92aef3220c3d59428aeef4c34ab443dd87ba0c5abbac06d03015dce43e932c80ff0d6403f81a885430ef498687d105421f62bb8d389191151460229450aedf17240e7576da6764cdabb5c5ab08d958ce0a596328a6b1bdc24c853502f21402ba2d30111055ba6b74969cadb716142bb84e0a2470f1498a96ba846708cc7ae9123046a44fa110c3ad2db607b4b4b8220a6bb4d741e9422185aa0884ba257698ea64e8aabfd57f03515d8e2ce9762aecf1c7425c8720ab8316fcae057658b3a0e5cbb1c14b03695d86ae38d6caebf019403482aeadb708849acc2d505a6305a180c38506020a22160d6db182e0d6459b4221875a08841ad83d9075a0dfc9ac422184420b04bad83c904de5d7639283ad2d520a242bc830d0e795d6e16982c917fd5cce986932d877a4cb2b03c14b2c0d0b069b182c083ef0eb40fb9732ae63003400f815a85830eb4b9882c0aeb3042c66c43dd86fa0f72ba9c00f04350ca605d81b284430b54110832907920f34b75cbb91a5a1bd4b7595ceae8f0e9478a432985aa0ca4ba2572b874a4cfa194c221079659541ad82c1aeba0b046578b931bce2c2a110c2d52ea60884b958329078234b2194cd6d06524e22a32c3c70b8651949914f839fba08ec7c157278de6353ab61cbad1a8e5b0c989563f878258fab7ac42d1f5d4c3e1e3930e86535bd443e422185aa5d1c194972704425cb6bad8bb8ad8f420408a8fe884430b54ba383292e4e34b437a874f233e5b1c110572786b65abc10d80732e5a5c9cbac575d96de2b846f38c0eaeb72cdc6f38d2c86530b54ba98cbd05820ca2b63c2d51a5a5d5c2e486f50e02467a194c2d52ea6305cbad975305aa34b465e972b074a0ef40f683ad226a4eb414a829b06521e5c43596c6aeb75d4c3a756f9874a5be2baccbff195e2c2c5c9807f02da) (ReplayFast.packedGroup 6 0x155450842df85be1b02c1dc43b24a15ecebd98a10b0730114207583787ea183c30286ff0a5d60c61cb81b6a4bf60c492f842f251160d60ee8288b06710b47d85831886a10ec92145458aa6151450b502d850209fc816582fad0e29e2c16c1650a4d601e025980686030eb41805689875e5a2439e53e38b6a4f8a8d1d1a31f1208947bb51a3847208b48d1582b872e37c2c14d3db063506f62db87710379609e0f9804cb04b57a45bc54eb819a008216ec2dd29d5608e0c2813eafeb0c2cbfa46d9822a3d8a360c6d90d81133ea8384e10626137a081c007000a040a262c4cf098960863cc81b6b03f1e64af4581da4f64aac21a8fbcb0370df41b9831cb0330b7418e57dfafbe0d541a28b649e4b04540898f24b02f4114c0b8ffa860b1554182581782223d8ab3ac7a3037d2d562db9675037d0c1629d854716a90be618282f8a3f72b541a28ad6a38f471c8fd822904823e228fdcf77046a468a8e3d1c71f96089c8fd4ad98aaa154456c580d8c5e1b8ac03c3ad008a012414757ff9ff6045c7b157fd870a0ddc18e57f98c0612aabfad3db061a1392b64d32f2d920e42bf9c06b024d5fc614e8299226147fe14e829923fd5fbe30185f70dc55fa62aa8547158d46868d0839926c15f9e11794e8afbf2d9c1a38ba2afbb14ec57a57b7868a2832bd9c549152957d61a48a74aa03003ca804161802200140b0433b867657d2bcfc2bf17fd5e663cc905b01620a2a423c6d1108d5e062a1816f2f0250a2bc7d61f26fe593aafec6cd2bf95e2e2d095c4af134dfc39856d58f2e5712b66d6d52d995de631886e4aee30d6c171446da8a611b2b88d7112ee95b56bcc96d4aeb7605c691573d800e5e22b92c007000a0412b88c0170022040ab87c66704c15c1609c86bd05c558062df80e526e10e7e1cf9600ae0756b439043bd84d60ef2b75c1792fd159261ad9648adcf0cec1e295f4adaf1724b6b56e18cde463ab5bc3a907925f729acd6b702e305c49ac56b7ad6e05c4afd975a8d9f0e7436756c784523efab61c3c12e215aee1e296ba8f531ea4af856b782e25e2a396c6850e5905c61118170ab070e64398439f873e0a82aadd3e70d6a5f0aaa7c0d72e9154d6254813f07121632a08c65128214de6b9087a70faa4de2a2fc26b07360dc29bcc6f526f11cb6366872ca72b379c679537985b60cf4b9253718d2e57c2399c39f0e654d161cd86cea6770f1cbbc96029b2f1a7c32b4c819902365c3438c9299031a0c64041638762058a993c24b050d07c60f781f09a370ec41c84c05873a4de2423c39d2f6e5f3a3eec33d06610ca62d5858d08c6139a178c8472b890b661d297c683e3034414341718fba07c416c8221180a0e740b8826f05e25adc3cb930d2e090bc61d897b526d10b660f88c2b044230141ce82d92fde305a16cc1712ec21f720f8c7dd02e2088416c81f106524c5cb7582f1173e33cc1cb93272f990bc61dd839507a61f843f18799261a4c5478a82f12d5a5eccb7042f1876209bc5e793692d2e0a3436181e101620bc2194c2d903e2088468d83c7262e0ca46918d0119e60e941e99327a606585a194c221262e346c1e39327072a0f4c3f087e3262a4c343cc95690dea0ca2993cd7b2b8634b298bd3172fea340298bc34d067e34b268dcb9f17725ffc5f1839d07760f4c99d97de86532eb419481131c0926ee1e393168f9f0eec9b846b981763652194d05b1aa507c60b882d903e20ec43a8810f05e7124c8bc41f182e21f749b981ab0fba0f340b8826f03e21c941c882d904421d4c35c41f18fba05c4b4b81710fba0b643a783cd04de07c49d982af049a4e3449589bb0dea5b1a0f8c17103de08843ee82d9021e06ac1e687cf065209bc0f896d1271e0bcc49582d90e9e5cf44ddc2d51a5921e695e871525910ca64c789bd140226a41ce83bb268e0ce4aa741f1820203fc1e681ab04de07c40f780d500420bcc19447cf85aa26ea194c26f042e0aaca9a861285e71c9c170839085b31f740b882d90752569c1e482210e965ff4137839d05e60ca439b87970d9e5b9a39bd315261a4c9a194c39d175a2f3c1e082db067e1bd478a8797261a1f443a0832f0d1a081c9c742f3873a4da49b996970d8602c40f082f10d9e5b0a178c39d175a0f0416d833f0dea0bcc3e487cf261a4c04b8142d98fba05c41d481ab079209bc110810f268a1c941c882d9272a0bc46798b1b1a220d242d098091a3e172439b87970652052c68d85ad094616349b99697014e603239bd30d2656345a178c22102e21f749a283a903560f24137872507224e5416c839d2fce1cdc78a97f92dce2d2437a80b107820524ae282870ac607843a1887905e11cde0b887dd268a0ea40d583c904de1c941c882d90f361f343cb930d07525f9c1ce945f26561cdc5a8545f8f361f34bf3839d16521cde0a482f103c25a5a35cd6970e6e4e8c0f886b92fe54e561d481ab079209bc392839105b226bc9b493732d2e1b0c35c80b103c21ba49ca8b1b1a2e560c43f876b19e65c3caad83490dea04e425398090e3e347c298945ea72b0ea41ce93950f921f3c986930103620524bcf5395873a0f249ca82f2a69716ec2df8d9aa68b08849a28d2307524d2c9868d172b074cac67953458752560c9a2839d20b606c40a48b5eab071e5c98695830b7e567cbb85583ab06367abb0c74b2bf5)) (q (ReplayFast.packedGroup 6 0x21b26cbc3ef00aa1c9c0ec852d1b2e3c0c4958ed70e0e3b626cbc7290b120e3c2bf85771e363b4ca0887071e391b1e421852d0d8e20c4752886d9e063ada418c47728a51b1e7748ec52aca37da23bc38d06f621b2224c08d0e4e1c94a358e371b2e185c11180550a5a11dc14986ab0d8e1c1c418802b07ce11dc16482950446015429686390422074cc4787770ef64e847318449291d20c63938ebd12563ada363c69f1e351126363882f089220c4bb957438e4e1c94a355563adca5ffaa35c30d2ef1365e11180550a5a3a6471b808d04b21aac6cb864b1e2d365e35580550a5a3a6478b864d1d3211dc1498d96a80b0c2ca294f038e520e341c1864d1de75594a024e37811a0964725486daac60a321edce990c9a62f4785408d811a109c132408d811a631c213837b070636dc32286431c6e389c1ed886d16420d145964e3783b218b4bfb857f0b0a38dcaa48ef31db251acc6585249de710cc713838d06f60e247818ef32916134caa18319051a514a6dbc62d0ccd21be379832590de50ba046d8bf318e109c0ec8dc10c5a5fdc6db97431b6619040318223071a0e0c32286431b960ac46e3808d064a0a6c3e18e970ff613ac347841cae871ca439386132e86372cc60c7270dfd5d0e6d9872931825d0abfbc7290e4e0fc4bfb58b38c661c9c39298b2b197134c3858ed6b193191c13253918e4a1c1c9c88e9d09a65fbac63ce271d413abe3928eaf272163061c683830d1a0a6c15886f512c162fe213865904c962e638587111e1a3bdcc59c4d30dc55d0e34c8dc6aa9b10ecaa6546b871a0e0c1588e771da60c9414d8e978de632b2739c32d09f6631a71bce271db63b042178dce934b1bcc4d24e2786f60e0c712c72507b21d32705c7272e85109e111824d04ae3a5cc5f98b31c6e5624213857f0b0a149c3804427807a0dec1c484271c1618ccaa4947709aa0c6410284271c161354a3b98b9071a0dec38084eb1c4a63047484e258e2a3a1470d946b1c59382ec5c8e27085a38947398e8d0e4e1c9438a86ff0e023aec2fb84eb0dc651ac26b8e0a9c4f62e439387251d1e39dc713870109d651ac70787150dfe3b5c2fb84d70dc5631e14d8cacb16b3bbc3878e909c6f62fc12b8e370e1e395a791cea10e1e3c8ac59d8c70846095cc638429317e62ccc638257085262d4c5f58c784ae3a5cc5f98c7318b631471f58c7807a6324aa4940709aa631ac64ce3b085a38fa754cec5085a3aa2c63c03d071a0dec1c48633081a51dc18c95db040962cec598e92b18b10c472358c38d523ba2c60c849051962fe12d8e4ab17b1a9c78358bb8e5250c29c8c70f0e1a3a4a74bc25b049a095c74b8e4a9d331ca439381d907de18cc3094e979d2e1ca49c886a928623a629c8c3f10e521624393838f0afe15dc0ec93912822184c32686a90e1e3c72c5bc6a91e2d4e4631886ab0e2a3c6274bc72931621a7c1498e9731764e44c5b58bb8d563b44bf387c30ff650bc27586ab0e1e218c8c94e978d563a5ac5cc6370c7239dac5bc70f1d0d62d638c870d1d3d62ce3878efeb1631aa43558f16b15f3b34758842f1b81185e30c86171d7562b6320822529ca4cc473a5875875661d2c55c281281162a6007844eb14f177c28658a58c5e4c6ac51c6870d0a2a92327c6430c9e098abbfc14b2efe5d8ac36c3bb0b2a61b2c50c69127e5627e1d186851cb962761d49346b1370d14be658998b8e0f2c0e558978056187c20041eb8c4e07aabcec30d2f39625603394a8b127624cc4a8fba8a3f147cae647bfa9ca048c3c187beb12b493c21c9292b127624c7e9842f24cd624e21584331f5962460328096a96f009411694b6b11f01541168088a85f1904a17537d806e4df2c46c2eb24b1622e2d58474b113169426f58878d1e2d4ac42c5830aea137ac41c5c52bf162062bd85e6a7c316d49f0587f8b56137a0f5c1eb08055eb600897acb0fb033c145587b806e54dc9bed37d08050f761d383dc97e71a1c5f958798aaa1752b6bc3cb2dad61de0b683bf16a961d63a48738a63716942ac931a851f0eb40f6828eb0e7168c2e6939b266d61c641d879920b602c4238586f85b66022c36c399297e4f8c41d884526321fa4b8a870b07a561ae3238420b0d3172cc33c75302c561962d8853b0ba1618e1ce81b4b0c31bcc28245358b7a14d219ac05706692f9eab28be6912b00a444a534b8b6a4d2aae3c3c52b8d3aae0198eaaad230e74b48452180ea1482c2fc38b06f20a32bcac029222950061e39400a92b01b4a4a5339af2a4ce2078c05901e156a61e095a8ac9b0f04b264e5d8b2a3972c2ec3c1194561561cb9854afbb0f1447f55eb876e57aa9f8c5b523ff4fc42e850738aaa5f7282cd1ff20b20a6c839585b874206dac2cc00f000a036aa6bc1db29ad615eaf48c50b0ab4d740db58398c5660e2c29c4d52ed561462698318b09f4cf4345584d877250a29d7c075275d5ece007800501a559d6b3a85d29fd719543094f2d9076174a792cf251e5a045c7f545458a8a5eca36cc6d9208947ce120822723e560ce8b782471ec5601ec03840a9f43497c7d098331f9560a6c1484e6b097160c2ba84e2b0930ebc39e53e1a7c2174ac23c5b52c69611622b8ffab08704dc0ad583583b260d2c20c3bb27e502a60548390b07f115c4e1583dad0e2892360c5510d810b7625382dc8d83) (q (ReplayFast.packedGroup 6 0x1fdc77183f10e5216241c7857f0aee076431894112e8662d2185ceed0e0e1c4c77784491dbd07d601e879f0401025672181f50a621a546d381f50a62398c0fa85310b0a15dc26f8da7061601dc0468335084e307425a84b71b92025470d44278d8e369a185c4270c2e3ac40fa853100ee15dc39285850d2a137c78696650e2e12d43848d071d2a3c3c185886c8c2f185c0fa85310e4e1c4c38686951b923c7c11a884b1d09185e0fa85310d2a109c72581f50a6216142bb84df007a01dc046838d070618dc30b8db51d7636ec9d58e2d0e0a08bc74246c79b6a1b1c0fa4dbb80ee1fe49d095111c360254363c7191d390256046830b012a1b1cabd4db58e2607d2418c4ed1d0d1c160349505023a087cb5741f583ea20c46d387050e2a3a4a6d5c4eb1d8d1c166d3883103ea36ac0fa87049b571c547504da7884e392a4a1c057004e065c045483190621be61ed8e5a83eb250cba181f507b63c820fac6f903ea395a6d2c727109507d639386ff12860f6c3298e8912865d0c03b842707b63694436870109d650bc3fc93a103e921b67588e1727ae1fb4a0698c10ca621b473f4da5811a0c2c1b149438df201dc04687271d5a3bfcba18efd1286384c3388d9692871c9c4258e7b27ae1fb4a06886da85e13ac3804095807a0c2c04a815e90633bf434ac6310d291be643686f910621c1c1ed8942906320c443646f9884e3c4c37786f92e863c8a0facf211d8207d470f4d97808e54fa4a1d7431df921b62138ef707b63c4a418c6ef1d5e3c8a37ccf130e0e3c82047c231011d1a5604687270e4a555c34a46c7871a0decb024695adb61b8a31cc3db1db501de03b8427811a19ba1edc5e506331c943a540779c9601dc18c8e3f086a36aa18cc07706323b1431c80770632109c754806700d201940468ee30c5a0f6a213c08d00ee18e418c863300ca01a40338ec507b70e0c1c682af0d3e630c7148383071a0abc73c857f0706073c6fb869f1dd20a642bf858508fa2e34582816f19ae3b8ca4f852e863301dc046838d06f6027408f8e3f063210b471d828d2a0d0c6603b863900ca01a4033808d002a0c643378e2a863338cc71f8383071a0abc39487270afe16140ec83191bf218b430986450c8614bc6ff8e731bf90c6671f8383071a0abc1c1857f039e1ca4393858503b2392c31686130c8a190c2978e191ca10a8e0e9938280ef01dc151808d057300f4035809a80ef01dc3fb82b91d621fdc1ed42b980ee10f404682b92a0e3a6418c870f0e0e4e44ba184771dd90c662bf83f103b215dc3948589071e18cca08808d2a0e11dc77742b98e4e3ab415c86c71d790ae638787071d1a5d0c75d42a380ee36d46dd808d042711dca83407787e21ca41c685890e4e0e3c2bf83830aee07641f388310c3210ec03b84272822184c31a864d0632013c03a807100d6107c6d382b91b4a36cc6e58dc7065a0a8c0e98cad1952084c34a86f929610c66418843b03b201dc21384370c7236cc393872907e2184c326857f0aee16241c794111b9636f404684231b4e0cb46e38db3071a0e0c158822f063118e6046958a80ef20c421b843b0c6217dc30c83e7063e547c027807500ee01ac6d38db31b7a37146e48da50c723c0c6e38673054621b42248dca90db074c357832d0bea1f1410948319c961fde0ec862d2fed0c6614d8bf4811b0c64046824b049e076421386311c9621b47294319863238fa213c7290e4e0fc47f543198632109c046824b1c4e373a31ed54909aa614218cc413011a092c127842706f60e246cb863d086662bcaa48ef71dc6134c26a831910611c161bd83830bca0f64382463d811a093c6cb87270fee18d431e86ff1e1d1fde046824f0496365c74a80570446380431886331e1a3ac4385871700563c3c77b8e3709d6145c4a187f71c553806046824f0496365c74a80570e4e38047588e1d1e1a1c2c4258f0e9c3b00ac046824f04963a5411187270e4a5de43718313095a385c0cb808b0eee4e84c4b8f069c030234127824b1d2a1c9c3928e990ca662e47874d97811a365c74c86531c021c5438c870f1dfe62cc78f4e01811a365c74c865304964e4474f4d97811a092cc638f19011a092c78d8d971c4e3c826cbc057011a088c39387250c6250141898e012a9a1ddc9d086e3095a365a700c335032e06447098e01245a1c3c70e54058e4e1c94bbc4f1b8d563ad278cc08d049621b271bc727296921b638a98c688931c9c363408d811a38ca0fac42d27ad023621381f51c6e02346e487070892372a363c6510f71112639386a91256371a046d743011907d604697431c6e1aac0fa87071e3107d671b81f5089210d435587c30ff650bc2758701232511260fa87c30ef61ef49d08e37011a088c3938725089221b478d946b0c660fbc0ec86c690db21b478dd7430c2e0154731802b08761004aa686ab0a9e3be2731cebb0e263ab26cbc6190876523a436c7270e4a51ac319838d06f615dc2c295491092138c1469404889338dc04681d92e8611241f786330d561ca42c4838f0afe15dc78c8ed128221c1c8c946c78e5216241c7857f0aee3b1477694112831112671b84490d563b9a224c08d2e8607d43de93a11c6e185c224843b291e12b42b085e51cb511267528ebb0e0e3ae475e41f580aa38dc0468223089210ec21a97430d8e07d46cb8ea50a5a) (ReplayFast.packedGroup 6 0x1f62d3968a80070fc41f7800300fa1ac41f2812310da3a0a1f2c3f11c7e10b44968e4a8247048c1f983f505da0f9423ec5db0bc216321f2c3f1125a185a176c3f307ea17742f1858c82471ac41f8916b085621b48c2407d80060fc41f7892d0246452c8a69151086a10c47af82ed00fa175441d879926325cac99b8df30d8600b40a080b107de0fc48a583e5002a003404b809b023a4104141805d014618e423e8763028a050c467828f118911f60e981d10c3101f6176812307de0fc48a58003125a454421a8f5f229a0f9400a800d111211f403e811d20820174051809b11de18e43459093005a2482345c00d002a000c1f7812307e2452c4969151086a3d7c218914f08fa026c4c782ed01625cc426b868a8c731f0c3db88430c361866892824d222111f609183ef05ca114c849814911dd114e00f800d02b10bb609183ef07e2452c001892d22a210d47af914d002a00347fb811f012d048e001892d002a1864217842b085a45bc7b38639227e048c058811f20b6528c3cc87a1213620ec43b85d5266e0bb403e412380061864216892d085e3d9c00a800d012e000c4968619085a3ffc0918283230d048e0018619085a24b42178f6722de04748248fff0e1e00c4215860b0c0a17f430781230f061fc4229883b10ae1754b6589ef08fa4624356869d0c3e547420195d9131d114e98c8453266e188c201470f88ae461a31cc015001a025c04d811f023a095c1288fff20924464896827f31591866001892d07e20054006915d22c210ec30c8f610c7244e404b809b023e0474111825704a23fe48219113224e210c99895268c73000c1f8892d22c210dc8af8e3f07de1de439585fd07e6183c31c86e3098a1c3c8b4850f0d1118e61f8892d0c7245824e1d3312a6d259e0a59098925b18142fe8666921710ecb7a468b8c1618142fe801f002a0034307801b11662774345887526025cacaf48141051e5b2a345c60b0c0a17f4307868b2e1a5b2a459c3f307de622a259c4b32e55228ec2795e8910f07540eb83708fbf168c3ef8df290db36ec7208e430cfe45e2416c3cd03951d8605d959a8d631ac460183ef0bba178c71d8e3926a11ac61f7914c8d13181430786fc8cff17842ed9350896f1e6c40e84be84170e9c1ef40b587760f4a03ec8b30442263a001c07d13a2000c2d1820b139202d4436883b1b4e174a259d33d1be502d600183ef229e12cc41d8799263202d482d8df30b5660fa259c07d0baa2742105c07d13a2000c1f7820b229e114c41d85d488a71e6498c972b09764cda105c07d0a8e274203ec00300fa2724365800300fa272439585fd0c1e0fbc99b887526025cac37184b7230101f61f783f50b4a01f4270812f8d860504b76407d87de0fd4c444003874a00341f7801b0a6230744e1800300fa228c06a80bb1e2a1e643d0883b10ee52046f989d1025e17942f085db1bbe375c9a8412f9bd236f4818407d800601f44e484eb0e5618142fe860f0dc61bf436586f3233501f603e80030b4a236c05a887d26764d34485959912cd02d61f783f50f324c64b95933702821b0c273407d800613ac2af40038a6230744e18db5110e168c1f2801f002a00341f7801b139a37244e885d110761e6498c972b20b657a499b8df3028200b40588453016a250436184570d1219fc3c584b30d6204bc3b0882d0006236cae28983051e547449694d7013601f41058f849b6b372c4e68dc91b69372e2dc89c49b93156446d9633139136ee2f28e591b79307660e8dbb1b92242c0d58dbd1b6937262e089c49b775a2c2d38db593a2369e2d989c4983b168c6d38c1d1b7636f44e885d130e636d441d85ab0f32272425d972a9b7b17942ec85df1cb64d426ddc5791b6a27442f28e589b6b168c1f783f50ba261cc41d86c30f325cac0a084bb09ce272260ecc1d1b4f168c1f7968b0b4e2744c3885d0983b30744e885e5180530761f785d530e620ec36187992e56416c0a080b12f4a1b2c4e44c0387de456a436d3190f320fbc99b972b0d86050425c84e513911fde25d8402884f186421d8427291d1fbe601814b15a5044608880868e4f014c0148191047a022a38cd11704723d9238ac3a30d0a165439847058f061fc420146c78d8e435427891688d8f13bc27690e08d4312dc84984b5214112de25c84b722ad1a56270960d09c518f68bd824522790236310808c8c731c548b34637a7b6033ca834617a2da45bc218915c8b1316942f44477813e0f641d5874a871f08ec11b913e842716a4c3a408d850208dca044077871e084c76f80771d320234bdd85891d220c3477687130e1211da2c4c7110e3211de77786451dc5084e046821300ed112635085ea871f023403b97bb06f60e2431e8077011a541c23b838f0cde3b8a1c7c38f011a01dca8384771dde5eec18687071dd90e3e03b8e990c961914046950708ee630c771430b874a4d846f940959da63c742768efa80ef1124185838f012a01dc04685891d4a3b341f3861f0c5a185caa097431c1e3b5c9eb87ed0cd218d432186450c923b4c76c8e770ce61abc0e987588c2f025474786391d92185c32287111db1185e04a838f0e521a9c34c8ed28b131fdc22498bb1e161a9c1c744498d560e3e04a838f1da1109e3f7988e871f1fdc7838729286262da19ac22f1c650c2e04a8ec50fee3b8c18580951d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec98687992c3e0fd41ad801f125d0fd600a807d001a16d42cb85d310724c34b0f8eb30c0a17f433489ff12da2494347866123110fc603e85cf07df1d2cc02401580fa003400a83ef114e164c2e78eb30b6a174c41c930d101a587c44b944501be584445543ef802a0fbc03e800d0b2e06ac00188b90e4a16bc9a885b50b92174c45588af2ef620e21f7c07d002a22ac0068dd3111d006e2cb8948802b005400d807d001a238c2aa85972d0e266a00dc07d001a165c03e800d0b6a174c6de8838802b00541f7807d001a23bc2cb83f10aaa006c2e843f1917a5cec46543ef87de1bd446943ef80fa003400a86ef03560fc41fa8555134a1c3c2e485250e4a4d441f7858f11ea175441c930d0c1f16d4b0f40158b9e3acc30280151272183c0d594930b9e09bc1e483a900fa003438789410e4a0e42307ceb30b9e2484a22401f8792173c1d483d91d6624e4137801f0c1e5dc4129895580460e424a4c3c53141250600f860f275a0b8a49cc3c9271d23d64b089730a8e5a1a00dc839262a4c342e78eb3002a006c08294451b9223d448896bb12d923d6bbe95c711fd231603e8597001922ce2da85d28e1f165c4ef85552d0e000c4d645cf8b9e01f400688f50b2e1c3c41c883b261a1e6445988c52d2224e47098141129206d446fc369271122ce03e800d0b2e173c387883b0f32616c05888b311ea165c1d081b5028237e429895e912aa377c46f470f80fa00342e985d50a621c3a47ac5970006256447a89410f3225e641d9878928357a4c2d89e1016222ca474c68f0fcd173e03e88e90b9e25e44e448e980fa25e446d45cf80fa00342cb85b511d2173c41d879912f22504746c3a12ec53a1e1e394289c6f5c74113824124111e2637992de846f1e2411b823b044a4762714c0b9200d27fe759860501fa526caac82b2928b15542e847698d524afa398c6a7255d1a261e2869701ca570233fc7690e6101f617689ff0e9217842ed85e50cfe01f44a28e4d1dce4d4233fc3a905da27fc6dd867f03561a226ddc38d1c511a261f882ed13fe176c00f80151d0e0bb44ff85e50e921a224ffc60507e2007c00a860f07ea27fc2b88dbb300a1bfc0c0852f1d1936ee4ff85a91c6e0bb24ffd65105da36ec302860f0bda171437e89fe9d1b181430786fd2bf63a32747c6910d1e25b2746c9a5002a18149dd801b021a3acc1f892f92552442c8408e19241d3a2611c822504763e2a743c181306d209e41385369d0b4c8cbee87449cff165c9f84e79a4464844216921889e713cc23f492f925e232a73bc5b52bed39cea2097ec9cc70f049f94ddf9bbe5a4271ccfad1c723eea091c0fd0245393ebc493229c77467c8c78707233938e62168fdc9c6f169c2ef92c3128b25144ac868713c1008e0118e4c9c5b4534c2291709c57608441d49a58dea2692714c0770511389e92e9287085a4af2707c141016206ca4aad7a712a90fce4e694d126c50fbe1f983ef07ea131c2628e0e9c3f59e4af44e1d87420a0c0db4e1b80ee0e341bd82888e1f0bb4006870f1b4d375e0cb908894030e64b2749f5a29a4574216916e93bf000c47a49bd82de435a496c3ef125a456a4bec00312f926a621a8f9e931f5d8c0a5957e930b105423f49798ac21c3a39dc73b07a52576c0f883a91d315542a388e892ab2614af48938925f5a444ae48ef8b6616dc48848cf8b56139a0d1c14903451a860da87990d371f8c05a460b87f24532006c00d137a0e5c6eb83f307de182c3f18799036a06c42c785a1016211d44ef460bb13626a2229c6a1213100360068337125e25e4467898f073a375c229860b13520b6c17a97330f91182e1f783f50d861b343688a011c1e27d2006c6050c1624bc4bc88cf131e375c00f800d0d361a44477815906a642b2497c5fd001a233c4aa8203125e181400a860f1352524c37f86f50cd21984903822523a125564d483c91bae181400f800d0c1e1bfc37a94352145233e1d38e1b125e0d6c91d8e1b125e233c1d3835b07b20dfc4bc970b057e255270dc2230c0a17f433486610c161814bd186992311385e1ad809e929f0eec4a74dd791de375c0a4898e9baf05046eb88cf1c270fbc1fa86df1c1f16b42734953885e3d9a4a7c395129e254a700c2db067e5baa6ffc6f5068e08248ee4dfd8de64decab44bf987e60fbc0678bf89bf30fbc1fa8df78b5a13826f4c3992e3524b61f8916b125a10b48c74ddfa73a17526ebc9f5029623ba6e7c3c527e1372eaf8880d0f2d372644788ab27f2225a6ded30d26ed1a2634489ff800627fc3799176817b02f480049c5a61a5ec2176c70f0c1618146de8725138a1a643478dc92332393c1764dc98e1e2714347860b0c0a1a648b94dbd8e1e36f24a2c6830d0a25126dec00313ad36d636390d88a4f17142934c1d877e4de2601c3cb2abd27be392874c93a30ea4ade49cd8792505a490c0152db11c3e38789cd0862248430285fd07de199c8a849cd87de24841f8914a92431c3c215843707e224b48b048cf80062802444c6213155215e1d583a72f711c3e496870e8fe30a0473a4783850262b2387c3ef0f061c3c9668eb30d4e4b3a3c1c3f122bd1de68bd870f885a453a358d25f086610f421c92448d3b10ac2188fa283d700dc0f5468b886e3eca31cd14f22be10bc7b246198b6e0efcb3a43e58e9645e2091c3cd2639) (ReplayFast.packedGroup 6 0x76c35197f08b1f1a5c077964286770a7414d905c84f71b0c39983c907660dcc30385ff03b607644ab821304f624dc49d893312a216d4368833b1296247c2d6873907aa5c3a13dc9570c221ccc30386ff0d86084c1e483b306e625d413d87390b1e16b42da896f12fe261c37a854727c525be1cd86d112de38944ce427b87921b0c109897507aa09ec15f895e84f716d40ec827b057e256a13dc6f507360cfcb26827b236525d615f897492af1ccc4ab86110c0e1bfc1e48e670d0a39ba73dc4c308d539be8c986cd0dea25fa733c2bf12f53896135964c8e670254399499186b6604a498c60726691cce39981dd03be0eac1c885790e7a181c99a873303ba077c1d589548e6717fc30887331262399c73d83a707ae1b9471289911cde43440a48e8e932338947428685132139ee733873303ba077c1c881d9050238ba733c1dd002600740ef8e67074e230c49d8391035623e40c08e809ccf17fc30886e512ae399c712c00b003a0562498c6070bfe24c433381db03b23892498c93103b2076c11b82230c0e17fc334499183b239ec4c849318e661a144988ecf30253a961418281201d39ee0a482812119399e73d90a09ca7399c3668e529d4303f415747339c9a1ccc9974927a36209fc80c47338e66088c30385ff03b60764334940a8e670e9c005801d0e6624dc48f9435124e230a399c3a70016007439994351d425be4478892713213a860ec8e68924f052484e4733874e0e4c49389310b463a843d088770d9a1cca750c9310b46076473481b69d3f0ec4c1a490d82a2233231cc90d0c713a762d395ee9d331bec3ee49f187761f84986938913e13a562dd96352f3221f2749cf45216a10bc85948178b32111c40b4e91873a5a9a747c6851321255e49b86cd12ad3a1646686cd11e139ee49b8149118539be34288f09cd30a0c13f911a869723c44c8834b137d399e4c886d113ed394e36589868fbb0b6c3ee4e4b8c8e52e2525d8a314961a0c52a4e2b86d238aa723ce13043d390ec4e883a9c7f088454c4e338d3a3e72712c261046e247a709c00f000a0352705c3cb2cb537be6f781be9c13168405d98549bf3451c89e870d227d377e2e389a49ba70f3442d4dcb9b963c526e4c5b9082a121a6e3c16f0a7a2d526dec3cd01fa071a3d1d77d0f464bfa6d9c6d10981369e254817d0a5136961dd83572c064c0c00a4d13ae720024a0346a1872e1a823f5c5c70fd531be1dd8c01872a168cb534bf98f324c649a449ff872e0d5c4f0d35d2ec50846014822700aa382410849df845a14b24ebc283018927260528041000526ee0288e66936701c49e5411180a2009408849ad8b221742427d72b109e416a148c5c5052126962d3848b0bd9266e317873c9307029c227400380064c7a4bec0032dad25ce001968892db000cb7d496180065b224acc0032da1250600194f8925f000c99c492d80065a3a492c0032c39248600194369083000c42046138006184a010c003004124769e48601089d24463a59358921b24347b0842b1ebd243621c8433229519fe2ca85b50cfd23fe092809691ef30b462380ef16e921be01f840a8e5304cc01d8ee4866b0cd4342868318890cd66898687189d02561c18e5b012a0cd21edc34313750cd61bd8e24812b0cd404a8e4a866b0cd4c5d98b0866b0cd472d872907b6631219ac8f711fe38fc71986f511ee0cd443748ff9cae6304354864b1ca123de72d87291b4a0f6c72b870d1c8d232e128809a906323dc47e82bb11f11ca677386ab012a3b8a2bbc6d103d102566378e5b0e520e341c185770e4a161404a8647122223fc1ed945d0e9a19bc99a84df06b6097448e88cb106210e44868efa923b371c3538dc49223191c77948ff91fe3ba2486c6a71df123fe3538ee690633ad43538eb6812b396c418809491c7089411c8db290630f6c72140958e5250cc72d8e0b1c7e19bc12e87250afe0e3404a83830562161429283370e9a23bc47a835b1061025603b838d06f60a242c2857f0a4a371c77d809511c610cc63a48f58d1e1a4466b4831882a23d414d88311cf523d65828ca930de326a477c6910d1e330a471c0771cde0a0478b48db823e5d22469c03b280d232e39286e71ca62316b3295e51a1922f6251855909bd22e60a581b2915f000c1468289014a4f0a455c38506ee0c52453c04b2a0e5474a86489780060324a75488fa1a63d740c5909090db21b456b834d15a521b61a9835718011fbe0a487ee8e1f000c734800087fb00ac1fe80888c0b0024a3745fd8bfa3d9c116912c8bfb091c1178f5a8b9f13ec8af43f5872e626a1f8c0bb3001007e2aa83570b2e007a176c0fd079a4eca05ac39506960f4a03ec3cd2b2500362e481228007000c006886d05d9000e2e5807d00061d4c496407d800626cc6d388db0aaa01f42cb83972bee17444c1883b0f324bf4bb181411c26272203ec0031366172c30285fd0cce3acc3aa89d72332463c1cc86a51cb9007ea5f88450fd200561cb80b48007231403e800d003e23bc2e98839261a173c00a8003123a587ca00897c802b231403e800d003e23bc2e98839101a4c3400a85cf1d662fe41f8890d2c3e23fca2280df2c2224421f8c8c500fa003400f88ef0ba620e41f888c500fa0034a0085ce87e34c347478e84803f01f400685b50796173c1d483d907e21c942cb85d31072)) (q (ReplayFast.packedGroup 6 0x550c8c9828b200a247c0f38a490f5e1eec164820e864b21ec4a08f6f22ee00bc2098225064a13e4a3391469283018c8bb8941200a0b9c3109192928300a443d82252a864564313895f0eea1ebc3f689bb281254e4827827908a225024afc64100c61eec296820f284a465a43dd18d102f1aac8c947f9a666466a394d335233500be3208225023e0474802904f04fe00bca7287bf315a1ef4228915927b2538c419918c89f313e48518e712a2a1ebc3db9183281a1fcca178ed509d612b42ae44f98e521fe46d5942e864b45a4a3390e10c4e08948a3883710f60c8c3de832527424f6427a84f91daa54e43f8956d102d250608d80d8927b029c23093f492770d4c366958505f124ce232845f09861632498c30d2a4124660048005030d241601e952c91cb06b4492985e919b165c1dc85b70aaa17445aa883b0f3223341cb81dc919b063497e48bda156062c7cd48b98b76618245ac59d11711fde01a87f68d3b10cc34e489d80aa52da448c33d30dd1f262d288cc8e9f01544ef42918ab20a4239dc5c91b4d1cce2d288bc852b0dfc14a472d80e22f9a351c0771cbd1a6e03b8dae877b0cfcbe543b7aeae5b3a1a5c5ab29b50cee2df9652862b0e6c1de43078b7656a217cc39b0e590b9e017941e858b01dc17c4295871a250213dd5d12c5220e20efc4a709c1077639d85d0803b0ec4aed400b83be002c1d4983480270cec83f82992419002e00581df03ba0764c1a828b260a0e4c1d880b1060e004c18a89be80270c1c058827b003a0b141db869b019e004c1a580b103b6076482d87970f4221dc99b82e705d61f6414a910c8d3722d42d1834d30a9007618a897a80331c9468d400b83be002c00c801d03ba076444e87c9137e0a2c98280b113020c562d197d920b5006600c81de803b22444828e9f137e076c0ec979910fa1e9447c401983b65a7c49c400b83be00641e8873300321a8c0ee83d104f6002c00e81d905164c140588159060e416c3d08877266e1b0c3aa945a8033076c1cb83150c1a3a7c1cb81d911222464bcc869a8027002c009801d003261544a5859713b91a8e16a88b48c1b24c46f841df92be258c49d81c306c2077c499860d0c0e076c30886ff0dea44cc14d86a3232d077e0e1893d0c0e077430881df11ca1bfc37a81ab079a395c8cf8391075e09ec3a749638c0e184437f97871275257e0e1893d068a24ea4abc02f1b465022478d7f111e1254608c828692971684c2a47718b6e1dc4b5d47c9821e1f2439949038b6a59e2478d03d05364132468c39d1e29230e26194268e673a7c39947d3a6064cb23e4c7c903ba07641d5828703851f26087800b00323a7c06945ff872e16840da43098d225192183c98104f6262c4bf83f52c5e1f8213dc00b003a255c13d855902b60c1c3e985591ca617fc30886e321410c1e184895704f615644a885ff0c221b8c00e800b02b6077c0ec830706390c264ab827b0ab2254419b88f10776230a13dc3090f92240c13d894a862b0d5c1a288d084f70f4418a837304f525462ff800b003a18440ec815b2dc5252e3e489570bfe002c00e86111295240e3e489570bfe002c00e86111206252e37281592636394c4af49038f920c244b147c9935623c41ab895707760c242e283970c0e004cbe688fd0fca27dc29184a32792274cafc85250aae059437787c9034e10d490d48c391fa27da184c95706120cdc1e88951126e0eec47e86f513390c264ab830907760cdc1cb83d312061f8c361879926325cac0a0931b2b6e0e5c1e987e1261a278c2df963486130eec18448bb8d8622ea184c337072e27c41e94307875a0c1c184931b059a230cb19894a92c70eb418a495f8fa65bb213dc1db03ba09ecb4f82b0862f122c74e431583be076418b812f0629256e2e381ca92af184430386fd0776256c00a87e1261a255a4adc3bb03b20d144d589a10de6580c74a887d12761e6488f827f20b5255eb0189a1265627a24a8c6f511a124de3a6959492631f8498a930d11f124a69cd98648b1316242d2959c924739a4800891f85060a047f9490d8b2a5c52481d76d07a524062aa968691fb0e5c4f048f99c0a5e5c99148e5918624ec6f388f8919b17142ac85e6919316dc2aa88bf8b2a174245dc141263522460ed81dd079a3a82432c0b9036120c62a489ac8fa71f4c48688e48fa7052c0a489868f930f4c43287208e671ccc16a82cd11211cce44e82cf127909ee13d8933059a258a13dc2bf058e24f20e1c6110e66181c37f87c904f60f241e583b303b6004c00e87d306b6060441885c31176248c45f86f502da43b414c829b038522ee0ed81d90dea22ec464816d21ce089487648bb83b60aec10488c302da43b23e9c7330c22181c37f87c90792076c3e988bb057e37fc48f48bb83b6076449186f5068e477411291b28fa709ec4c8873306e6077c0ec8931062d1f2613d873312761f244948ecf13211f261e482bb12bd09ee13d873307920f2c1d987d311f2240448188fd04d60b6c1cd88bb067a1f643e489368fa709ec39983c9119a24cc1e4895f12b60b6c1d988c902da0cf44a887d32bad25461e4895f067a0b6c1cd87cb126f052417a48cd8e6624dc46693291331233600e80130796060430886070dfe0ecc4a888cd0dea05b4870495185b6517c9bc88c2926f1ccc1d985c30f4a07041e4860d0c0e) (q (ReplayFast.packedGroup 6 0x93612689048017002c4724419801627221ffc00b115d0fee00588968007002c0014325801625f2191c00b2fed0c8600589728623002c4ac42ff801624b2173c00b1249093e0058840847b002c30940218016008202fc05f2919076675f822d0472414a0e1c0330649002e0e1800b03b108c637b802e83b3181c30881d91325070e11881c280170b34005423184f2002a115c3af0dd108962c98618841b1a0c18541e39c6e5c748d5823523a5076e2ca92fe83b31bfc0e9c6f5005d057e379802e82a7128c2ac852882630f3400c40f3aa0e03c602384e481d73dc41169134814316bc39e408d8de6580c2a19702804f17cc3238027266a45d2013c25b049e09647b1912922760234a4b90d7004e4534015820d208a01c49f4870b005d009ea4b90d729164f5484b8071004e0834822408d84b63d8c127912904b244ec8b6819d27aa01c403a86d9024e435c1918a0c80c351fc030408b80b2028c0794089808650ea017d19302a619bc0178f6f011a1e14899402f811a44cc07891590112451c045842f22d200bc88f862d0cd9022e0449147011a44cc04581db223e18b412c874f281e465a045c08d226613e43e1877b0f7a4e8404691330112451c07891592a82096485193d723365e7444e900481130234899805501e24564015823103b6447c05080890f7a1f0c9d0877b0ff623ec0459183032e064485190e10266525c9e79169233650bc20c86230b720ffca4784470b3212bc41340a181e24564015808d226610bc21c91692306525ca99813121c102260469133046201540789159005602843f687f5281a1df447d808b0112460c0c8810f01d64384a4b9169285e13aca4a40a1814245a40af953b21c1057e0509169011a44cc0789159005654cc098c20d209d02860ed911f011a44cc118805501e245640158e551cae20dca7490e1052602843fe877d11f608ac04491832146043c0238133279e466c311948f095a057c17f8311015203ae08a904e815301b4054971081430234899823129120c84a74883703b6447ca178419232616e402a80f122b200ac0e9861f312e0ffc24c8599088e02844158777273223ec28040a1888e16e487081d901e245641f3849907f6166441593990a0254448518131008e1d6c05080eb0006413a098c49d02624f120edc1e3011b03c48ac86490cde088c12a824f04a63dbc88f914700560234217843922d2460ca4b953321c2413c0c8956b0eee4f64a9b8728811b089485180f122b219bc127911f0c4e09547b78253228e088c0ed823d22d2015c173900508d21ddc9ec808c88d303c48ac802b13761c9c274408d81e24564337824f223e09547b7802b04a602348a3423d81e2456433782551ede00ac1299147049e447c11e877727b202360469192847b03c48ac866f04aa3dbc0158223137611a2112c0f122b219bc12a8f6f0056094c8a3824f223e088c0cb82250f6e1decab5904f045654cc8b4422b885e250a112c23d1ce103c63128f6f102e46340789499226503c611280f1102e4634a4591830c4a3dbc3c698950d8e14ac870802f223e55048a3822b2a051e3640b918d0c4a3dbc3c2c25b09f1089631282251edd18960788817231a522c312911f2a82460c8a393330e2e466a312c817231a18948b4953d03c5189611c80f1102e4634a4591830866015c014862521c2064c04589410eed1896017913301e2205c8c6948b23064fb48a387f90c4a00a444a82eb047a558227cc02f223d13a687089c9209d078e017913283c318cc6cb40a9820e071405441538d564632078c87b214603c4827815322d252ac7b78027022a54f4899802f045a447c02593d52a9201d425690e1031604b41068243228e1ddc12c878d297a5f820a9c0f1209e428c8bb9543200a00b40a9913303c24f6c0f1911e83c3054c8999543200a028c089862b08a2464c4eb87850f6e1a9c8cb940f0446093c0f3911e82a7550c802862b0c8200bc88f93db2326114414187bf0446503c353919681e3428c0f0806d00ca01bc8708f6f226600bc88f8027025a062c0278005045a552425680f1228e096497197e10c860b948cb81530f1e14b20f0d0a309f2447c27491330cde096c12c8f6f228e03c6013917701e2550c80281171bc207823d8c25b0cdd13e6851802f226645dcaa19533200a45a40f1c27f006652647b78239022e015c3d88253228e03c40f14325825a1ed2078c19d032e460ca4590a2805f03c47b7802f22d20896a5594d5231a1aa48cb40f1805e45a4014822522b2205c8c6864709f210e48c193d32a6643848278325022a03c480244f9902e463411291590c4e00a402a802f22d20b9c802832508d354cc827422580aa00bc8b4822508d2463427c852d1086465cab2904e89f300a44af4469805e529c8b44325805e45a4112891f0532015472a8e570f5e1edc3dd877b0a5a083c4dd91970c6a10e48c19177127a108428698a708d21232078c03705320894aba80a301e21eba0f0c21d232d00be43d81e1005e3dbc2179159043a465c3539192805f21ec3208063044a0c948ac803722ee00bca33914709f2257e3de8941a7b2247e444919289f3083ca7295230526413c87080652986501a192d17710f618ac03182252a86464c80281e70f5e1eec2969403232d078643d864100c608940f089411ede45dc017832522b2) (ReplayFast.packedGroup 6 0x16f46f745998e121cba27fc14906a64d3a25cc3cb0b9212e460144bf8b920bfc0e74395872a626a25ec76d1102571a25cc419039512de07c80f5004112062ca8929272d0f9e37983e68667082419943e786a61c7a1f1c3e30de60f9c48744658cbe1c6a220c48b28790f8e1f383e31372110448a8e0b13fa257c2d183ed07d61e2c43e959f134511061f3889513d510fe1f683e907d616ec3c243e787ce0fa4232855909021104228843f096e626425c85150a2e601425e899f129a1bd4061924d2aaa409225ec4650882168429883e707da12f427f814b097e20641f683eb102a16fc47d89f2896f119429884b70b3212f40a584fe8b3311042d084650ab2166225bc4410b4211942ac84b70b33239c48985c3078e1eb40b6899e896f11042d084650a620f9c1f684bf103212f425b88fb123513fe47d88f2896f11042d083ed09fd10fe22085a1087e11942ac853107ce0fb41f588ad111612dc0a5888d12de12fa220c43f090211942ac853107ce0fb422088a5115a222c2ce814b097e20843d0955d1d1a22dc449856f8e92058a25bc4650ab210fc456888b029612041f383e93132145428b817d11321bd4926942b216d110623285590a6217141f383ed07d611044d289db11ba16740a584bf103212dc4ec44ff87d6258a220c4650ab2110425c8913112a279225cc4650ab2120422089c70a6248c4acc80df12e2279434b84fe888311942ac84810e92249429883ed07d623ec25c8819102a16fc4f9443f88ca1564298843f0ade16644ed88dd0882200440d878e8b3315bc23285590a62166447384411002201c1f383eb0176168422d459988ca14c42cc8761103e1e3e48284b88ec30f9c1f58809115d15be23285590a6223644e384bd1056275225ed651090110fe2328559087e120425e89f90e92058c167894c897b11942ac843f138e14c4473844110024c643cc872b138e197c4738081021e2494ae2972b20b659cc99b8989028202c44a686c3051e02743378f66887f119429888fb0972207c40184650a6210fc4ea844111e510fe41087a1103e200c24084650a621d240b1843f1d1a110449f443f87ce0fa421f88d88973167424084650a620f9c1f684bf097a052c361821311e512061f189b507c612e4483846511aa15644db8531132a16fc1f183e707da0fa41f5856f10b6037c240880f103620922b7c3e907d60ecc1e689650dea1a5cada44b987c6119429889b10b820fa41f589910ffe203441b446587c611944ca83c1128226d2232c46509721f7c2e2887b0cbe1d842ab88f28973171443d84650fbe2752232c56f0b8a0f9c8c2915b0bd656542f7846508124fdc4ed862f214a12e48ce456f8e92171447085a7089217a4245865f0ec2155c479888b11520fb41f585a32d321e3c2b7887d101e1e84b0f88e520b625ac4a38909816228ea470c9c10cbe1d844e0855711b91d861f383e90ec122a62df88e090f716a43a485ea896f16fc40a43e387c6242425b887b13ca22a4a3144b790f60f8c2a584b711c122a64c382d5115124261dd887b128627aa27fc3e907d62644241880d0ffd1166245946287c711644e083e31212171c224853112b213fc4b943e393260f8c46c499388b2270422485c5139608c44cb44498b4e11242f448bba6321e64b9588bb266d26461f383e9087d054e2e2815293171b7c9b4498788b2122c43d89d8930313c4ab4497392e6271a4bfc0950b1921ee2df83e907d621ea4bec421279617dc002840c92f7103439949438a7e250a4bac651063d25ce25b88d892df258c40c444187ce0fa4040844092c7170c40a495f8b7e27aa487c701005d11662d084588ec3453c8bd94a722bd11661f583ed0ec2170c40a88050f1e21f422c9322913f00fc3edc06b012d0f8e29884b707c6271c27fc55913950f8e2de84ff07c6613221fc65f087d1d862d087610776243c1f683eb0fb5225e0a0889e8ec31d841e888970b42566416383ed07d625ac1dd87db8b7e1f6a3efc3e707d61f7a44bc8a90b7e225a4acc3bb128512de1f383ed0b3a052c25b976484631c04118494387da0fa437996030b765e124a0d38910262392496c3c52b8124962d1859d13f120ae2d183e707da20aa48fc7992e8d24162d183e707da1b2c25e482b8d9620acaae48fb8b460f9c1f695b70d965052472c5bf07d20fac41b48af8176116a44fc6df26351d861f383eb2e0e16843b0489d8d1e570222cc3e707d61a9c22c48958b860fa41f58894912f0fa41f588a9113e21ee43d97b0912b4c8443dc68f2b9521561ab80148f5b0fb41f587ac90830ee41ab8dee8f5b1eb40df47db8fb64e2241bc68f08fd20aead5879a8fbf1a0c3ef47858f161e12412c59d029612fa27fc3ed07d205bc27f4785904a1e12108c32d0421209e18881ce902f205c936842f2531205e21d8435249d1ff6309939d11a11fe62cf88b28f1f0fac1f6878a8f1b15942b187858de613f23bec3a51cb91dde1a28349067e2c423add137227e10b489c47298b521cf2393c06308565214a3f8ed48e170eec1cc986d0b2a0f4c38887172b62611a336c3c50c4b1a5c9f946138b2622ca308c75522f1181e1168239235117ce48c94728a5338fc6854501a2ca13b48bf44f991de4662274c0fd056512bebd8868f10a9127624e814902a22cf224ecb130296341a234c1192e9d)))) (q (q (ReplayFast.packedGroup 6 0x49024afc3bb078a6172413c3cd104d257648e858c902f205c71c4959880a61fa4a6c017095256024a3c5550a8e2d324a1c7df1735250604b940700ca072248fc5c9079a4c740e5817d0621241eb1686f5067e56ba456c6f5287e58b235cc88b0ec257ec1f6888b016a058c45680dd0b96165c35c88b3129220ec5848cdd0f3222d2445c761016a1d24445890707da1c04017891b1161241e3b080b50e92222c4a08761016a0eac1f68701005e247ca8c890692831d8405a874907da25041648ce292831c042cb802f1292229248fd3730162165c459883910764c343cc88ed123d1e563ca9878915b165c4568949161124fe45582888d731ae42cb80bb1292333a494c30522d9249636887228f53038c2e0977d0d1e1ea2305c3f91132182a40cc819055d1c7e182871e923f58b4678481f8a9e207a48dc5b52cf51aee35d813b0955245e24889158ea645e245fc073117d244ebbb83f4921b1bd4695490785a623ea3b0c76107d92416b0b8d2a8ec30b543b0484785b60cfc42348fb8dea3032479d73510fd23b61ce81b691cf169c2ee897e91cb384ca1c484f81b2213c80348e1a6fe4c823b0c7611a55067e0cf876291bb1e6498548b18dea316a452c6f51d2d1fe63fc891f1075213e05d80b918fd20be341868518fd02d605a887a87c716fc3e740b5816a0b541f6408b87c6022a3f5c3e3109d1b261f186c88ecb0f8c3b2475787c61d5a3b1c3e3105d17d61f185f48eb30f8c3ac419f87c61d8a05ac0b507da067c59a87eb114a0b3c57a48a5914a5adc56448a584de0ea41e481ab246262640809623012a0e423f5c19f07da0b24584419f833e02d43f588b1114923562ab88c98cbe1c82458c8c907da5a6446a88b117012356b5b83a9268e21f45ea932b175523261e488c92bf60fb4b07969918ea312c32f96492dc12326c4c9577246204041e483ed0e0200bc69b8919012e02542e385a701023d8c2f28919076e025c22f86389163042c45848a587da02d446e810911ea1a7c46a82c917211fae1f680b5119223843f596b7078e2294a0e88b091c30f24918989902020b64b4c960f18fe343c1d48dbb117d23261f680b511925cec3f588dd8b8e0f2cc4c95012d65232616c8cce8fd70b645e640bd81b202f20cfc19f176e23241f6419f816a0fb446e969918d2171c1e681cb02ca1fac6ad8095010222fc67f8149033e0cf469548dd87da0b2465d48d98326438a46ad04d01c2038c66b48c9821635aa44cd15b112b17948a7466d8b46571205ac66d016a0fb444a82d51669225605a8895113122fe9a08186912b165445f8895108a1fa46f487df1a8922fe2ca8d6b0d1e398c6954899816a0fb416a8d7891171d846a740b5816a19b63368da0897b12f4b00466d87da2d6c110960f1a3d076e2d98b4e816b19b444583ed016a2d3cb3e81db1c862bd205ac66d111602d444c83ec914b5a74ba38c7e91330f2c0d588bf114a0ea444c48a5914a59f4b078c4a917f0e9c45f826f2f420b1414448bf8b2a2294b3e90732d0e316a452cc870b6a229245bc0810cbe110a458d699190d22be1ad8f048cdb222c4578b091116165433648af8b2a1554b438949195919b63368b4e915b16d42e9883b0f322524b488c9c912b1654459488b96ba165c2aa96871aa121ee3b08d50816b0fb443d888b16b635dc5ef82211a3e0ee405a87e1262a5ab46cd489386865ad2445c88b112616d4408c5951021224e1f6887b1116224c2da8595166a174c41c93152e4234aa449c2d5176d222e5f0887b1af22d741cb83db1aa121ee1f6887b111636845ef96b71b42323c11097c51a3d222e4498ce290f70fb4445889510f62d742db96b7115359ec57a487b879221ec13785b70b2e1cdc2aa94a090f716dc43d88a58aaa59fa44cd34712f122369a3883a91170fb444a888d16ba222c584488d87da2254446889519ca4ca46ce489595922f842ca85552d0e2eaa449cbdf2652366a446c88d262a20e4464488dad765c84656488ba24620e40ed8b4e90f7379c62d48378dea2eaa415c54f0d965614adb421bacae086c039949a904b4c34b8948218d2e5722349c5c10d2603bc3d493f8903f05346d9471f8ab646121f6c3ed0b7e2aa21f6c3ed145e1c7c558881f1c162a341cb8a7f15521a3c1a287ce85f34c6417c481f9566207c546878d14fd207e559871f1562208455483a9104a298c9a3887d103d209655483ed145e0f2c34785c724620e9414995c70d3e5acc43e8e5101564c64b278aa10b4e0eda410cab314a24d0c435930d1552207e9958a7e903304e440c41dd86ae077240cc073030d20463be88018d4e61023efc68f3081039e02c80e703fb1e6498c81fc8f5b1f8441c886b07a622fc38b890c8f1f042482841fd87c60e942d1972b036e593c096802d2a5503ce0fe958701e51e361cc959f2606626a3c2c7492bf51d8638081d28e3f165c38f8551152d1c7eb438a7e887f2574b4a43ed87da2862193c5a1078e252c193983087db379c53f43eb8c5e10221f1c3e30b6a165c1f683eb2d1a3cb21f4c30d26090f8e1f188ed07c627b41f4871f13f61bcc2a19377087e20a43c6471f87c627b4347871f0b7e0fa41f595cb27111c7e38f83e3078e0f1448b800d12ed1c7e1f188b111da08844c6814906a627b447288110a465c8c4e7471b81be12220bcc39702f2) (ReplayFast.packedGroup 6 0x1fde1e08d068d73009c35c446980ca11a2311c6230fed2aa69b1826f0792617c1d48aa89a370ee46f74d0f9c365aa2683c1731d311ed601987b499d3032c09441dd8b2a0e642aa81dc95230d0c5484c9d8aaa4fc2647c6832b0531fe3ef8c9a97bf4ca45a24b81825a022a5b1c27104e6113a46ec3ad2f3223740f6836481e3032c14593db01e12a4e2da8e1e95230e5cbe64a61829633f252fc2ff0395297601d812094a3593c51bd3c12be12886173828c93c70f1434b91fe93c358b457449ab8d22298249cc2c9059e30c208bc1171eb9099636f84e681ab0984132803d012d009e4d5802701aa57ea2c0c2c52f4103564d5802707920ea42e580d52f420d6c4f0858104de172c2488e41058a0a1c4728e4681ab26ac01385cb13c603542c0936281ab278c4d58027079209bc1d485cb09221d2c39293631c820e4449c8017001203549b949e39356009c4f0936283e307c452447878f0e617a4f0c9ab004e0f241d48b6317012766b438a0c9343191c2924225acae08923b8ceeb25a110460ae90a487ff00fc2084027804e0ffcb5780270ee226842e5866f092660ca1ffc771004e0ffc4d0ca37140a26461e286910aaa39fa1ffc66f013a17f214ec59312910896ba98a5081531a446e74027815226ac1d48225004e02a404a89ab0ee2172c1ad86c1134216acb9e81090926278c8b6422587b20f2c08440a993561dc460185970b96124c34f899122e60a74822402781520424013822504aa0ffa4c8ca211ba229821ffd4fd0b9612543b44103a7b60a22013c7710b96124405480272752040c7b1915d086a10bc8b7914d0c925172081ca9114ba2a4c3498a26804f1dc42e58491020602a412f826527b63d8c8228027229a39f4217915c820702a44d583a90206095c1ff806517bd0ffe0818251044b02a43b885cb0922411489495730532288452c816d0449040e05481090205089652f8a21044a2962081c10301521dc413c85cb0d8212544c890451ec615841ff90d71cfa55cc0c5909709ae13548ba914d0c4610ec217916f22ba094c12c85132252445401782118c7e0842213c02b084d0ffe822851522ba39f421a842f22de53848a64103935602a4081835b0ee2172c36084950baa411441d87992ae65a445368a5714de1a4c51140a993c226ac1e585c90752072cbab817d07fe17244d583cb039627841c283a903560e34054477193562764afd8770981b091c11c91d28f1f51f4a744771935627643c7980505a61dc2603cfc921fe062c860478f8d3e27648cc89ab07520f7c1e5809f0f1e04547b8825d17f71aa48c74be792420a1a5efd3fd288e0a1a20ec64108392eae38392c8972358b45924b55875239ca559d3311111276655989ab13b2172c51d80d126c6247c2c0ca3b04de0f24bd580d107520a243a5938d0f3e4da4bae892b04061ba412584a3139a506ca1c893900e201b400c85810a5d2ace4d589d90b962e449b18ab3079209bc1d4874b092200645aa9725283624e416297c092730f2413783a906c60b8c9c689392f564c9a5c8c9d9170326ac601808984de0ea40444b6384de06ac48f81f101a22aa41b14b55a88a0fcc36c4ab38f0e3752558c6d117b92aa6162828695431a3c58247718b2e1dc254bd68718152a362518df694ff15c4a3d49eb822a41b24ecc5cb092626ac4ec8109079617244f5809d2ac529261e5836307b119c62fd867093b327ac04e8a7e8ee329243b889d894ff172c24986d894c75a1c6544a51ae3e12fa524cbfb0f462d8a4f5c9ab075227ac1ec83cb06fe04242e5874b09261a7cb85913b208a45cc14e868f19360cfc6544a2f83da22ac9ab4a19894627e44fb809693fb09c405749fba6661cf24fcc03f007613824fbc06700d657e233dc5ad0e7a19ec127493f83da24fa4f9d3bf319227c61328db704bd27ae2e5849313d6042436c946713db45bc355917093d726ac1ea85c91806072cb72973d280e5ffa4f4c4392a1d27962e58492811328ec04482888227044c83749e3879617240d581cb064a02ac288418983123cec7ae819b1ec9278660189aa8ef31de48af476993c21da495b49e18d4e1aac95c49df835a4f424eec1ed2da64d5a072c0e101ca2b124edcf2b045e3c9a4ecc94916c5275e98a97a893ab10f421b8f9e936f26dc8c749d39662042c55f483190624e74aae49b593a626d45d949d381c603945c449cf8ae65a82179c5cb05e5272e0cc8f7093931024317980692b31b844ac49c78946149403a947893831fec20e49bfac5a350a4ddc6470a55245e2e58916864316bc19049b990aa282a4dbc42d22d526d60708cb69363552414549ab8b96245624989148c23124c308413184de04c24d0c5cb0ac226824c8c5cb1321254e4d589b1085a254a4d8d16108763d824d5d14b22a210d47af49a9835a5e0a4d1c361069a5c224d0c15d0a8a42644cfce6d142e0524538499d893a42924ccd7b7141d265e1ab95f4932b0d841a6913c93270a3414580471241264624a916c931b18fc3138210931318c41314987869a0d8489d46778cee1dde055844e869b0d343bb4979ade2113a3bbc77712f10d363bb8357069a2c3a4bccb1f06a633a24bbd4551a061b2c67e49738692301a4b8c555140525be2aa8a1292d737a419c8a0a92cb15848c24113822640c24b1d62d1945242eb38890b1352)) (q (ReplayFast.packedGroup 6 0x6cc566959924622d4cc438b0d01be116e223892c83672d2c0d9896a87e70fcca2241b3879209bc39b88050f2e0ea491d85c3169616845a99887088e4c84a32887d11021e2c3b68a3b08fe02c427a81b311da116c5ae8289163a0fdc258830d0e662d623d4c7a916a5106e32d865f083525ae586869316a51fae09687ea91c3042c5a9478d859a2bba3b9c16502a5167e3c6859f16922cbc3b982d514251dceacc82c71605167e4708b1515261a0c2cf83bb05aa323c1668a0d10ee281c16382d12df20c2c3f48a09140a02c43b9896a91c31e344708b3916be56641638b0c91c31e344708b1f16520b1cacc8afc91c357b4435930d26562cc4af688770fd221ac986932b11c21a0cb7c80b1114600541638b7315ee0b043b98b0a96e7566458248e196620e541638b1b2b322bea3c6c8e10f192c5659c82d514392a4e16c8a0e91c3238455f8acd0d060eec45196f906162adc16382d10162513455c8773156923864708a93163e2cac34195ed11465be4af58ae905a202c457e877315a92a4e5498b39064e0b1c05880c3161a2be4137935705a22b8a549ca9316624c849bf95ec91c30f1c4708b25163e2cac587933f264123862e188e116722c74c43839706721f3a470ca9316222cc447098149527167c1cc96ef191d1e365a58b2f16462b0c2e1878c8f2b05cc0b78ba68acb14f42da83c10df6183c2b293e2887f0fc421f896f1a7e36443ca932a939b1a3c379873e8c1f54940b9860e929309d4010453782e61bec29b47d78fae14da49cc9391b8523a61668b72909f0a24bed873c8e3f172c38f47ad86a629a221fc01f087d183e37d9630887f10fc30787ad0b6a14f42c985cd10724c34a92880d107613cc53d47ad8b6a14f42c985cd10724c3441d87990f59183e1f8860e8f5b3c541b496028c1f0fb444586b9109d10fe21f87ad0c1e14f42d885930ba220e441d930d101a549469384f3888e1a3c27993768c1f14f41f885cb0c1e03f46de8905117f54042468ada8c1f164c2d885d110724c343079525101a2ddc654470b91d2326a21fc7ad0b260fc42da870b087e174c4a48c69107632ec3cc83cd01fa048c6de826f2b8a15fc15788bf19fd1c2e3d683f10b6a164cb4a8949107220ec98687990e162414af48c5b2656321a482c0fd07960ea41379363139a2a4c12596968e171c2c9958cd68f5b0fc42da8593162a174c41c930d120a1eb4a928ba2920b24145db4b77888e4ddc34794fb08fd2a4e07e978d1b7925be380815e8f5b0f1c6e3470b995a571c6a2459987320eec2da986d0e161eb43f1930d26321664c2346138d1e51921f8c61307e216d44b78027142659ec577496f8c263274006859707e22b0c6e88b448c27327454983f112de165c2da800d004e59ec309496f87e23274549800d12de165cc174a9387e22ddc2cb8a9296ef0f1c2aa85d510724c346f393891a792a4e4808ba68c27240462a43f587ea2ba21f8ca930c260fc2549c6130b262ddc2c98a9296ef009c2da85d310724c34522932b149925c633b8b77089d184e30985c90246327247cc7df1589184e30988f90b6a164c4b88daf0b9925c641c930d2c5a2af248bc5cb2ec123e630985930b6e174c41c930d26422e4246ec35b29dd184e30988f911ba245a47ccc9d11ba009c41d879911f225c46a89519059e36aa6a8d5e905a62d824b8c8f911ba164c4b8983c97f71a0c64548f991f223741f8c0270b9603641f848f990761e6441c930d11ba009c9908d508eeb4c3498a97a911f20594b7f47578eae1dd25bbc2770561251607b80fb0041237658a88dd128a61e441d88450f321fa4c1282cd07ea2dda46ecb15193a2fec2e58753134636dc46e80dd2fd225926f0c3652fbe45226dbc83b0c2523762e589a311ba37ba5fdc5cb0b261d4c4d183ad1b6e2fec8a48839261a4c541378e051bd223e406f80b1050e09340904bfb86ca20e498a930d11f24c8c1298bfa928b16dc2c9894510761e642aa8de730ae0d5c6f04de9907220ec98a87992f5206340d94de18b6e164cc3b85d1107621143cc87e9002a615a5cad45304c50d3e1b3914910da0d3ca2c4b65a6562d9258acb15193a37842c985b51bde2e542aa9687087e2dda5cac5b50792164c13785552d0e57dc6f48b949bdf164c4808bae9bc3378464e4de9aeba5e826f0c5b70792164c6db883910764c5439b879927f609bcaf48dcf9ba2315a6ddcdd1188d36de2db859312892c563958c9d0b961d2cafd95a7074e1cac8ca960f06692b6e09281270072036a199d35f0dea2c541d3930707b22b6c19b83328e7f16d4b42873e8ff7024c13147638ff61d8a6a1c69f0e96466264ecd43193a2c0cc3c8839261a58b46534c9d8b2e0f1431283c5168a1a4464e4db38aaa151c5794a639ba2298a5c3d687170d36be2a88555158136ae5ba8e77156d19e633c844e9b4f45cc14d9128884f455489884271ed5368ec2c81209b431a0c3438af89b2f1a0c3438b849aef1a0c3438c5e95a72b740a88ad29a87164c6a189490aaa15445804d438b26172c246869f1a8645ca0d1c35303453546af48a4c8cf319e41c84b8d8d1e2e326a1c9490d1e298a69bcdd1160934ae2aa85510a8e2cf2683c1ad2a6920861e28820915b0f044564179877e05e249cc2d5127113fe1ce84fe8b6716ccc4f423189d608c2465c0691195) (q (ReplayFast.packedGroup 6 0x2f7c15f8bb697bf0afc5854bb7995e307464f4ba786a633ca5bbc9132e592dce48982bf19792d2e1b5936491270ed44494913859a317457b891315212d261d79768968b11c42398407089a0082577c2bf193d244e98197b11911213e2d08e909027204c48943718f960dc4134884e95c71bccad7934c95af1c04b93802e95ab103426f4825982e0b0c65e429f8dea239416d829f065d1dd64128774909f0ec44274a938b8203bc9b84a5f8cc25d9a510c2d1058e2ffa3abcc5d04870afc657417782ee1d5c1214179868a05e20eac1d503ae1f621cfc33f073d03960728b0501c62ae24fac68f1c9d27762dd86f32cd258f24e9c5a90e9217b238dc4150d2e22e427e81650ada1c6ca5249c181be57024c3c85b039a52941bf817f02fa28824c2c447113925ae3488e4e925b07b4a369306922716e422389849213172452f48abac9a0b6cb25484b8dea0cfc47282db2bc520663798b088d7b1bcc5ae44f58b4a138a22ec3a517f10d065718341165504be0f6935713ba04bc4554297ae4a6242118caef08410306b809634817b03045a480bd1436088458d8b29078223443cb930d27122d420d9c0bd14360b3c57b40bd89ea03045a480bd16a2111c22e8af7120a2d443478b0b078a570406f8c0316b608c459440bd818202f427a8b49159606cc57b8297079209bc98786bd0af2002c011821503ee54ba35ec01916521bd401786bd10950a5e0d98af70b8616841d58b0b264a21f444187990f563814161829715c22ca44728b1b06b6206222ec5a10d0e030caf4958d08b923961ce964c83671a1c0d94819ae1a383c49f479d903200620d9c5a1036513d60608b37072e2d442df868f2dbe1f3a060c0bd01820fd43a4892c87eb1d24ae940c181820fd427a8aeb057e2bfa27ac3f5059a0b1c57243f587ea2cbc57586870b4257a4061879d1012117459843f58f1a21b416683f5072e1f843f19315261a1e642d095e90bfe06dc01684f490db0b3416a8a068f17274c50745018dea244a060c0c1165e2d142df83970d1e1f3c1a28b22818302f40608908895f00bc9b391810e1a462a193c3b10e7a5e9cbda420f86025ed20fbc3b10c521cf2060c1f70a0221b406082230cbe45bc19386490c8e18d432286432252457401791731b4e018c10786a715fe1f0c25786638de62702280c1f710da0ccc2f285dd076216a4392869f0cc619bc19386490c8e1804322802f11ca040c9ed89fb27de0e141c58b630522136418e878b0d2214041638b3491cb0ec43928e830c72047c08e825b0122024c478970d050e24844a6878a8cc7197c8c486910d4e2bfc2578b048c7b494c95584391f7d0c9e1d893350e5107de1d8826f02060c9c4b5863d0bca453432f916f0cde198ca0186670c92191c4c382b322ba4d5ca1d842f03ee3d8a331c3b1135d18f61d8826f020618f458a8e132e9218e43268655278e0acc1e688e48c7b0ec41378103162a384cba493c90c710c9e2d495990c7a17941d8826f02061c9458a80b1018e0c9c720914d0cc618042278a9313ea45743248643085e0acc08c8f629527143457746638762284c33189f494274f2418f97f28cc719bc4d786668c7b56641d8826f020618f433186490c86191c1598b150162046431c83268cc718f4acc83b104de040c2d48b1501620c9c50989530c9a2bbc33194609427047c08c88050c2d198e08d811f05664efc4a9463d942656641d8826f0b521cf49b98289266a02c4063802315265e749f38327005e2b5431e86630e2244fa56acad715aa0d146fc4a938c6207b4374954b0d6a113c9ff83610bba48a2509d599152617dc50986490c8633ac32382b30522061407d8b1505ce046c16e8986962b0ec49b94aef93662012549c3b10b521cf499a8a12864f2cb456083271641284ebd38361069a4504355913e92d72cb416a8a10925b1a7c2589198921302f4463c5a907624e8a460cfa10d6238ca43acb3302a22c42436cb2d058e2c02402c64d277e0aca1a8c86d06a251623d4cb25068a2cc23c5caff15f6253c58440c181822b441688afe8b3f2c7c1a38ad686670ccc57f82d514110cce16382c9141d030616382c315ad02f606080bd0e9506ce06195e90f3a202422e8b50818302f45a48b5f0d06465205ec59f017a06cc0608aef06660b3c50943338d0a0e8c6f9886b06660afc581433387925664561832b164503062cf80bd03660304341833281831a0caf688a32df203044358875262a4c34980972b09ea2b94ae38af089eb230408782932b322adcbd48e0526422e02199c0d9200202ec0618a06836702f419981b3142613d41648b0289eb0ea49a38b4510fa4cac59141b3817a0ccc0d984f505b257b4435930d265a283227ac2d9141112c63488aa0836706cc05e4333817a12c427a8b0317be2b0c1e59899168a0594ae3887d10fe4c643ea8333164513d6acc96b7158512c605e81b3096257b4435930d101a13d4ae3932d164913d655c9231160a037c2df9610896302f40d9810f0b861a0c1d295ed2df25e3c43588750182231c98a930d26025ea4702932117025caa0d9c68312125be205ecb4b03662be46d084b1017a2872258c4b1057e2c32258c3c92b322b341658ae3260e2cac9a28b1c83672d2c0d98a1d09622b3491880df16a6621c2df84472b820da46e544b196961ea450e41b39696) (ReplayFast.packedGroup 6 0x61e441c930d0aaa16d4b3f8c2d0e161ae2013c9630036009c1b4c3f1087e2c0c58485930a761bcc258873e804f009c50485b50b2e59ec2e98ae510721ae498684b10fcd009e0138547134624342a385d50d72172c1b4898b0e96385c2b282d317e90da641d879910724c34379960306d25d8c9bb8cd49347268c4864027804e24362cb890c804f155401389a38b6a165cb3f894a92c7006c00f8aff30f220e4986896292972404617490d92022962455c6032f851f162aa8ae68d7f25bc44542e38d7e0b8a2fac7c50be92246b9e9890904f1bcc4864805869258aa3ffd369100a61f23ebd525163d1f4e4808c56803f0b1c00f859718fd007e163801e8d931c04452802e8a8f155429d8b08803f0f442e58753003e03743e985470d91007e2cb801f0b322c323e9c5970fbe3352364c5d51072211498687e92f622c145488ca88cc3024c09441db8b62076a29bc5af1691109e2e593550abe46121b5c6ed00822972160cb290df62d6a14fc3c32bfd0a664ed822d048e404a114c2291efe473c11a91a6848309c47de4229853208a41208f90853348141138fd884e739246d482411c5d09c64ea863c848745f47b481992139089603693e51d15086e84c908303263cea107cfbf303a10c47d741b380921032066c0071bf501ce06683b100e64da40d9987d003a0dfc107830d07b1083e06680730366007413882730762033c9b9980f0d3e61f49b4821b2a160f8409080f9041e093c524981104b2092c19293cb2ff5086e0668073003a09c49b4987d0c620ec40679373301e1a7c29b810f043612b411283e1024237d40868e8b002200140ac820304b2090c26984272311090e8bf909f031e437a112c0cd00e606cc00e837f07620f6210dc0cd00e60ec40679373301e1a7c107c5611b0e45fa104c209033606747a54209a186065c7e741b3819a619c039c0cd07621c940d9829f0356082413780fd079a04c49b982af2682032c173821500e6209c10785713091082614f81b30a6e03341d8836b07960f6416083372f4e086cc07869f2262603c3eb8243078216fc3a2887f0ed6082466f8bff0cc21bd42a787208413082414c8224897312e441496c28c4f032cb55436b8d9206cc3a980dd019a07b429b97370c4e1ffc1e286a11aca35cc2d0814b06d51a863e98a9086d71a846b986f5265a153c43e887f0f32148c3ea876b2ec606a4390836b2fc91ffe65e8cdf2d7a23f2313cd2d2d7a1ffa14fc1b3019a0a7c313882584de5e841e4975c8c4f033414f81b30a6e0b043eb8de70c4e2e4a160d70b06fe4c1a14fc29f05820d94b8447ff91fa352a14fc1b30a6e5cdc3a980dd053e14dc06681b32e1a02c4b9b8de71a5a5b043ff46c99442209214fcbb917b60eec47e41b3819a06cc14f826f035601f40988dbd271a5efa14fc5370d920a7c67946c98a6e268c0d983c9019a09bc36483c1183a2f3c5eb85a112964e22364cd41175a168439b96d48367268c29b81b31a22327c67983c5265a0d2443f87d5053e345c4c280df1806347c14c9718853f379c5cf41b3819a268c29b83b103660a7c44883cb0b92300c52481cb2eae03d40be82ff05ce024c3644891836622445db8b92912322441ce82a1183a1e5cbc58bce912335044558bac853f14dcb93829f195e2244671429fa6960f143a1887f11021f543b68a5f1a9e36546cd88f5053e57c252fc891011a197c69c495792321bb24a5d7452b8924960028158922756fc2c648eb96c61632455d32510fa1e64bc547ff9296350229bc0cd0a6e02f40679369003a0a2c1bf87ff100b0c3423b47ff819a02f400e826916a22c6c1ce85bf2c9a2ca23ebccaf0586303a3abc5f70f3e5afa133c25f2c42099a193c5ad064d1b2624681288c4f0b0c5b74537819a619c05e44e9877627fa25cc5bb0a6d119640293c888b75ddc00a43bd8b761fdc37d81730fad0bde2389453124509f61fd8b4484db4e2c9f684e8844b603c5ff8c2308b6309a0d9c33d174d05de2a7892482eb0ef43a140cd82ea0bdc0668175122631ac644868f15ee0f2c0878c3d0d3e317456b8c0301ea0c940bb8c4d260e2fc41128209226105de60180df0d1e0f142df839d0292427c25c80470092400c88e91550c4e5934b7395c904da255a066c1b3019a05d41e5930715ae00340bb424399b2082461341b382ea0bdc5b940cd82ea0bdc12181b302ea1a7c56b8c0301ea0c940668aef301e400c13e82bf19b232bc2df88e488870d64195c661011906ce0ba81b305ef003456b41b3836605d412183cb0eae2b5cc0786f5078217243a081cb10fe05943ea87dd15dd090e1b08913166e34041a9970882ef0b2cbcf4175af2605dc0ba8bad15962f5c995887d0f323a34bd38bda82ef05d45cf839b15960d4c0a48bad17ae16fc995887d0f9622aa0bacb7704860f2417b81751bce351c990887d0f323a34bd38d4a82eb2ca41d0832b0f2e1ffc42f8b512f4e1bd4ae780e92ad2220c3d597a907422d5c2ce985b036a02fc0ba8ae1068e297a0bacb5702ea1bd4475810f044605dc5a08d870cbe119425d844284872f7c6f3824285ef2ddc5fc8c8f272a0e6c1e38de706a6269c0a48d470d1e4e24989946510fa220407680e902ce1e643e595c50362159c05f876510b2269c1cd827f04fa0a0c17b86750d92196c3564c8f87922c6c9a28b2897f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243459383452d2a21143f4982a847701441728a09042a09bc00e83f10e3d086602882e51412209448b4215842a01420eec05103ba08564a486b883bb07742e582e51412014421f82150e9657ec1d6826f019e4d5c1b2914906ae15542cb85b730ee17444468d2e83bb172c1728a09004e014421f82150e9657ec10c86b90b62297452f83bb03b908661728a09004e0144afd826f019e4d5c6f0421584de14dc9b483e92f4106f656485391581055e6e88af0825716541d28a58819353dc3a1405180a210fc1f880999292018638081d3164d014610a842701320b9450480af004e01842988d2b1b5e2b44251859712b20144064809102ae0b740b29179023e186480391950506373a064c66f15b2026c03482f280a3026403082151a56165c0138daf05ca28247b880c922f2088c25680af00a2037c07d81bd02ae059416e40519ee2043c228905102420144233915b08720ff2064c66f0ffe2b62030c21522f2018410a84270b9602641728a0912ca128c72d80dd0b56461472c80af0526047408f85d520a2401c41d80a326320324111809102ae04ac16e81550846145c28890a522d60b7c225845f005a0a8c27391350dc2085c11e40c98cde463c064822f047644d412691208193197c54b4061842a45e41728a090132085421391850b96009c4b2806101f6037c7b88e5b01ba16ac2568e59015e043c22880c90446055c16e84230a2245ac22f805722b610bc1fe40c98baa20ec98c8839262a19bc8c782471c0a0862030cf710b5612b472c8e5b024e04848ca846108ce4f7c288850d22b6143c871916b0056187c017842f00c21002057c27501ee113406480ae8643049c09480fb07f50c664a488fa842b172c572821482af0fec010840702ae024cc1342159a5608542e582e514121d4c3809519005e25244df42158b961d4c3a582fd05ca2824a8c80270b961584337821522f60bcc123823b1eca093488b4305a99e049a179d40b2ade17f210ac5b505e626b441c930d0eea085217ec5f70bf20c82179cc0b15ba379c5b642a78bae1a6204cc2f30132172c572427385a20b2c523421993b62d8204cc5cb01321d4c179409981320c142e5855b230a026435f421596ca2daa04cc21505ca2824013951901324ef49cf806f0b96506c0c0827281330b9450480272a3208542a2972504320264153894684335c9410c8099054f19bc2fe421585ca28241e483a707be085401382e514121514a8c85d510721f4c98a930d054e0b4c9908a02854f2ad4bbe8a04842b0b9450495190b961d2c1d38215014109ce2b0852a843317549ce8610842b172c3a586d70dba0c641728a0907920e9c01383e5061e0bf418685450d62597c38c8929042a503c2ea883b0f321844a0582a704325cbc13983908e3315142e5800513ca218436c85b50b2e174441d8799147a158438c46118b2e1842358d4712f1a5d0413a80d31e4a248c2cb8a49143d0856ad282b304320a520fdc15703f65ff203cc091042a01e234ed7bd10751a2e7d088c10d621a743454b71859a2bd25a4d2b521fe13bc9434b45a78e52e251eca35147a3a345024b03981a3e0a577c2b3055e190c14a4acf8d1e35a20f9c1f32e512526275896e9253252410f4491a1fe48ac0c690c084db0e842cb81b48203136c57782b2804f040401384eb084d0996355918e8203172c3a585cb02020b94504826501fa124401384eb2f4e172c2ad892884cb172c3a597a70b96009c2758753293604042ad830522da09b424841018b961d4c1728a090b962b3c58183cd020216ac16e831102ae101c0e5857b04ca1d2a080c02709d60c142e5855b05ca28245818101159e1c0486c802f09f6457c8d28e4b2e7d2c0ea4d8acf8b962b3c3a597a704db0b9450483cd004e13ac98397a104da172c2ad830515f745ec355917c959f172c5678ae5af4e1d2a567c02709d6172c2ad830513ca45b21f2c2e52f422822013c02705ca28241e683e5001a4c1c3808905005e26fe45882cb11f50f962e589bf13ca0f9254bcc2126862fb24dfc6b913ca5e9c2a289bf22d903569df80d4937f5e9c2e5856091bb0e9c46e47d390761e6441c930d172226fc2c88e8d0fa5251e50282cf159d1846308814b152d18460da83a117d2240456740278c22251c57285cb004d2bbe157938d0f3e193414a4ae585ca0034504493584de0eb449a49478c220b94504800d0e3d15162a28db32cfa251a308c7610b9618442e5853707e12b4625193b081cb0394ab94a639bae3d4a52fc565175d29762b28ba28e3f172c3a980dd0e3d296648181b49493281cc3b8a4494431cac3488d429413006c2a349db8e2a2dc24eac43f168d268e094812500ca026a4b5c1252bc204a24b1c43f1591252e34283a312d5243621f8b348fff091c8c747eb858e0afc5bc405980b21fac0da4547803e151c55c870b8b2e34da2a3c5470aaa165c53145478b2e15545c3436989f600ba013c755084d007e2cb801b003e009c1b48afb120232521b4c3690a8e0e9c1e585cb2ea20f2c98385cb0ffe1c2c56882cb15c91c2e1e585cb0ffe5e9c2cb894b0aaa165c2da85d110761e6474696871955151e57f85970b9615542a38755197e0e942da867f0ba21a1441c883b18624c3498c869f196e033c9bb93370d1e5c34383866f25d9151e2e58536804f006c0138afb14ae) (ReplayFast.packedGroup 6 0x7c4088a6880fb16d400f807d037a29c4b3d8c490a761ae20dec01f0a9214cc35c82152cf62b9a05fca7105aa33f203ec5970b6a007c2e8883910764c343cc881b00fa10fc0ed81bd0d72159405f41bd8b2e16d42e8883b0f3220e4986801f04da59fc62481bd188d09b65218e8d14e1076e68e8d19037b237cbb140bfa6d21b0c2ce8cee80fb165c2da85d110724c3400f82152cf62b9c35c9525161d007e136801f029204aa00fc26d0b2e02fc064801f00fa14c413d85ab037a128c22e883b116506f6064801b03b606f429c989f10222bd43fe8426837b043c00d8b3f029e06f4385869d165a5adc576427b84da576405f8b4d0b2e032400d85b30fbe2bcc3fe8b3284db02fc00f807d0aaa165c00d85b50ba620e45a9930d1ba24cac136424f8a7214f42cb85b500360b5459681579c86174a05fc01f00fa155429d85510d7202fc36686c12dd22bb205fc5cd1439007e03e855500fa007c064859700360c54127800d0b6a055c6d78597021e02fc00d415782ae2ada127d35500f9007e0a2801b079201f429d86b90a8a15542da86b9072a128c13d85af0b2e1c94298801b003e06ac2e4858d089611342e9883b0f32618c0a08a8d09c6101c12784bf06220bfc39d86512bf1007e2da86b90b2e007c6d787a32cf62bc200fc01f14050e561f6967b20e509ee21f83f111520fb20a7c53d090105161a685ca80fb006c1ca81450b6a165c1ce85d1107220ec3cc93192d22053c13683c105b64fc43ec868d04d201f4400426d957a09ec0068b26829f165c2da85d110761e644769691107e216441c839d028a0e54064801b062a053c1e082db27e21f64346826900fa1ffa0a7cabd001a02620a2c395021e16dc00d82930b2e0e742c8826d0ba2053c0a288391076022c2cf4801a72e2b323ffcab7158a2b04347865f05061ab2045d30d262a0f1c70297a9264655a40ea808a8ffb033c51d4395872a16d42cb85d110761e6498c9691272e16d42cb85d110724c3450e8b2b2cfe549435c8af88d67006c35c83a9111a52021cac5b5072a165c2e8883910764c343cc969111da02c44ec967f13c228ec00d43958b6a165c2e888391076211498687990fd25a443ff967f0ffa2004359839515d1200635c952530d22c8a3ffca0f072a28322e5c5cb30051f5e3ef8a6e8f3b5ec4553478d91c22b323b2c7df162d1c2e4008b42803f374450a401b8b6a007c00d462586a65c8a00dc01b0b2e2a847318afc8a8f1a3c65b401f8a8e57dc00f45478e1618942a38e77157118964c8870b078a165c3128ac48e17006c2a385b72bee006c38546b3acfe2baa11dc3b90475183e0138c4b0b6634520eec65f03b9173657c967d16a516c61b1809e842b085450545adaf665d222cfc79911d9164e16482cf05a62f922adc8750a1f052453041c7a79655dc03881c689f351d49e584f380e20482250c56d08fd120613d80270b2e175c58b427b890209ea18ac0cf162909ee29d85970de609ec2878b5284f70324379850f164a167c48381650d8636f49b48b05062a2bc2064c0c907e210fc13d88610b260f1c9f086f5164d09ee13d80c8853b374458b40c9887e032456183f1159216c4b4a883b10722034986859309e5032614e84f9087e1284064829d887e165c14e88f9157d0a762cb8027087e0a742ad8b11059a2b9c176868d3081156e21f855b165e183c2d8969510724c343eb455b87e210fc2d68b710b5a10fc3c6859707e210fcc32883b0f3257a42ad45ad85da1a342cb9840853b10fc2d68b2f053a2bfa2d6c597087e12c4c20455b929e2bd2279c4f3158913e61f885cb09f236f407e874b2bf622fa27ccdbd01fa06ac1e483f10b9613e445f40c98b2e10fc1f8855b019221845a7882101be526c0b2859f164d03262cb80c88ab70fc421f8b09160a20642ad44f984de1e7227bc0f92936019c09340c98a760f141f8843f03b6173441c930d13c60322250c7ff003e2aea23cc69f09f103b62d684e313f6137a045c08b08f203b407488150eca13dc35984a090030e642ca85b71002397237dc41330590ff637d83fc8c1f0fc4486427d8b5609f20bbc35302ed133e2dd860e81e7133c079407981f601e2430c3f113a916762ce96068dc316ecb3542718a6209c20fdc6e103f520be0658934826306ac09848258a8e327a3ffc2e5141119ee1d8867a8fa70eb449f4775835a253234ec7150d3a01423a9d02d22291cfe08e94ce8b230e742c8471fb13e347238cc68f154d1b763488b8c8d7f0a048be45918b22054413640bf852602fa34ec6bf10d509b62db869d0ba102a61e3889c80a316dc2cb85d10152014205fc5d300a320e498a97a910761e642cb83a104da616c05f812d262a0f1c0ea80508daf374467d46bfa62a4c344c097a88d631fac4744619859a2dfa308ca6b2d02310a2ebc53b1399175614092248b3f0cfc16d88ac8b331a3c4d5455b8a76143a29bc96f07d9143e347873e884f154c29c8b348803355c9958d2487fb23cca9243e98dea1c821f2d37f2b6d0d061e0898485e74c540e081d500b1091e5d7952517c108ee1da8bae843320bc64841dd9c3a1ab2028cdd12f52022c702402780a216d44a4802680a308ec10c85cb0eaa01441728a09042a077413780cf26ae0d942cb91490b3e16641a0423b843208ea013c3f1043207740138963168e)) (q (ReplayFast.packedGroup 6 0xe2c1e4806f00ca5ecc1588da90c1e59446ea8e4d0b1615e45258475043a37ac51a8685147d183e307822d1c61183e0d5869d0c223a043074901ad362404002870e920719bc0114901ad365f84117cdeb1b7e08bc6d848f98d961b5a3c4c5430f1123ce8a08f69032e4272476c59d0ff203bc41241d580e61d520e0c3a52bda12ccb7c886b005a4c540ea81bf17020702474d16b1ee210bc8ad45b78d0616da470c2e70515174e2a982c30ba5237e06784712a9261f2160c42109b6632213ec48b04f9006e00d82c091b3006cc074073803601ca05ec01b0179233600d89108a53006c29448c180365b3245fc01b190122de00d93169167006cb9b48ad8036269a454c01b1595223600d8af690eb006c5404865803630f2430c01b1725211600d8b0a907f006c673483d80362a8a41dc01b195d20e600d8cf2906b006c6a04831803634e2410c01b1a59206600d8d52902b006c5ed481180362d5a401c01b1ae5200600d8bc48fff006c5d647f980362e7a3efc01b17711f5e00d8a308f8b006c59b47a3803635ea3bec01b1ac91dce00d8d5c8ee3006c6264765803634423a3c01b16351cee00d8d008e5f006c691471f80362d6a38dc01b16511c5e00d8b5e8e2b006c5a0470b8036294a37dc01b18b91b5e00d8c928d83006c5c146b980363222359c01b18d51a7600d8ae08cff006c5ff463d80362fc2308c01b16dd183e00d8c0e8c17006c60b45d7803630aa2e9c01b183d174600d8d9e8b9f006c6a345cd80362aaa2e5c01b143516de00d8cd08b6b006c66c45b3803632f22d5c01b16a1167e00d8bd68b3b006c68b459780362f8a2cac01b1b19164600d8d828acb006c54c45558036342a2a9c01b198d154600d8c768a930e844324547878e170c45d887d0f4a55a40df86ef0ee515163388cea87e31a3c20a853f07e114f636f80ec8a77086c4e591848a73127484b4533a16613f685d842d2169138e85290e303163dc225fcf7111b24612250c02f0c7212748469093212a114c84c8727211d12269c686e48903029408c980a887f12045dd40c3803635ec061843f1af22ce42ac8d750a62357c3a6814b09022eec6ef90a51ace551430544819672379c697445d800e0014417810c88831054940443f803635ec21f8bbb2b3232fc06185311abe16ec379934d10fe22046b793990eda1c6a21fcd6f1abe10540618531053f0f1c34786f307e1030e6af80c31af214fc14f4427a4f655dc87b429f81860a7a1f8c5b90e8e21fc44093990eda128427e429f9ade1a3c6bc874d0de64b8443192e68187006c6bd85c51abe0a7c6ba874d0bd60fc42a580c287e3357c14f8d750a96006c6bd874d0bde17142f583f11abd0a7e00d89371af5051644187ab11021db42e080ef0d2e0a7c37d84888187006c6bd85a70b4a554caaa828b003635ec2d38d6718da0514061903287e3006c6bd85e30b4a35d42d38d6707f2499a08bc1171fe90e561b995088443006c110431580362b5a150c92705020a0c804429d80365e4213dcccb2b322f22138d5251951093e2d3844084831d346ef42158d8e173c01741dd8a622b8a0edc2e7025106f60de8b9d0d962e820dec6cd156106de0db87711dd648d438892ee836f1b0c41a8eeb25a61c5c91b417188ce55520abc24104e260ec31e414f80365d6a0a3cd57196612f46aa414598da1a1c6b341438de60f1cb2240c9aeaa1cba05fc6850d0631f2045c33f054101f600d817080a3006cb934027803635b200fc6910a8d006e013801b00fa01440a28905001a022c00f860f01160e9400f807d00a2006c0a2800d0b2e03240a7867f0d0a1ff405f408b80fa014400d800d0b2e007c0458d210bae3462045c01b00fa01440a28dbd02ca003404580fd0b2e032400f8315075648ec19b80bf0742050c97f883b107a1e6429181b70162048403d9355034d050e00f8d150aca33b205fcc470bae312a045c05100fa007c00d8481001a2c62028c07d0192007c00d80bf0b6a01440458ba10efa04ae34287fd16e9022e00f8051003601f42cb80c9062a2dd45cd868f25fe20ec41f879910b207745cc405182ae02fc00d80512d6e16d441883a50b2e01f4087801f00360a4c0958903028e050c82d808b107221ac2e887150aa6310a028c1570aaa06f42cb807d021e007c0288dba837b165c6e8807d0192007c00d83151a31055e00f8abb003e165c14e40bf803e165c05f815712862e5a0abc597003e233436b40bf803e165c3b28b1080fb06f405f81570ff216d42ca807d003e5a642e98ae7188a20ec41f87992632200cb95905b266e050405886c32f4a0fdc3088553116d06f605f8157028a1ae412786b2817f007c2da80bf14e62c74b3d8c4f0d72159467a40bf8b6a007c0ab80bf037a59ec3e241bd82ae02fc2da8597003e59fc5738901187d02fe05f83ab0b6a165c00d86b90a761bcc9b985d127c602c471541578b2e007c10a890114cd02fe00f80bf02ae06f448d81db0d7261a429e8b1c817f007c2da81572cfe06f40ed9869017d076e16a8c40837b10fc16a8b1082af165c00f87d714d102fe16a8d0280fb007c00d85b500fa1cac2ca81db037a02fc38f81571891076e03e85950b6a007c2e8883b0f325cac0ed86b3133e59fc624883115cd076e03e85950b6a174441d9319266e076c395826d85aa25da0edc07d0b6a) (q (ReplayFast.packedGroup 6 0x9c40c3813903de197c1e58341260e03d4705814d0b8e06ac2d2809508820edc1d4961512f109c6acc869f03de197c1e58341260e382c0a6827b118a1b9c0ae86910413127486641ef868248c407a80f931320fc40be8325041207bc470420987e20f2c1a0930704f6057491880f5064a024cacc869f029a0f1434880df1c16626422c86ef0a2e1d04127887f017a09c43b582090e3a0afc3f78c8a84f7025413d4459805e1bd415f8ae918b230fc62f835310550fc60a683c50d220f2c1a093072462037c705848508b211043a0887f11020afc3ea876d07e237242df8c5b1096312a242d5990d3e0f2c983923101ea03e47059899035660141d483d92c465bc4242825d231112164ab8919012a071c38095990d3e171c8c488a104b24fb4b0a844f076e16942f0840b0941116637982bf116111061e282bf18ea31e4beb8c4287e3321c64597d7188d0ef610585b086830d04acc869f068719bc3b44341ab3248c40a6848b0686179405e869f0cde037c16183410aae5cfa1a0cc1918120d0460d4343a9ea536404f4271878a2614ae3887d26320afc63e95b7190506960228128809b046c08e804d2af2096404f85e5031105360a681a5012a09c413dc5a5246203d407c85c70356518c251848b0b1a113c48e86090c021bfc1484271829a566434f8e0b313209ec2458271068623d445243438de60d0c9bb8cc910fa4c649a1935f18660ef464c427199b6335c138934326be30dc64d83bd819e24b42f9812884f705341e581c7077a382c91880df313256640dc80bd07e2110413d8cd72bda09c6435930d04e111062208ccf11ea57b422385bf2c15110634f85430b72110466088ef0d060e9498487e68883105434783430bca4a321dec1a5029a169470583cb2b32171c6ef9595300a17ac05e81c70a62082c1de83f199b6332467286f308b2334a1dec69f0c1e4bd494f88f511de1aa420a8c371276326a0d2c4852b32053491880df034a0ef405e83f108821a3c2df8ca7146e56da242d599029a48c406f81a5077a02f41f88cab088311041a08ccc888316fcaef43f1877a02f40d2959919aa153c22043bdab320ef41f884c1090a052c58244c1877a0fc4acc814b15f912161de95bb03490ef6127848b029a566434f989919aa0ef43478cdd0a2e32ac37a92c487e3093c29881a52b320fc45828441ab6e1b2c438876b100a32a21f8c68f034a166c1278531029a48c406f95b70d9621ac438880d103a13042b68569090906960a68e0b2462037cc4c81652b3233845868cdb02961a7c1de868f0a9e3394658834906824cac37a8cd310fe093c291876b0a2e14540d28721199210d495143bd87e20534705989902ca566448683f1029a0ef4c4c43f1829a382c2dd923101be566466a8ce1074a1a3c1f88a5119990fc6275855d049d0536220814d2b320eec4098b09160a0fc4580481387760d5c40997b1110a1fa442a481399ae233c661453d8bca45aa220d5991966053465d86f3088232d465b84598d1e204c9bb4441ab3232cc0a68cbb09161a7c00f8cb708820fc41d981c686871a3c34f9577088105360a684592b320d0c65c85591966155c4884343829a0d0c22cd599017a11645834343ab3214f429885591956335466283432f621bd432f97028a7b56641dd824f107a32ac6548ca7094616fc4c2890101be213c65881cd0a7a325241ec24f077656640dc8a910fc21f8c98687992656335413d88bb109e17fc66d889719350536acc814d107a02f457e824f0a622c0432f83450dea1c8442f930d26562c1241ec14d2b320eec41e834311f920f64838ca88dc30eec44e43bd82ca1bcc370882926ed0536acc8aff0b8e328c0a681c901be32dc1a0932b196a21fc127876b0a6232cc1a486f511910536acc8ca315fe05940a680c312be0ef42988499869220f21ded599049e32d406195ed10d64c349c48cb6829b0534acc8ca315fe0ebc2a783bd0dea126465d89110bca145c34f801f25892446acc8ca30dea1a7c00f92df1966151432f92ce8933126426743bd8b524e8a0a6d599095a057457f8ca3192e0ef465d814d067a0d842a786f52156145c85848a58e022294962490d93ba336a483d765138a1e5a480c90110fa4c6450088850fd20b1c483490187764e244804907ab32329c54880bc920356641cc89012bda5e3c43595a1195124060dc82c704f5070634181c08e171b5c039870a919f197c046483d8dea0f0436588052b1e2d2c42f43f18de60fc23f7c6cd0d9631223ebc0bf19190f9e2a183e68c1f1a143418c348af343e4911818d217506764478f4d032e420a0cdc57914c606740cd8f388af33d3c8778199210904166cb8b7d0d0a2f42037ca4b2ca220f4343870a8047037c0d581af035a393408284691cca0084037806500463754c2f8579149659443eb93130b9915e61e4838b05625464c2f858b0af211d410e8b94804704142348e65035a06bc01097b307160de4144936304b2008a234c1ad035611a2082c1ad03560414234c94501f6388c000804107f602f4bba81f99c0636a40c58e20820b0de41e483d9071606b41bc83c9020a1e1cc2f828901a211a4bce870f125e01bc30781f9281e008a307d85f01a20e2c1bc8289035a161cbf197bb02b22404467860f0fde2b4a307ce4d0d563852082c1af035604140d581ad2eea) (ReplayFast.packedGroup 6 0x566412e809304a2251415895650a7256540c296088a730f241058e270a711dfe1578251024d12261e483df077a0adc05483752b3212243bf80af0b4e122c4d280212c7215ecc11477f89120f2405483df06ee0dd4acc840d081656540c29609128a1e7c15a448987920ef405483df06f60de404f9599000e024ca3880450252048424580bd0332177c2ec877f2b2a130c118858d0cee25c4129863d0912539c871477f87920ef40498045025202a4acc9471091602f4afd81210416514c9f787fb29fe4efc31e899d09131dfc21a90d50316425210dc21b0f2a34fa054c489015112fe0d984de89130f241ef959904160574aca818506ee596c26b85ef091602f425f82b50f3e122225fc11d097d02a61e483bd04160574aca85a507be0dec1bc8377013e57ecacc8897134a224c2f685eb088a08c4aa288a501be03dc08d811d12e2092c129892312a631c40548b7a914b0abc15a8251127a048244bc3c9077a082c0ae85a507be0ddc04f857b112e0abc15a8251024e048424585d900821e7c56a48978792082c0ae95952b32061444b85ef0916047425f80bc912f17648bc489382ba131cacb487182ba0622351c123013d1a6e351822d0d3521963798d2090ab05240a58d1c909716a4039483dadee4cda415d63b0bdd20a60d7846915b50cae1e3832a903b165cb0788a8871f0e3c5f98c24871f1a143418bee848b0e3c88c8245221d204e00685968fef1fbc4bd463b8c76530205fc0bf1b111fbe399804926351dfe7f186a51fcd1d9680f928b08ae490a3a8ca951afa0b646c4473b9336102237fd285257610b492d46cb8bbe14422bcd211243210bc7cc44fd8af213f4859818d21e113f621684fd031a43ca335c55905225c14afc464b8dea20c223dd211244210dc91141c1874a11ec0e040e78d224c94a32931101ce21f20e0c5c30b421a0c1d289f5038118f68828fdd03164322307d11523e65b1c7c3460b8b6616d441f886110760e642e08892841f083cc0e843d086649f22f9c5e5231d16c68c48f6b295645922cdd0df22fe06548a145538ae6545a290c35712e5130600b844e8973518c20744a1a8ee4da224cc5a903ed121686e8f690316427223dc5c32f1d0c663808319005d086e3ca816d1799066610d847b0316066486c447b9eca063c7a644778c5e1ca21e2c60b058e19fa1b5c4dd036d0bb61c588ea858b15d4a6f42958aea5322126c11f26e509062a78498838f13a405e40fd89460604a3893b70eea13842fc840c818320a445c40518776030200dcda507d9003600d83cb00e6014407e800d1b7a24640e3806701361d2c23b83df04a252720e3c01b0796014400681c701fa01cc00e812702421234233874b0789048e039874a80a301cc3a5869f11b2006c0288073300a027c09192ed25ea090412c91d705021dc443286d7276a0e7c37d4241841209020a7d2ed02471aac97a401b8036236416240258f460b1c41f401b80e61d440288293079a03f4176868d003609bc15793bf004a1234943906f0ea2048c3d185d1029e0e5c23d87ce82471234961836b0d061df2012c279003a06e40878451019e61f4126866b024641e494c90371fba01740518025052a03121b5c48d017a4b0c3418c6f0ec9006e02882ed00e6128407e87511b7a00341b58863090a1a148c990cb059a006c0a4873a85db01441768073097212843a884850d0a4bd2242c7710d6631bc446405180a21a3446c82ed090a12e63478027059a1ae2250c7a3059a1b5a242c3cd00e61162028c07300a20f2c22cc74b0415014602882c487e30fc422c42c58d3e0b1222cc865058e1aca1f8c2bf059a16ca028c0730ea201448cc4341a656208214ad4f30efd048e355929f0d5610d47f140519b7a048c290857d0ae201cc3a8801d07e2019c028938b013600fc01c8475091a389a028cdbd02461484006938d0f3e03f41e680730ea20d0422c8295055e0944a5a88b300a248fa14ac2950c96014495492e708624bca22cc25515dd0fc66de81230a42003407e80730ea200740938121091a119c1e2c55f31250d06006855e858b01cc3a8919884e34a6c355929684832194165867e84130b0c15f863c803b0b141a082c5029a07bc348801d1a4a2cb413882091ab612e4b618d5910fe1f543fb8cf7058a07bc6ab97a7048109c616281ef1aae16a42d383f0841305fc0be82c503de355c6928165029a09c46aa8459078a0b9c1044459a65a34921e2c5bf058a053434883c503de21fc44087d50eda57c406f885b06fe0afc37a82c318c21f74608935719ed09c60bf817d058a07bc0a685c70356122c12783fb0a1602542c682c3089a304433082fe803b0b142e381c901be072c1d9837f03de053416382711aae26146aa8ddf003a1d321f7c5ef289e17a2162c1ab07de154c1e684590aa21c54482877304de01cc2ca8831152231bc3f197990aaa0b14ad14459906201cc2ca8591088358fc9a143ef80e6165422085912b8e21f498c934307de1542220c2c70ee509060f7824107e305340f783412b8e21f498c827a86830b1c0a6427b9abe57b46aa4271858e082615f8c6083df07bc32f83cb06824c1c91880f501f2382c0a682090232024c192844107520f64aee828a841356640f7865f07960d049838e0b313209c44ab827b0dce1a7c47788c5041109eec4c923101f2)))) (q (q (ReplayFast.packedGroup 6 0x1dfc00580f301ee2d141c89615094a040c2c6890b04a625c203cc04726c609bc1d485a50792596cacc80790b8a128cb12810309c2137c18788ab27ce054c4e393b680f316940268095008e09bc1d483c92cb6566404c8185015e546403c800b0722129407996150152040c45084de81e74d8c13783a907e657744a840a9ac2a02a2057c04d012a011c9b1826f07520f241b1866f26822aa417380cf2ebe02a6081868a809b011c9b1826f0752169402183c92cb6025402685c50ab2128cb12810309c2137c18783031142255204ccb4502010136acc818504de169404a809929ce38841c890d709161794126810303320bec18184a509bd011eacc804d28c60614079804d28c604d4a3a80430792011c1bb83d9015204d43c0807b0bb614c402694632b320614380833704ea0e341c583852cb604ac0928adb0072232c159879f03f61bfc0ff9519015e099cb04912922e205043ca81a90de60cb43c988b110f60be467841ff8e021bfcab786f3281623ea0fdd42108d504ae3c082a902320a94a31870104ea09dc1c6838b070a566432b812b128a024c1b182df03f608f2095d463030a169425396090b1a04ac2274135809a011c09382a901fb45cc353917081530134a3183c9008e0ddc1ec9599015208c407e820f0cde518c118820f04b2026488a8701005e155c35f8134815301342a985a528c656641e4804706ee0f6413a80a904ba08c430b80fd830a03ce04c94e721ad02a64fc818506c603cc16e894500420404034866f0c2e0264a058b691bce3022026c5a5008e0e2c02185dd071a09dc13a848b089e163425182310e020f242f2837707b2566405e8185009a19bc1b197f5005e02a408f80fd2ffa132410289230ef21b1c45840fd8cde133425740a9871a0e2c0cc84cb015101362d280470716010c2ee838d04ee09d4245844f0b1a128cacc8185017a08c438084a70bca546403c8021012600bc0cc95670082082a023c5a500860f24b2d9599008e013424585e50bba025405e81ff2a3203f40cc811d055e0944a2b40fd8b4a061498d80fd1156085e9f389c683ff02f439f8199030a5e3407d80fc809b0134a3180470b4a0f24b2d9599030a07fc00b800905ba129cb0480db06ea0b8409483d906c60944158879f0dca21a20ffd4632b320614026804710520f24b2d80430b4a07fca8c821707ae1dfc5a28945012604a40228095043622841c882e309cd085eacc8185017a085c479888f06a60cd210bd599030a02f40498945055e0ad412a84db0f3e103410284fd1cf107fe026882907921d5c10b858103fd085ea319599030a013405e83c90e02085c0948125168a251401f866f040a082c37f4217a8c656640c2804d0792616410f8b4502322514022866f04350136a3183c92b3201340c282dd042d01361e4804d042f0c84baf827c815f02bcb3783fb0cc20082026d4632b32061402180470792596c0d69609094e0dd41c483d906c61dfc5a29463030a1c0404c802f026a0bdc08c804d0bb60662026c185065211ac450821a808f011c02680af07925d7c01d802102aa122ca3180430e021694b2d80950136277c1eb812b02320abc15a821704aa1e7c9c682a70dca13540db412b891611c426a8316817f1bcc41b404d808e122ca3180430e0204a40268127012a03ec1fd83c913be0f5c0aa80412b3210645a284d5043619bc05f965b0282090c1c9957d06961e5c3d08877048e219425987370255091e98695990e6e4d7c12342678de62c9c5648b192b862d72121d1930d4e4b1210dc90b040a0262026c0470916049c07d812907f605541e485a50086589414a857f08da277c1eb94630e0229fc26e840504ce19bc0db40478792013402380fb2ebe0482023c04d0792010cacc80bd276e011c3ab821b295204a210dd5990bca177439f85f30cde06ccafc80a98d160812023c04d079256649db80430152024c02381290bca17742f995f90e0200bc105c923026b1bcc45840a9aa32169402683c9015203dc00080432cb6251409b8135025217942ee80950b1a113c30485f90dca12fa09ac5a5009a0f240548945026a5464acc93b7017a0004021811d012a518c1c8870107ae02fc1588255041613541b5420ba2e238b410d8794840b539c3ca90dc817f53fc3cf9403040a0982054c00100860f2415782b5043e049409082172a321774049869902b204dcb49404d87920104c2c80db002e03dc10f951902b1010e1e483df06ea566405483bd056e122402185a709162694b1c82c50af60614237813f07f5010e1e483bd07be0ddc04f8043009a094408e82ae809b0f241ef8377077a0adc02185f32bf6596c24480a906f60de4105809f2b3201340c294710302565400b86e701b6048405f8817133902feaca825312e21b2cc4980bd093a090c22980be809b0f2402180bd077a02a41ef837706ea027c0cc85df0bb214e4129804d05620abc4a286772c12341c2ae4539815214e22f9d3c7279114e60cc84850d5617ca026c48907920ef405483df06ee082c04f95fb04a60134157404389120f241ef83bd056e02a41bb820b013e57ecb2d853900864f543fd85a50bda15ec45084e68ff723a44ce404382521dfc07b80db00865664a3880bd0ff64efc48584850f2a539caca899c8f2b1aac86d45398792027c1ef8377077a1dfc24480a906ea) (ReplayFast.packedGroup 6 0x39e15480431c161b9c24e815d05e1010e0ff80e700fe03bc1ce866d029206c405881350a9231e40218a3b1991010e09a973b008504d6073807f01de19b4ae285a11afe5f3c6c483530292010c1548295033e0f0c10597811b1503be0d1804300fe0aa409a8d0d04ce29ac0238c991a0a03bc10d4267834601fc686813500860aa468280e30437573c37985471a11039e02181a31626039c508810b1675039e03f97cf167a235c154810f008e2c0407382751685068e02181ff0346086c5a18b3d2b6e58640fd421b856e010a0ffc2a907ea0bda0d1c04300fe0aa40fd81ff02825cac10d87490345086e13382a883ff04ac02181fb05524c6c36f85470347379c5a1404385522b0403f8043178e55745e081a305be04ac1058bbc834756541524043958201fc154874900862e6406e8bc11d1a2dec3c282f680870aa43a48ac100fe0e74ae281490b4206c45de816316f602e4513804305ed01fe15481a3043607fc7058b990552086c0ff8e0b15821d243cd85230f2e4c3406e8bc10296153c17d8a2700fe2da446e82ae85f7382c3a48043055f0abc5c541ff8f2e4c340ff42f785521d2423c421b8f2e4c3417b821b270e2efa10dc2b704350bde17b82a9043662640b285c70f36148c095946303f60bec1a48449003a1d440a597ae85ef0aa400e966d05520bdc13382fb8552626417cc55d0a2e074c0fd42a3afde0a8a17bc2a90b8e1124179c01d091d086e3d08877055202f45a183a52b722cf4105812a83470aa43cd852304365f4c0d182130d861dac3cb930d1c160bcc17b9627167d0bde10d82a90f36148cbe981a30ed6084c3618e0b05e61e5c98693151d0e4c846c042f395820f9c5e141a385522d0c6c58543034605940b79899178d086e3d088770f2e0aa410d874926be07ec986932b1b09086e172821b2b2a0aa2178c8c521410aa638a82e30aca007440081fb05e21e9415493fa85e31c54171856500e61654b0785550f324c6482d934301621544b868a3b0ba50b8e087807c85c31d24039807c85bf228c1d281fb0e960b7c5bd82d92c9e289c435804d261a575216fc3c705b20702105c5c504150ade6f381fa856b0d747ae42afa65a07ea14ac29503f60d141cb979b26e90a5614a801d072e2efc34783e3068a07ea154c5c10b210a96af981850e02539c88542a3854a4bc415192fa854b0a94383871325cd0a96979870925a90a8e38692e4852b14040fd42778b860f1c98a930d2f521d0cb1381650dde054c3b041ff8b860f1c0ff874284eb1d24133d5950255067e6648d5f008e2a6a0b3c5090ab900b61cc83bb07a61f8498693230b864c54b528d1b0fc64c643cc91a12e56168c6f99337180a416c30e86c5005a116c179816b02ce028c3788673033d093600e8a84849715ccc404247833202f2110c57d0bd5087e87c90f1085a43ca10dc49d082108160b2824083ff1bd40fdc831040a34940ff801d174a0ee4590812b03f6518c4ff8d34840b086c69881ff1062043c00e8ba5040a4e143a481c11a75081641881ff0086329410d8d31003a081210dc83103fe122c590812b0b8a518c4e98d352c6634ea0ffc1ff1a4a20c410d8d3b0e9229dc10f95fb0592329210fca77059e314a10dc3a514ee086cbe38d308437086c5d285a303fe349453b93851a665ab499487a5194a1e64b5b967318a5086e41885c7089204ac59085592c6634d2105c559089108165d286931a6507fe16a8a7683f720c40fd848b1a66042c53b41fb9a620eec69993890d1e21f444294650f321fa400a85ff031a2c820b4cb2d1a4a379c5d8413d881a62942054135893a5cac686412babe6243a080d5990019038611080ac816f4d7c435930d10764cac2da40b3903a1fe2045c5b7107d01f6056822100fa20e438d83532c1e052440c808b06da02cc43e87930c4a173c32593768167088441c839d0f321f2c46881b105ea20d405c86c326d21bea045c22110721c6c0a485cf271221fc2918625106101f6056807d015a022c110874706921bd4110859d265621fc3b588d50a51022e0458315067e211c16d86f507820f2c0d585c9016616ac05e88110b7e1d0c43f87d5066202540b293df0d1e5dbc22289c081670cfc16d839d0dea0f041e580ad029202cc05b932d0e821d0c2da868d0ac606d43cb87d12b2102de0a4887f0a4618942c840b382920cfc16d839d0dea0f0499585bf0d1e21f443f88810f321f543b695c503620cbc1988567016e02cc0b4868908fe0b4c151408b81c21ffc05682210ff21bd419f839d00fa022c42f880111aa22a2045c6f507820cfc16d930d0fa2022c3ec8741065e2184134966281c302b4070810b0b9d0386ba580ad01c2038c2da80ad00fa038c11083c90d9e1672056c875015a1bd41e0874310fe1dac2e5834911aa1592073c5a31296039a079c39907461aca057c255056502b62df85cc815302b41c8409985e213fa03cc871017901361d4937326c6013406780bd0196011ca8c815d04de0ea4021959907920a2470d825704960ac4157867708d203ec4a28391277204f423e8198809b02541e4826f26c6011c1b19341105e2aa40ad8945019e533cbc680bd03f2343a023c0430792011c1379363012a01e42f2804d06c64d0441789450609013603c85590086176c2f2804d012a011c9b1826f075216941e495192cde)) (q (ReplayFast.packedGroup 6 0x24c0e2884b00e60ec43928921094e03e417641db80061e040ed826f04731a7c3b441db80060244aee83b1051104fe039813728c6000c02687490436596c34f82c501ba1e041bf867b06c61c04a3a82510cad04de4258073026e1d24415413780e6212c0ed85e90b8a04fc09b884b0ed207dc3348645005e0c641688826826f04fc3b483b100e6000c0e280bd1096076c2f485c5027e083ca1e81370f0209540c294570d92056c09c88f0841f1da43d8825527ba1204159413f80e6000c0ed884b0bd217143cf813f0122469400e94030c2d04fe0398003038a1e7c1ff83b1017a076c425943d0bd2171409b813f2f5a026a09fc073038a02f4425943d0bd2171409f4137807604da0edc1c500e6000c42587250aba17140ed87690d3e083c1b281752275087e00480110135083e04980910016082c3ba84a92d25082e17389450249076e03985c5038a000c42583b10e4a07dc33787b10cce024c04886010eea0b9c5f341c5800601ccb0d84a12a35066e0ae984305da4d5a0cad85f10960ec439284a7122504fe039884b0bde154c3a484e1027e06541688c2926762db209fc195182a35c409f8bb4832b153c4b3413f86b20caa09bc0cb012600f401f8605050e0074a3a866f04de14cc10f869f031e04dc95740fb833622f40c781931e8103de1a98357192e2e5c67d869319f103d60c9823913d243c2001c003109606540ab81f71bb6065400180cd8c720072001c12719d2000c0668073009a04040ca951b01ea0d841a68267030a14542bc801c81eb033407d80f70042071407a800b076209bc0ca951b10961c944b0896d055a04fc3ba855c827f033407a80f704de04040ca951b00e60ec42fc86010e520a24b51813f03da0614334820e8007071407a80cd01f6002c07b826f02020654a8d807310960ec4392815d08ba25b4010800330861634394813f0511071603983b1109603e62ed93a281eb033407d80f700e6013408081952a36212c1d88559046205040fb86670c02113c0c280f50bb61ce406e84d704e903d6005819510961c9426284c70416076a066c1952a3601cc4258725019a15644d9814103ee199c30080f900da08942e380f5038a04a4227935305cd03e64258195028207dc03980cd0cce1804a8d872501f2002c12685c701ea072c094844f06fa0b9c2639608849b02f42ac824c81f3065403980cd2a3602f42ac80f9049b1a7c8b990d7026f1b740b788f4819b0654a8d8137019a04e41268e8b021a01c405e815b003a3a4c86b818b1ec5093606381288273005c008810c826f0654a8d807310960ec439281ab1c16171c07a80f902520b9c126813906fa071409b873c84eb0d84133c0bd069a223a09bc84b07621c941448631027e16349ff81370dd207b418680bd02ea223a09fc583089e04fc189954a827306ac03980190272256a126c37f16c64d4a10dc0730e92027a0cac1950762212c39e41958c5e04a406780cb0819055e0ab801c832306340ca81911e8d083e28a81408417129c273420388ee10320ffc07301c106de42585a901c104ce2c184a913fa008206ac03d00d604cc06a81ed013504ce2f288fe81ab10942fb803d0406095c30194750b8a01aca55958930be03542f481ff041604cc2fb86030dd606da06ac5e3024a0352105c5a50946054c37684e083ff01dc9ed954908be4f7a099c3b1007a080c0ff86e9051a054c5468133124107fe12b81b683f700744db915a836b105400e40b7816e20fa0d8c65f0039068e37983ec833f067c80682812041067e13f8283237d05f6080807c81ab4f5406a417582ea0d641aa8347163d05d629091fa82d3265c4cc41478522556c3f74085810a00720a1c20f00390506485801c82571a2c00e40ef87f20072073c5050ad2140a03fc5bd0285010e2ab801d852a00746ab8141003a0a540778cf7008601fc542812b18c2039c0a3898b0e9904ae00e829500fe0b3c54240e7803a0a5403f8a8502162ec42df812b01de33dc07386c300860eb4200887d263205a46aa827b01da1684223849682d30a5400e80ef19ee02541e693410256039c36187730086202c188885a8283007414a80ef19ee039c361804300fe2a1406e8d5f074a168cb4c8c6102d221f43cc81b520b60504058828f05a630420b4c01d052a100209ac4c3139d04ae00e82950ee6010c2ac812a81df039c361801d052a01fc542877301de357c1678c6107621ca2077c6cd01cf007414a80e71abe010cbd3966719ee2cb40fd839d0132158c1e0817481cf039c14a801d0ee6010c077820b1ab503be2d183a5019207ea073c295003a01fc5428f331079010e0958295003a1dcc0218bb10b8e06ac07387250b5203bc0fd9667078200bc28b8509294a163406f8445113a355a077c01d052a1dcc07385a900862ec42e3807f0bd2112424740e7803a0a546af801d052a3564b198b2c80ff043c14a801d008609345d84043803a0a540dc8168803b0aa4021801d0256082c1799462803b0aa402185c700fe03bc09a955d01ce15742248d7d2e8e007454a40e781de01fc09a955d01ce0aa40219231313205f40cf8d7d2e8e57a454a8c730c4e12da0cfc043055207ecc4c85c70892145c0e941358552010cc4c85c7017a0be422440ef81ce0aa40218e0b079601fc5a18d891d1a22d463c80b115524c1c66482c31841) (q (ReplayFast.packedGroup 6 0x8345da8815171e0f24176965b17b90bc61e0844285d32db409782d314590b9e0978a2d102a1d24afd82c9171d04be1738b9d17520b6c1e082e917ba04bc5bf8685073606f4b20833f0dea1f343ea876b06620bd4b15818f158d0ba60978b7f041a2ed40e282bf171d04be40a8003025e2ed40268b8f17ba168c1738b9d073e2ea2173c2e705d22ed4a8c8b8f057e24b45bf42e9825e0b9c40a82e9041a2ed2174c7491c2d0b9e5b682e9176a0b9c5ee81c505862e3a173c2e716fe0bb65d4844117a50ba630c82e7902a000c1738b8f009a04bc5da42e785862db216fc00317ba20543418bcb0916237a106c619025e000c16a8a2c825f2f741dd82cd16fe0b1c5c7826f05aa0b445168b6d05be2f2c341820d17525be419b8339016204bc5ce42df819e4d5c5ce8c01158d0b760398812853f0a1c0da829e858b0b4c5b342c1858245848bd822b22a10b061608275054a452a160d15f049a453a15bd047208608ac82042af8b4a1a52110c57504410ab61568a390586296a156c2d305922fda028c5bb0de6014200ec43900390aa621d801c854b10dc00e40838106007214ac54b00390a3e2a0801c850f14fc00e427f886a007213dc433003909d6218801c84cf10bc00e424d885a0072115c42b0039085e20b801c842b10f400e420f8cca0072105c3452f35080e2e2866a80b7016c31d41f781862a3a0f7c51d0d75077e315941283b707bc006414d829a00320e2c3f500e506de0db984880b30e9402c419d802224920cdc2bf059a32ea0cac4870ad6120a0c8c60b108906263f586b11711056e16882cd058e2f920acc54d003904fe9d1822b0e6904e644587612cba02d209bc2151b6904ce13783a907920e4207dc06511b5035633c858c8103020400e40199b920072005c3570f59000e039884b0006002c08f811d003251d42e2813f0bd6035414540198762212c03980030272006203cc0930122008200cc00b00e6000c1d8848b00f2007405e8019012219bc09940198016006401d809b00e6000c24583b1001602f403c80fb023a007409b826f0d3e076c099413780e6000c00583b1023e122c03c80bd003a0a1c3d881338aae1de207dc00b003200ec001811f00e6122c42587250b8a03ecbd6819b013503ee0398003001617141d8848b023e27dc0ca8992803301cc001848b026e007405e80190aae067434f801f22fd00660398003091602f400583b100f2047408f801d0032155c0c8401982b601cc001800b109605642e280fb0762122c08e811f0e4a067400c81890126024412b813305da0a1a0cec0030016047c58a415b80e6000c24580bd00160ec403c811d023e00742a6819126e6056a0c8c01d10b60dfc14387b10ef1056e03980030016122c05e801d0a9a0ec403c80190f021de200cc0730006122c05e800b109605642e2811f30be047409b872528ae019c0c880932e1a04cc0ad85252e0a0f3c00c419180e6000c245800b076201e409b801d02ea19bc3ad418985a20b1c5fe415982b201cc42581890bd6171c0c2418980e6000c005811f023a05640c4839510b50626005806700e6000c2ee811f0916212c1d887250c0a0a340adc2ed027624820acc0730006122c05e800b003a515c3c0865f0aae45ea07dc0730006002c1d8848b00f2047c42584e503be2a3414580bd2e720f84a2b4079807e080a005c079001603ec16093bf30d608cc18c40fb90960ec403980030916002c09f80fb13f60332081c945056503ee0c480bc81db03ec0c8819c80f301cc001884b076204e403985c50016000c245884b07621c9403c84a301da0bb40fb86df020605644f997b482b300742928ceb0d1501e6425807300060ec4245873b0b8a00743928079002e00443ba89a90bf2180448e86670d1501e600580730006122c05e80790312189c0ad400b90960ec439e80730006212c1d8800b0bba4e8a005c1c5109604fc0fb800b00e6000c24583b10e4a0bb408184e10dbe0074193828d0512096406380cb0d16082c9e5801102b1082e1058601083e1dd4010420b842e4f220fbc0730006122c42583b10e4a18c49d182890bba0bb2005c84b00e6000c1d8848b0e7604fc00585c503ee5a0c187820b019907de00e866708421a2a005c84b00e6000c24581c5027e1c94176800b0b1a01cc001848b07620a3414480c7061a552c227400b80e6000c245884b0e4a0bb41d8873b003a0e04005985f05125d74bce82592d061ba46f184210d6a0ba20e2c0730006122c392857b0b06161c0e284d907d507160e2813f019907160e2800300e61adc09f813709164efc10786e903ee0d7a107c4a3099a082eabb824683ef212c0fb8988838b000c03983b1027e007424586df13920c3c186828905160dfc08d885b017a06640c2851b0c7104fe039800310960ec409cc5e5274504deb28807281f3185c00e4003826e000c07c826f064d03e634f8343000701cc09b9463038a000c42583b10126080c07c943d0aa613842c486df2f9204fc09c869f28ea007430b81db84aa23c4364413f80e6000c07c81370762071404982030b121b7c36d801d027e083ca018361069a11ea07cc3b100e607140018093026e518c048800b027e076c07c81010416083c0c282dd069a48ac253884b00e61c942ed9551032903e609b80f90d3e000c1d882890f621da207cc0030122) (ReplayFast.packedGroup 6 0x30746a643ff84ba18ac1ff848c83a301cc2f294f082bf094c12e86290bee088c0af807329e2074420085e508420d12200c25d07d7284c1fc41d18bee17ec37e800301de114431584570d0e19f40e883eb062640bcc2c884c87d718a403994f10bee1794210879f0d4e4b7c11592a283a318a403994f10c5a18ac2fb86a707d6074488a85e508421e7c8e5822b2381074631f80730bee18540e88e750f5e1eec02f87590d5e10042f284210f3e4b7439392a0880343f49d7837e87d717dc210879f07d50ffe1a285e506b90fe693f82671f810fd6794826720390fce7b1826722b90d161a28fb504563f320afc25d0c5661ac1b6868302bd0fae7c7826723d90f9e8e182671efd0f8618f8126879f5bdcadb42e785ce318a1e1c17d0bca0b021dbc5c127f50d2e1a58d930d0e322a1d1c1b309960c1e2fb8307001e4f221cfd0b505de4a0a1cdc26725310e460779252871b099c940430fa5da0c3c97c4389a1ca3d5411390ea86ff4a0c7e2826724b10df61548fc086f7498c924827b1f4d0dd6343821886e30dc41ba827504fe3f321bacfb5042a4a2a1b8cfd5259a09ec94a436d9ed2454c133916286d73dc48ad835f84ce45aa1aecfe3253e099c9394359a41641ec97a929f1c32441a1aac3551f9a3e941528fd486ab0d54930821524d10d56154801d25990d2e342868318f502a6054858c868f0d1c7da8fcd04563e921a3c34524c209ec9234345803a099c945434382d649a219fd1152f2a00dc7cf432f8ab605744bb90ae861b09fc7b143078bf2101422742fb8362463a15dc30d1ec50ad6956927f27a643ea151cf6504ea3d8214ed2b524ba00747e4428d9ece0cbc7b2426ba7aa0a8c9e44269a65217420ffc0730f4657b4435880d1526009a0fec073015907760da8764834f02040d341c5a44648441269218830b010c391416b854a08ac94a40e9801a03a43ff8073030a0d241e086f50362003414e887d10fe1e643b5972b031e1c82074c00d00e606141d285a3021e05b40b588ad0b9e4c84989868f10fa03a472787991c3a07f20c2c59702da20620bed15d229a09348b741339f92099c943407fad6e2c1200cc17d026600645a79899158a0924592401982fa006403f818502666264167826880ff00640be868f03ba4c8c43e887f26324e6415f807f038a011c9a18b5d165614d45ac41c5a6862c3203fc17d017a122c1098749038a086c36185ef16120cdc298807e83bb05f405e848b003204ccc4c8ac903fe2b341098749038a086c36185ef03ba2ae20ffc441157900660be8133313202f42d38019091609ac0ff8ab684d705f405e8019091604ccc4c85a7053e2bd40ffc04d019e532c4b541dd866e077200cc17d0266626405e81ff0ade02d400c8269853e280a00cc17d0266626405e856f016a0ea4347810b159a1f9c43e88810eda00649a380e483ff281c0858ab682fb1c6c0ff888d0e3e16ac2dc817d108a09ac2c782bb11521a741e5930711ca1d1a0bec71b0e3e549443f939902fa23040da8287117107fe2d5871f017a09a438b81ff0b5e1d1c34787e710fa0e7438d83c105b60cfc1b842698b561c7c15a871b017a0e94067872b07521ff41468395108a09a434b830708b21d1a15ac0ad0e562332099c1330e3e0ad42d5413382662d3c1a18185816a0fb4705810b159104ce1a182b5142a06141678af10796171cbab81ab02660bea1a1c1db030908962458225024d0c96471869a85f70614a8083cb03b6171cb5942f9821604ba15ac287036a55dc0b282b5030a0bec2af8e0b2462179406f868f250206544318867101e4a1417c927c85f7076c21384931c1648c406f868f251a06544318867101e4a4494482f9a6321af43558df2856b06d4abb916a828f48c470585c70356518c2ac93df089a117c192988515a222ac18f8146841b02f40b1820d2bf60ad43c582f90f1a287217cc2f905aa280a17cc3990b861f3c16a8168856b1a3c50a82d51661083608480e520a104ce70d96230265045e1b9949c81c721b450782cf15d5038609d974c805b0d5c01640d186ca0d0c0ba80d1017a02047ae40d182ea0d0c08780d1041a038415a40d182ea0d9489d836502ea0d0c08b82f9068a17641b280950cde0bec2d3817506860344233846101c60f3448f83b681c7043c071903f295e0bda1a2c365012a19bc17d85a702ea0d0c08b846708c20b0471a8df90a3208c21a1c10f01390ce67af822b1f750cd67ee82a51f590cc67d382a51fad0cbe1528f5e86570be414588a705f50ca61438760858b3f4c7ee82751f75038e16a832901c60b12194c2d318250c9e7b0822b1ebd0c8680d902b054a40a218cc545005d0c569b791450e224602189d25b250a099c7e342f5814e0bd2186d16f0552453217bc2f706190c3eb5c8cea861b3d7c7b3824d1ec10c1616782d50d650bee08782d5055902de05b882485f30b4c16782d517d50bde17b915104ce458217bc27f0552452a17ac461089d0bce2e293de8497092c29341078212041c03698988247048c24942eda8ea26cc09340e7836a039a173c2e7072e626c62a42e984ee1f82173c7e1261a5ec463d415f8e02057c43d42bdaa0e53b2106c08301021a72097c12f16fe08345da82bd05ce2f7215ecac7041a2ed41748ba90dea0d24017960f173a0d6c0d88545227d04be0978a2d057a))))) (q (q (q (ReplayFast.packedGroup 6 0x31e12991e304a61a9c43391e4806b094c01a8267018e47ac353886723d9031e063803504ce014c433853d006a031c01582670c5a088c08a87bd0e9e4a6c07a87b70fe6009208ac0c7006a00ac9d0802481eb1fc435391c0818f00d4133801d04a609743168223068a47a48de87f10f5e1eec3a78867251900d612e862d0c52185411180351eea3ee47da80370fe21edc3f980c71f6212d406bc07d0805031e12e862d006a3dd41118fb50fe21edc3f9803700a600942f28fba804b014c30a8024806b014c129825d0c5a1854111822b006a031c7c48f731f1a00dc3f887b70fe6009412e825300a617947c940258ac212b42498025080500d63f687af006a18b430a822300fa035c01b81e908060b94256815c81af09747bd86a710ce3df2063c2230c5a0974031822b0f7653a4296829328923df4043c03700a6097430a822328923f3c7ef87f10f6e1fcc03e8403095a15842f28fe6806b094c12e862d0c52088c0638035010e0f9c7dc8f911fc22224a1687af0f7653a4296829328923f92063cf431e7e3cf47a48063006e22243d787bb29d214b414994491e95021e06384bb00a609743168f751f6a0bbc140808703d5031e25d803504a609743168615044601f420187ed0fea1eec3b38eab1ee6018ca74852d052651247be408788a20094247405580c61072029c25304ba18b43158223222a0cfc029837711121ebc3dd80d7044618ac12e82530c5a445407a816100a618a41bf833f06ee22243d787bb010e1edc3f98267216a12ec311838d05c60152043cf9f23c249043a794e90626495a029c0f502c218b488a825304ba18ac31486150446525c02992551f3e478492c90b321e20a04096821103161ed492d84ad0a261572029c0f508260584298862d222a18a42fb822302be014c96082b5061e42f2029c25301ea525c0af805302c218b412e862b067e445431486150446222414087b70ef61fcc08a808700aa100c256855d0a26031c25d823a818f42a48438211217d015601280c70159014e02a805321d104562fb86150102045405e845108060c7c81c84bb13d5057e07a81610c5a097488a86291f823f147a2828105de12ec0f5807d804a031c03e40f58c5a0974315833f222a094c31485fb0c2a088c1cf80f502be0f847e08fbd111212d43db87f30806009406380ad0d4e3f0cab286d887c303d41cf801d23e24ab444487af0f761d3c957956520ce539431f892b256503d61cf925124aa3e7c8f0888905021ebc3db87bb0ef61d3c92b956520c65394ab5863f02b2496c21480f4873f0e7c9288f9f04f649021cfc39f003a099c93d439f9f5e08ac7de438d8c5a4454111825d0c560cfc1bb88890f6e1fcc30a80c708050dde1fc925482c3094c0b0825d0c5618b419f911504460ddc7e08ab301ad0dde8a683f904ce1a9c433928086eb0e3492b40d79f3e3ebc7c380d729d20c4e149944882c30c4ca4b862d04ba18ac19f911504a617dc111816108a261ac9e48eb906ea17dc30a8561095a0ddc1678a1301590ddea0487b70fe6100c7cf91e121e2084492d437582a65eb20b0c0951c8217e42fb8160862713442b085e122f10c3e25d818b03850746a7881d10925048e2f2812285bf54cc12988670565028603980a109290ac628c95cc8477062c87e415f9f8a007495840c7804a1144129825d0c5a088c2479115018e09e470d87871cea1ebc3dd815f0476219c06b423b8bf217dcc3593c90b8a003c227850d0bd10586c3593c9315214320afc25d04a6009406384990b4a1144012848f0c5218ac12e85f72faa384c9e4837f044618b488a82791cea1ebc3dd825301ae51244d783ad022e508c044826c81af035c7d78f872a263f0a06bc267071a1d3c8f340c78c5a114424780ef0c5618a42fb80c701ae5944394837306ee1e7c158893881af115c228848f1496035c06c83f481af0c7c9e480d7302d031e7e083f930d60c7c9e4873320d2035c08a8753149d0096077825d0c5618a42fb80c7036e00940af823b05be05841f542df8bee0eb44d79449258e1a9c200423b818e0d6c31481b70e990586343868308a217dc2fd8c8d1aee1ccc1ba870308421bdc189415f804a031c1ad8629036e03bc0af845508ae1d343168629036e0d6c34183370c5619643cf816128da5f5408d885b04750586343868308a232346bb834b0e661a3c37a830e82bf009422880c706b6025431481b704ba1d34726862b0bf217dc1ae8fe330d64f2400e800f25b6113cc534025818e0d6c04a8629036e11443168755091a11449618ef10d0622fc012946d2d61031e12e80c702be0584006807308a20fe4341872f0b2e02f460e881882bf18b4063911502be03bc12e862b0c521ccc16f83f906fe1a0c34383e102ba0e7a1f0cd1d000631221cfc39f05de099c7a242df818e058612e85f707c1031e0af8451018e0b7c0b043ff8bc625fa0b0c25d091a18ac31485f70e664f24a9d8161090a02f216fc25d08a2031c16f953302be03bc31586290d061a1c24687331a3a32344c38405025d0b7ea9985f70006368c9e440c782be03bc22882530c5618a41ff8687018e01cc00196510e521ccc633837306ee1e7c16382b11871031e228815f07fe1a1c34180ef0c5a18ac314848d0e663474646946d2faa032c063890905be101620280bc847710fc11d9854880b) (ReplayFast.packedGroup 6 0x18ac3168025005600a412a8065091e02b42f280a1009e00d605685a700a600d443380d713a202b45268a41143e0a7c82c8139052a1ccc52740a18056019405685e5091e169c02b802904aa0094315862904f21a1405080ab0426014c01a886720b22992055c27904aa01ce03980ac814302b414a828702721ccc557874900e701f449c406580ca015c012807304361d2c24585e5017a1a9c4338087808645fa039c0650052047cbea8091023a015c2fb842504aa18b4315862903aa122c2f280d7017a248c1738073036e1ca408b886703120f1c15b97f111ee213c618407385ce02f42f2807300862252039c105017a115c07787d70e66139410c944b051e05bc7f840658052047402b85f7084a0954012862d0c56027c03288b3242e028490f40658052009404f811f2faa047402b85f7084a0954316862b0c521854111848b29e201940398087014202ac8d5901120ae190422b828300621efa055c2eb050207941738bfb0f5e115c10b87bb202e53947f740a1a3be46d43c19060810f067c1738457204d01ce24580bd29e2027c08f924f00e60a04141900a80e70b9c5fd81b504321ccc3eb81591131019675282e724ee115c80a8fed20461e0c80740578bee00a4212802b004a18a402b8065253a49c411592d90bca4bda032c62b004a00ac01482550bee109402b806500e6027c2f2805310ce166496b929b045649ba039c255004a18b4315848b023a047c04f807301790196314862b0c5a0094015802904aa17dc2128057010e06dca78849900fa24e4245811d023e035c03280f70179021e3158025005600a42fb842500ae021c90e9213045648bc2f29238810f00a412a874d010e482c149829b28924bd2043c62b0c5a00a412a85f7084a088c9059273253e47540c594e880e71794491804324c247249459071315a47f2032d1db243a484c8d8905f054262b202bc0ad00e61a8c3aa88b3247100a631581cd277e0db40158087015a18b4246987d039a4efc012862b0c52088c03280290156492c7d491b900ae0a04050870b032e5bb2014c0ad00e6485c7ca91ad0eaa00a444486a705020f443d992150f8e03d2055c0730c5a18ac05586d705021d2c8dd40ab804a18b431486850d9a1dc4459874b07b901960158087015a18b4246987d08a201cc0e693bf004a18ac3148615044607a40f98065040e02ac7bb4207850223e410341f3839a048c0f94207a6fa1fc20f9d3bf040d021e04385e5039a4efc31581f3040f0d7c7b841f38a622262043c1cd277e18ac04341eb80860a5450b415f80860392055c267237900d602980aa805718ac015803503d6043c2499135277e04b40af41eb806a00ac12a913483d300742988065045612d47ba987b1f2d021e0438f651132099c8af4087864e007413d914a80cb021c03241cd804a17dc4f840ab8b4e041c05580a508e9062e01b89c282c31814a03415f9ee20d7c44c412d867209ec00e924e810f021c7d4822b1f7104561339292810f09ec00e924a80cb499494782671fa100ae10380250c5a18ac314802b010e081c12f809f20a2043c24994f1091e0194c4888db294607ccbd2826d069a48f2043c5f7004a18b412f8425021e124c31585e5010e0ada06bd231039a1ca43a64087804a18b412f810f1122043c01284930c52014c03ec8670e9a1ca41b9936a80a70f241ec886726d5013e24c874c8057081c01585f7004a18b412f8425006a1e7c316862b0d4e4a9493a878323ad00d6012810f092618a42f283150ce200ba015c5f7040e0094316825f084a18ac167915322c662b488d402580560094129912e805718a40129191022a088c30a86290c5a097401a80252a7601f4129804f00a6021c01580d708061fb43dd94e50c7e04b206bc035022a0094a9d85f7279212b425d80d72f5a422a06bc115097612b411186150c5218b412e8035004a54ec03e8253009e17dc9e48053010e057c06b97ad214d057e3d787bb00be04b68c98eb922f9035e01586150aed021e7bd8f571fc23f3401b8eb92326017c3de93a127b215dc20140538bf6185400e8f7b1f1a3d5c7f08037096a100c3f687bb00b6017c7ef892b232500960278115006a094c12e862d0446021c0128f591eb61fc499880d6804b021c029862d004a048c8904025822a00ac04382230fe21ebc3db87bb0fe6013c08a803500a6094c11180d7226a179401240d78bee17eca72863f0f7200ba043c115006a17e4043801d0d4e50c48bf4087822a097431686290c2a088c7ac8f651eda12d401b87f10f6e1fcc06b404f822a00d4a99804f003a411c01a812d2a66094c81e86a7010d04b6a99904a810f00d4a9d804f022a54cc3168eb905be512482a903b20fa0a044c6404f822a00d4a99825304ba18b431485f70c2a088c7988f2f1e6a3cdc01b87f10f5e1edc3dd87f3279201f402784030a5a12d416f8086822b00d431585f922a61a9ca189154818f0a5409740a180521b4c4444035814218ac01a825d1f3a18b40639247044646dc01488890f5e1eec3a78867249103d618982d6814318ac12e803501423e9435388671f4d028613d80f50c56014c01a889500a618a408a80a100e60eac1d88305015904563a580f5806a09743158fad249e18ac01a9273006a18b431591bb0c5600d40638223005222243d787bb29d21d3c149944924e9)) (q (ReplayFast.packedGroup 6 0x3601382e3001a03cc0fe9760801b0b8c0fe800f016e288400682e303fa09a42cb408b8c9a005e04593c8801f009c0078016811701ac279400f801e0594075800d016619fc1848610801f003c07983ad01160b8c05681ed115e0d6cb8b8078802f03ac06b400f81d6003400780170302035e34f88d901ae0b8c0fe80ad0e9603a488440eb804e0b8c07540f381e6003408a86c081e70b8c05680d701d203cc0fe85c3078e06fc3d287ab2632220c6f993210ba1045600682e303fa165c3ff84410b3d03ce17181fd01ae003405680f30b2e1744074861281e71a1406b800d0d820b8c05680e90c261ae2075c3c901d5035e00682e303fa1c5c45480f301ae1d1c9af886b261a4c842d540f3801a22a417181fd0e2e022c05687c5116607541dc82650615035e06b82e301d707f422c40d787922114161869d06b60642045c08b01871924055408b8cde022c12e81ba8167003416181151089022e337808b01d606ec06180f306b609640a4800d05c607f40f480b32f32583c3d2883911da035a0f4c2e3015a61f405e414985c607f40f440f381e605220f4c5d7001a0b8c0fe859706b607a2079c0f304120afc1ad87712c1e22320a4c2e303fa19fc1ad80b681e70b8c0fe870b057e20fa045c0c307e206ec06180eb02920b8c056808b30fa09641e2408b81e64654163808a81e7003417180ad0b661f7c0ff877c818706ec337825901865a5c1d4802681870b8c05681fd01e61c2c10282cd0185081600682e303fa03cc2cb866f2a3207a63978819183a1c5a079c1bb040a07a419b888d001a1b0407996470ee2307437d40f3801a1b04079860d0d650816342919503d30b8c0fe874a83770644013402b805646520c8c2e303fa5952045c2e303fa022a075c2e303fa1d2c07541178c8e284a013c0270f8a00343ef8de71041009e0f48027001a0b8c0fe82c7059a06440dd887d110622143d587e9022e4d1c00a83ad116d045e006888d0d820edc37d4027804e16ac0f48399001a045a0f9c00529c107a617181fd015a0b740618501103107960d2817c839b521c0d2c03f0349024e04981a4801b0b8c00680ac838306d43b041bbaf620d02043c003151635a417c80870382358a043cb33159e4da40e680870d3e0c040984087900606ec5678b3322e6179404341cd82ba143caa596830d32427a0e0cb331ad216840e08cfd2b8a1e5c986932b1a5107066b48003151612f465c82d326b630520ddc8c7100506de1678a8a833f085400e926c830f0cd47e9414983aa24520a3cedd1dc208546dc408980ee03241d2964f10d64c340a380891455051e0a383ed2a4a29ea0a3c0ad3132059405e8a7b0482051c55340c9874a593c4398859101221ac40686830b42111c34785bf2c261ab4126847e81130f1c0e0407794f201dc51485c30dea55a444187ab27f602f203bca7900ee29b405e833d05b6067c5438149015a382cafe8aa480ef067c54380ad14f20e9c05e8e0b154a168c1d29231313201b40b280df0b8e06ac1e08241153e169406483ed09462a7419d889d00de1114044858d00ee510a064c5a509d603240c386c3094e0554c0c93db09cd067e1cb8a7904162a720cbd0f509e24aa20c5d7ad2945062634792a4825b04b45238397149a082c522416b8b7e1a3c0a2c3970f9d04ce1749758825b04b41f6814514aa04cc1d59659015905160a28a4f02d6287c52283e52c2d05ae0569899148a08145034145815a04b41f68145143e051e2d28559287a02540a3848e828b151c0564133815a17141c0838307660f241e58a41143e29142e186f502661d243a18a5510fa4c64adb8a4f0b4a1564251858d088a05145264133815a565452782950796287c1e48a41264a21f498c81332b6e2952099c3cb143e0f24520932510fe1dac52280ad04261b0c4028a06825b04b450f962711061eac7438a06825b04cc5238a07079604b45219307146a0bc452241339b4a281a096c12d073a04cc52a85a301922912099c0ad1c1629147008a1e825b02b436186cd0426295205dc0bb017231ea06bc3bf0375019e03380d6822f009c2e783db0b3d045641d8de710c103560969267022a3f4a047c5a509aa130c269982880cb01942f2808e815302a406a40f7a4da0e6c7ee40f585a20ab206bc5a5012e24642ac8a188157035c33740a1814202ac32180d7804a199a055c66f014353548a99187049a458a047d255256e093493f406580ca05ac1a18275248d019693092cd049a4a2a02dd275254a099c7f34029a2a608ac8b140258c5600a40128255277e0ddc43386a7006d014e1f9914c806f0dd47e140258c5a00a488a80250c5618a42fb822300a6489492a92c123ea00dca9b87af0f760194212831f20d21e7c02d4065804a00a402992250c524b043169115044618ac92a80372a6e1ebc3dd91f524fe018ca74852d00c9016e02d8fc3244e023c00e92c51d724aba039c6a72501014e11186150c5218ac01280290c5a445414080530f5e1eec2fb825f084a1e7c6d386a7250253a48fb405380a60794c46921080cb0a4ca2492be80af04cc92e4053806e39d42ea953705024b0201ac6a7254a48348eb92750f0641fa014c029006a015a027c6a725c24a941159274806b219c015c6a7233100a60158065015a123c0148255004a18b431586290bca028401a80730c52) (q (ReplayFast.packedGroup 6 0x484004826502460d72004c029000607a400b84f90e5a18043bb80da800300ac00085f70c56005c1938123011500060158003024200a40f481b3081a001c00280010eee24743008009024602ac045c14f03f606ba004d84b266a0c9a000c1e9036600a4001840d000a0004032800901b625f4045824719d600ac0fe8027030607b40ed814d071a13240788691058e0afc3c48c68811700ac193406583fa0814261838c8057000c090802903d219dc015866f10a2009c03293db0f3e06cc206828b000a000406d869f020218140cc84850246134c0e8833080cb022c015866f01d604aa015c8670116000c09081e900ca0aac13193db0055019604581e9289200ac9ed840d0c9e001408d402b8256010409180f680530884433822104b200ac09182210cb207a4032840904ca01ec01485b10d4e458a014c0290d4e4554115917e805300a48be4265868e1a9c065404f809e4a7c939822b25b5096600194ab2a660482110c2590442022c8c486a7230d09660f4806508120b0411081e900ca1024091814f01ee048c0f4806508120994050422183d20194204804184421aac05083550246022c02042218d5606bc09182eb2e7d06be35492f4829f07ec975406580ca06bc8c786a90f3e01940d7814e83f71aac35392ec835f17dc05540658f3e17dc0f48123002e06bc055973f00ca1a9c3558271045649aa0d7d3ef10de0c9a0cfc043004d047e01f879f0819022e001808a82374eec1314115824607ea00bc003002d03ae091804081b708240fe84a3071902be08e80ae8007000c1028371023e082406d986b01d6035206dc00301d6081406d401d851a00741548215229d000e00180f3022a0dc408f811b030f0354099c6470155046e079811501b70dc408f80a7830e067c96a82a924cd000e00182f50c02029c09180ab06e2047c8c7839b1ee1029e17a8601023e0dc405380ab0255029e11082f50c0217e40f4811f014e0dc448e842100ea59dc675829e81970d041bd822b0685000e0018371023e02ac32380cd02460daa001c0030b0e16141b8811f004e032c09182f70846143421093cb0c06004425584c704ca1212009c0130299032e1b8811f015b0a7c0c84041a2d60ddc126827f1f59000e1c6839d03220e040d781ab06e2047c08d81e9015a000c12c985901b6010412380cb06761812065c70f02564efc23282632d3604ca056c1af03d2032c06d874d06f20e2c1448371023e01346ee869f015a376472686a71e11032e72681ab023e07a40658041020a091c0b2861306950e761c681231cb10e6e154915a871b0c4c2c686f903210dc60f488492aaa4f6c02285f903fa0bd41b8820509860e0c37c858c87070de41c583831bc90dc60f4838d023e0a8c08f81e92a860e341b888491ece0e3c353879f259d0e3e13d9160871b21242fc82f50bee4f6caaa93c912fa082411d84a306260de41c58383851261621bbcfdd04ce49b2183c0370d4e0dda09dc58d0a2204ecb9c42af835608640e5807113660f34a62850c803b0074146429f851a007410a82a9053d00768bd801d22a10a8e151821504fe457a0f9c6071d123e020a3c14703e64f520a3c37f12fa0254251820903fa051c2c68307081a06cc00282ae86ff4fbc204886f081617dc753814286eb0d5c545437381de0564928436d841207f450c435f851e06d493d4345816a1d8418085ac8687099c7e74341a51a0dec00e8fb6867f085c11d84a3091e0a9e22f82a684e309c435486a725290bae15286a924dd034e06980d9014e0baa16dc62b05b50abe0fe82af028e001c4ae433d81ae06bc9b6433b841202ac2a289a086730c14ac48152866b02ac2a289ba8663502c1c7432786e25cfc35586a7062f4a5c13d8fd6816f02dc8b64315861207520adc287036a083c944413382b62fac15f8bf6801b04cc006431387fe0032187d3a500190c2ea78800c80cb0194006406780ce003203ec07d00190c261e1800c811f023c0064305b1060032125c24b00190af615e800c855f0abc00642f385e60032112c2250019041e083800c860315bc006427784ee003217cc31700190bc69d3800c85d753b400642e989ea0032110c22100190136026800c85cf1b2c006413d827a0032101c20300190b8e3fb800c808f011c00642df9c16003216ed63900190b6e25c800c84fb09f400642d787de0032168c54700190adeb12800c849f093c00642b593a60032156c78500190a9e473800c85432264006429f912a003214dc7290019054e0a9800c85271f2400642918522003213ac9a5001909b66e9800c84d34c6c006425fb1320032109c21300190966b2d800c84a748c40064241aca2003211dd5950019086eaf3800c843352940064217a8c60032105c5f1001908262e2800c840f176c00642058bb200320ffc559001907f62d2800c83db171c00641e9891600320eac5ef001906ee2f6800c832317ac00641818bd200320a4c5e7001904562f1800c81e7177c00640eb8bba0032074c5a90019035e2d3800c816f4574115914c8167457413a916e815b1964b9f8355042a1a941984027801a009c05e848b13d9018e1cb83e2804f003401380bd091645cc05585450cde18d43238649005e088c8ae912900c614b434786630f85009e00680bd0916190ca2e800d0b4e190c153400f801a171432986550a5d) (ReplayFast.packedGroup 6 0x1d340c8405181ae0b72016c051169e279c6b58d9d005a2f52028c18900a22b1402c8b5283132cc499d8bb280a30d5c99d805107322f620c1c009091d05ee01f809700d2027413093db2a92035c0a3813882eb0004247415583da624404b81c900225ce20a7c86f028f07fc1b6413d82ae051c0a1410f89460cec087413b800245e209bc3570692314209ac34d065d01662d183a50b7a1bcc1e38dfd2702589cae7887d11061e6444387ab00b206fa08bd1c7022e08541c44029805240a2092d15d061a45ba090c82d11220862050cded0141047e12a8297056504760da8188823700fc4a0411980021d8471083691c79045e7a98f51054a3d52087c1ff00390086225844d047a107c01040f781122aba073d81b06c50116047855c8027039ca63808f0252011420785fb284e5554093809500da379423582070025039e211817c818b16ec390885f261a208c3a196272c6a0ecc55f81ed03962cc40b280e6811f03140ff80f7011e00bc0d1808101061bcc56f408f811e031404e81ff235e3ae417b408f8362023c337812322dd03de062866f013a06c47b3408f81ee07fc062808f09aa19bc00c809d036218f4337809d2aee036a07bc2050df2043c4818932811f03dc1b2808e81ef03dc37c82051cb224ca047c0bd011e0d3a087c0c5091d03de1b281752455036e95e928704fe3f22067c36502ea0712062c001021e045c07b8041024a02540628e7b01b503160008117024a03dc067838706f2162c15e976b30a6134c062831d06c5045e07b800103fe045c0d6858b1c465dacc29827d018a01b41b281f90031045e07b8001012a043c337811703ca03c208bc0410002046473d8140821f00040ff82ec81ef00040ff82ed01ed04060008127024a01ac70840f78cde00040be8001034a03c49ed809503fa0104261840d0bf20e0c4c1858c81b70004337817c818b010406d840709aa130c269809501e218dc23580cf063639341a88e071d36398406282ef05023102078c0011345036e20380410002130c6ee8047012a11ac19e896b025213dc04d404180020102062c3d106ce000489d40c3800205f205bc06522e102ce02294e1290e04d423540a181e60814aa284d508be02841c640af811228ca032cf6900ca02bc8b1827b22f902be091919481430124c214065800e0fdc099835500ca048c7f182a902464baa032c133000e0df495b4007800e06c405780a1277e01940599203045a02dc726805b256d02de9df920301ae393400492cd256e117c0399193016e55dc09c84f1220502de72684eb0412163428d9103065a017c3e0879102f61c24862933325d102ce0328007036202bc726986b27aa0014a4382f308be085a032c1b1026649a2003c1b1015e39348a9897d0412019409e8007000a4f2448e85f70812136417140af9e0e3ad4315832281474cc475540a183623e947ea862b0c8e0284753840c814318ac6e28e4d30d64f54002840f05e6117c7e0408b8a3e01cc32895cd00ca4f24002813c80e7035c22f82b080cb0e8c9fb405b81e6081422f8065071a141c9e5842100225fe2019d09d090a07f402d81ff21ba06348a0917100021e0409c809d230e05cc111825104ae44bc88d885d00661ef49ec861b1066400413c954e80b743740c7917c8083081c8bc4017a4f24aa41338fe8802717dc05580168013002402d9475002600040598040806b0d5c1a48d268027219c009800929c6093c02d8035246600fc01581df004e1e042cd807311ea011c081815500862652039c00900261514a71824f00b600d4919800900b64fac09b40358142004c00494e3011615f406b803f00560004239811911e2004c00481df29c6022c2bd94ad0f0200042be80d708e6033cab893350c0601cc05080a300b64fac01a40738482215c1ec96f32f7100d6013805b000201cc01a819a8147004c00494e3007e00ac159811905f1028632180130012077ca71808b0af64cd4a56408b8026002415b94e280e700d461d405b8012004c104805b056e21ba02dc001042d013e95a8fc904f64a1a01ac35f1b4a32da018c1ad094e11aa004c001002604a401880090286219c01a8041800245b201ac001006a09ec7e186a71f8100d6000807324fd00c60fe80d72aa9004e009819f00020c5401890672556559401a4031833e000401880410c861cc49564041815600c6000819f00620c5421280012556193401ac6a9255d00c606f8001024d00ae034875e80534074115901a8027000408b80b6801300040c0820905d9000e18b92ce800300a40018001001252ac27c94d503fe067cb9f4009800207a400494e3007e103400980178f3e022a009c00103d20024a7180270246004c021973e802700240f4811f0001002600483090186219c01480010012004c091802703d2047400182b3002e1ec41458923186e30ec61a804303b9004e0918012802f000408e88f08027128c19d40098002047400480170116013c0558649002600a40458001012a19bc0578091015618041028e4d047604740fe81e90056060c260813a805702ac3248358802f002405080008013000408e801710ce002200bc029095a000c0878041206e41e493680a30506115c018861f0e0a0312004c001023a07ec05587b10c9200d2000c003024200ac000800904ca048c00b86a700b5005e01580010006)))) (q (q (ReplayFast.packedGroup 6 0x48248e990c91d561904a944011800600fc04b8069013a003c00280110526077c13040118022000c00780051c1a438c88a801328ee157425684912182070c9644013800a0752008c003007e025c44f80050022053caa280328023001406b82dd000600fc04b889f000a0044a5d8b48801f000c009800e80672d24008401384ae0272007c003013a096c0bd889f000a2d24a3b887924550016001889f000a086c06b81910412066c09c4005800600fc8719477040a227c050830b023600140a780bd29c24f6c205800f009600cc0b78b5502090016001889f28ee02540028e3b1cb2117c07982051266059c1c64005840a15140ef878103fe24cc6ee81188007438c00280130002081402786030bee0124050884909c602f400181b1231e087409985450c92015c258868f105a2854106805a80af433c90692a525f251a47f340498092463c099836a80930014009853100923dc2027c0ab05f5012615482a080270014009865901b601247e482a924ba3ae496587071d464b22024c0130cb2036c00286511f920aa492e92cb175617dc30184d32d060c3c37140139f92001487192bd0092522c8608c07017a02149438545259651743018649002651a48fc40498266015a002c005009e0a7402492b5257a08547e44049b0d60824149814901ae4fba002c09521c60014053804901063c047e992d504fe4a4c03992e70306117c23393bf00ca40d4900823500be1ef43e193d90ef6079c08891cd20ea552417989b280e73f4c13f92931e02002404a8073091d020e002808301120b1410a827b2531022604480a7012a022a044cdcd042a3c42041c049000a029c00490e3010613c404482090a5651e4aa4817100ca4efc047870d1fb9023e10a91d3206e482431082850421020e7f4821525e5012600280a70a764ccc02180a7001202547808fd325ca4b5413f9293091e01cc38392e6800b0024002841301aa023c29d93330092521c182800f051e020a047c0050012023c19a80890107020c2a292e6811f001400490e309de0cd4044c0190ec1001600490e3000a02247dd8193066a00643b08545032d02267358088800b022400293d5252502260c380090c56082c09983350a8a065c09c4085a7aa61ac0028293290d020e27d84ed220101d604e8867023e24e2035c515055d01360448a828097012c0048761008a086c233804d041a45ac0da8a1500b738a4578404d851e4612025c9ed0aba02540228001040a048c72c8933091d01160be81150581008637980c48023222c05a819d01ba5eb2007c761042602d2003d48928fa0152001c2230cde011400780070546012c0418007001e011400181430256119c010801108be00246e08dbf1f960bcc194404b800e003c0228003028604ac23380210022117c0048095041e012c50a804d00b60bcc765827b1de9016e004815b0ec101366df8fb305e60702010c12b0012088c0104011936204aa001d531001e0114003812b0286119c000800314760042001c00f008a001c02584b1041e1a7c001404b801e0114042820f00863f2a022c00f000e54c402280eb02810116a988223011e003c06b801302465524022823f037e0d9c17e813e808b088c04780132a92048c0508241301a027c07383bc807b285453d816d1455004ea98800f000e0492007c2230096003ca988238801f3834009800f007e088c33780f106ca18dc1224013801e00fc1118e0d008e103c04d879f2965003e111866f0096027410f80090026011401e806907f60bc42c1800f2e5d00f6111809d000e19bc025821f2d8a00f408181f5013a0134067404b80020272010c32b04e5004616982cb0259001e9df81330446001c15c85fc800f04cc0038223277e0d9411b4007800e04cc00880210a0e108c75c8223011e08249df825f0096000413a823707aa0f5c1708a13012a0404013841f2fde0cf4042810d0be60e141b1831d295207cc1148e890e0e3de2025c02102664efc111809d0c1e4efc09181e28043088c004809d000e04cc00881570412035c0564011a77e088ca3a95cd2aee0084022800900221d82010c223008a0064a3a93bf0086471a008c117238e06b427882a5042a3eaa003c2232922088c03593bf01ae001c0008009064a06f42318128800f00443b48021044601ac9df823301ae212400395490096080449881e1114e023c1ca82e904d215ec4d9957702723b0c0e7973f051e0392003c0211092117c111806b07ee001c9df832501ae36b414582990506016c11882b304124f7c2c6840f0a3620b4b92405b8446164c1618a4080434efc111806b0bee18cc9e4831f1b5a076403a82b30ed2016c07a91a304be057a008c0110bf250c2008d4d3000a0044a6e8209277e088c0358325081e008411793de81eb088c07a41bd844601ac047855d2a9236b4286406b80d606f20dfc74d160506f601f809a834f010c0d341b3963a057442a86e7214206f453982c9036506f60008b1d02ba215484b41b399ea2c740d98de7037906ce58e834919420f2468e854f04be057442a909902ca5dfc1c9909702460f7a0d7c6f30631068e0d18f70835b471c1c484f11fb6481c11391d08347463c13f916a833f07b4416419ba30a45ac27790e2832f065c949405380a604cc15d419981ae06020c7c0ab10ce1924b30418985463d9c1c7917a80b3) (ReplayFast.packedGroup 6 0x6e000800b002e048c0d8800d001202f428a813304be43e4057816d0099005e00581ff0006145428b80010362002400680bd003619bc9f7804d06921bd491f825d002d006e0008009001a4bcc37a804c80170004004800d0016006c05b814701ed006e000800d00ee1a0c00d8aae801700040068009017a01dc256800b00de06c4008817506e5004600693ef139200f2005c001001a01dc07780bd02b202dc0a792608013000400680770b4200cc000800d00ee0044544868f0b7e016c440876d2be2002402e841310fe1dac3ea887d103602f4024804b0ec200ec0fb800b0e4a03a4534889b00be1a1c340867d148e0ec40318a8b0946080c14880410dde0d840b28e3501520ecc3ee8a7480c7207c0bb849b0836196c3b1405f8002003403b801115121a3c2df805b11021db4004885910fa201cb09824d0d59016e0008011265629d2024c00100222a240068077009203240fb40498002004402d8a8b15121a3c1d78001001a01dc0ba81b101de0124929886724ad016e000804b0ec2003400d404b8002003400880770b761bcc544868f26ee22043b681b5001100ee0008011001a01dc0648a88803705d410b40118002004401d805b14f90046000800d017a00440ff801a8023000400680bd00360004251800d028e0cec008403b80020f4401d876100be003405e804b03fe128c0d8804306764b3202fc00100b6003405e8a910fc24c343ce404b8002003403b85a10002003403b8687025a1a0c1da80bd06ae1bd402583ad00c60a6c3618a910fc21f94986876b00bd018e019800100b60f4401d8761155e1d340fe81ff0321012e000800d017a01dc34183b50096213c539404b8002003405e80770d0e04b402d83b507620a6c025884f14e1012e00086c307a20d8400680bd1bce00ec3b0806300960264511404b8daa07fc09897bf0606012c07640638002003405e83b500ee213c000800d017a1a8452b405f8e3a1a943a0403b801a02f40b98543076a0d5c2679809011a580c01d83fd0ada127c1b781d70cb6197444082c70d521aacbf386750be9016e00681c680b3000402d405780660662015c9b32aee0722006c03300ae00ac1e880d700b20034033802b0e4a06ac02f806301be00cc000800d0356017c0e480650a6d018e00083bb07a2018c44e8761088a0bca033c05f000200ac03382cd1499019e000802b07a2262c9b48a6f10a61b0cbac87e50ed606c40c28a14801b000402f802b07a2019c5158069001a29bc166807280d300045158aad05a20fb41248a7a80cf017c033800100565ec444287e900d25e9cbac8a2280d3000401597b1110a1fa403482cd025a262c4dc4073931601ca034c00100560f44006405f80d2017a039c001025901a6039802b077605ac034407386ae00aa034c00111fa2a9a033c03300ae00ac1e880d700b1017e02f802a80c706d4bd8868f11021db40ca405f80020f440b48a15141a5ec4ad6805e80af000402b802b07a201a40338375154e1c640314069800200ac1e88a150d1e16fc0b4814480cf13a4015405783fe014201ec001133e0004a1186e702ba431a015c00100562a2434785bf14ea0f043a2887f0ed60004507804300ad00ae03480510362019c00182e1007a00bc0a9802a807b00042a290db007a1a3c9c9918880cf00cc000816528e201e437a802f0a8a145c214807300ce062203cc001144a184c53d40738a8a19c4214840f008901a600081ab04be0b7c29b8065036200ac01785450a2e07bc21480f9231e0a9c022402b800200ac37a8a832c662832032c0330002019c0ff833f021d017e00081b10dea07ac39040578002015c53a405b828e043a02bc16903620fa2012c33b066a19bc099802528e2038420780ca80ab000408492cf02be41da01bd487006d01460008536809f0d8409a404b83fe0ce201ac0350f510126074873a808f1be4173404183fe0c1201dc0c12c6d00ce00082090ae204e4104896e80634f342c6402b80021bd453e4027841203fc18882ff0eb9004e000810880230004247813c801f000425181ff0102010c0d8814706763f2a004c44708fd00163c7805480030004002800f00120244a6993d50ed1001600280010576003c0009533024d003e0078867000203f2007c00501850026337813b0002001418481012aca1da2002c005000227b2002c001039a00243378027291600040ff8041098600140238095034a538419e800f08d600c40d58079044a07e2007c00103b625aa002c66f0002001404994e0800b002405580410986025426981ff0c92219c2a28001067a0014185829b00fa0de4059896b048605341638826800b219c000874d258e1a9c961400385f604ec00190e3000a004404e825d001d00468bc813b0006027412e809f00220814090809d04ba027c1068074802302f406b819103da0042002c003000a04ec04e825d0076624410c809f002308340714005800604ec04e825d04b600ec3ed98910056001404f914922b645ac89a9051224262b41678996801f45240c690a4800b04ec0078003000a383401f809d113e025cc4880690022097402480330026551402894ba8093000c01f9891012e227c00294830c5e092c2068b4907da0d1408940338066471485c91ef20ca4a9c0249298806700cc83790c123f24b2488a80498146210a019d2f120f2)) (q (ReplayFast.packedGroup 6 0x2f400780af0046090400c8467003e11840388975009a09ac12f851b0169003e002805701790036129800d000a00042c380bd01ae006401881b10676119c77a801f018d0036000800504a602c405e80d7001a04bc01d8001000a0b841e78acc801b001400c84a3017a035c061810f08c6003a002c081008600140064015879619bca8c8062800b005400280c3121e000405f4005800a006c1708043000a027c005401b8002010c00a812f003603140148337001602ac3d897ef063658cc5d04029803603140008015025e012c021807b000a052c4c78029074a0e843c981b3170a1e641ad88b5016228ba00dc001018a005409782e506a6054436886e7215e1e040d890c6802b00141298043012e002c004c3cb031e1e04bf54005800a02242a1800b000a06bc04440058102005400281751ec500160048015018a00b40a58009000a00fc00d402d82ea425a015c06d005500560218081002a00360068f70802b002400a8005018a00b44338781007e010400d8c6502961a3c09b90ac805b010c0054015800a4da40b180430102002c004800d0cde02ac3c080c50fa65a0a002c005000200cc5dd8015008602043a6800b00063dc433781330a8a02ac016808302fe1e0414897ef012228bc0274033ac66010c00588670a8a00cc004874d159e56cc694403381021d34016c00301a23dc200ac005002a00b402e80430012002c044813310ce31943a6811c805b00140208c6c802b01040028c672c6631b2002c357002a1f94291874d000900a60218028803f07fc02c4001813a000200dc087016d00367b181231ec9002e0d8918f036245ec09189ec800b01d40014001800200140058b52800b001400680010017002c004933b0109003602e8af080030904000400b8016001400d801f001a017a014c0810351007e57896331915006e642805d1b3100363d08877001a0e94adc9343190900360208c8a80170004170800302ca002c4eb879680170014bd487a70a46002c0208c848017035402f8af08003001400d8175000201dc23388db001a048c001842306d5000600d8175012a00140dc8001003e117c014804300163ff472282f3009203642748c8480530014053401f803605d40dc800500025bf40d880a70086002c19d917a8003048c000812302ea117c00f80031cb200a402380ce8053000c21181a2803f05d422f812301ae02ac30180031cb2230c05d401b800a06e4014801b005a035c01e801f042e27b416d983903be023c034402d808a02e47fd401b80a6028c238801a80530014016802908e201dc0608039006500a602280b9005204cc190402d8062035c0fe837e803702e400d40018362000c8c7842300020daa00fc123000a022402d83972dba029a00dd0071ff602f4040804302463ff47b2807d11b5001600280bd00360f441dc839706ae01e44ff83d31b1e02843f0401b805a001405e81b91bce019c34f801b05c246643488ca88037007c00d4067800a02f46f3802d055a349a016c005017a01fc6b0806f1add00160168067000a048c06d808b03fe0374040803f1ad2052c7b180c5212d037601f8b3081b700b4002812300ce016c1cb81792dba2c9202dc4eb03722cc404089bd019e3d8a002c02d00ce27bc0028afb01ae00c40218287052a022c06d800d0312119c22f8b4d05e61cb402d8da881b7030c5a64005805a19bc4338545026602ac324800500860a1c14a808b05222d32002c02f044645fc8af912b0d221bcc00240678602019c03fc0e101b5019e5a9806700fd00b60b180dd005a00fc6b7402d82c603740dc80ad074a170c0dc9633005a0b440018d6902ca210206ec163037202b406e80e1ad6e379c6a4407582ca01d206ec1b9015a058c06dc06719b64cecb198cd705a2335206cc04918c90356040814b02b2068204fc781013d02de05b8c6681a7146c06482fe806703349ea8156801f00cc4bf4009801e002203ac1a700110006000807481a3000468940cf80020582064c03306790316000818a818700040a340c18002034a05dc033071901ae000803300d502e605d8008816f00040db40b580660c4a059c0d1001102be0008106815b000410640a980025142053c00101c5028e00085ac8143000413b40818102002204ec10b0011026e01982d68133000414b409780022242049c001066502460009748811f0004b92408d80025cf2045c001111502260008760810b000405a40838002234a03ec0011c2501e6704800880ef0004bd94073affe0022037c2d9001101a6c0b800880cf5cec0044063800200ccb59405fa99a002202ed6990011016e4b4800880a341ac004404d800250e2025c0010139012605c8008808b000406c4041859e002201fc2d5001100f601981ba807700cc0c8403180660602015c00100661dbc018401d800200cc06b818103560624022845f007e1634c4881550a3a0722005c0010ec20a3c005401b80020024084869f136a413200bc0330055004601980d7030202540c4801d0a36551a006c0cd02660072005c009000202040dc816f1eca058486c400980660034004800b02ea0ad2005c0510002002c0ff84eb001a002403b81b1002e048c00d80110a8a02ac33793ef10ce1924111803b01de03da01dd25724b649048f0868f0dea001a008c001001a002403b92b70d0601bc55780110721) (q (ReplayFast.packedGroup 4 0x4400280090126002c000c009000a000401f8abe8017001400488670a8a06c4298819f04da037c005806100421bcc962868f0069002e00281ab0a8a02f406b80950a2211140e98009000a2c943708b1e8013001400c80bd01ae0034007801504be0f2c04a806b0a160324031800b002602ac43380090c9201cc9c780a9060d002e00685310246002c0028015017a0064006809504be142c06483cb00c602ac43395a70c924daa00ac005001e006400680bd01ae025400a81230006142c015401580020014562868f001e023c00c800d013207fc009813310ce00da009c00d002314c4005400f800a0004129800d001e048c0568010801f094c0068531001e004c433800a8027001400083c904a64ecc008c041156d003e0028001158a1a7c0288ab8801b0004002800f04a60064562800d0676219c251868f004900360028001001e094c56281b1001a1a3c0208ab714761a7c02a400f800a006400780bd0356097c032809500221a7c04684b1012e034c0659487064d004600780ff0026001400783cb04be06ac05e8019260e0054025801080270014006800f0032009c00982df0082001457c8ae915e25f445734013800a02f41d48aa904de07c2007c00500020034009804114762ada006c005001a02f400780fb08ce0334002800d014a) (ReplayFast.packedGroup 2 0x80050179000600480050016000c000812302c6029a000c009000e0224379802f0002001c00b80950a8a0072003c009000a00040598093014e604448f4003801206c406b874d0076000c8c784230cde1514055886722d6088c017864923321bcc37a91350d1e001a005c0090136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34658 : (runProg 6 (evenMask 217) (s34658,get4 s34658 0) p34658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h100 h103 h118 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R (R (R Z6941 u16 16) u80 80) u118 118),(R u1 Z3 1)⟩,⟨Z932,Z4704,(R Z7617 u64 64),Z932⟩,⟨Z1736,Z5341,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6172,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z159,Z3884,(R Z7172 u64 64),Z159⟩,⟨(R u24 Z1108 24),(R Z4844 u91 91),(R Z7772 u40 40),(R u24 Z1108 24)⟩,⟨(R Z1999 u40 40),Z5476,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 Z2746 56),(R Z6430 u118 118),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z343,Z4202,(R Z7382 u64 64),Z343⟩,⟨Z1342,(R (R Z4969 u76 76) u100 100),Z1342,Z1342⟩,⟨Z2212,Z5603,Z2212,Z2212⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z6650 u64 64),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4426,(R (R Z7471 u16 16) u80 80),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,Z6804,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7004 u118 118),(R u65 Z34 65)⟩,⟨(R Z988 u91 91),Z4770,(R Z7705 u40 40),(R Z988 u91 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5380 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,(R Z4010 u100 100),(R (R Z7199 u16 16) u80 80),Z194⟩,⟨Z1161,Z4870,Z7791,Z1161⟩,⟨Z2107,Z5519,Z2107,Z2107⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6532 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4256,(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,(R (R (R Z4992 u76 76) u91 91) u100 100),Z1362,Z1362⟩,⟨Z2233,Z5641,Z2233,Z2233⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6708 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4490 u91 91),Z7490,(R Z587 u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5245,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5855,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3458,Z6841,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R (R Z7072 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1005,Z4799,(R Z7733 u40 40),Z1005⟩,⟨(R Z1840 u40 40),Z5432,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2591 49),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4061 u76 76),(R (R Z7271 u40 40) u64 64),(R u14 Z265 14)⟩,⟨(R u24 Z1207 24),(R (R Z4927 u76 76) u100 100),(R (R Z7809 u40 40) u118 118),(R u24 Z1207 24)⟩,⟨Z2159,(R Z5542 u100 100),Z2159,Z2159⟩,⟨Z2942,(R Z6568 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4332 u100 100),(R (R (R Z7439 u16 16) u80 80) u118 118),Z459⟩,⟨Z1418,(R (R Z5016 u76 76) u100 100),Z1418,Z1418⟩,⟨Z2251,(R Z5675 u91 91),Z2251,Z2251⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6753,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4555 u100 100),Z7535,(R (R Z748 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5270 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2397 45),Z6008,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,(R (R Z6858 u40 40) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R Z7127 u64 64),(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),(R Z4818 u103 103),(R Z7749 u118 118),(R Z1037 u88 88)⟩,⟨Z1954,(R Z5454 u100 100),Z1954,Z1954⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6358,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z308,(R (R Z4091 u76 76) u103 103),(R (R Z7305 u16 16) u80 80),Z308⟩,⟨(R u93 Z1299 93),(R Z4947 u76 76),(R Z7829 u64 64),(R u93 Z1299 93)⟩,⟨Z2184,Z5570,Z2184,Z2184⟩,⟨Z2992,(R Z6606 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),(R Z4376 u91 91),(R (R Z7455 u16 16) u80 80),(R Z510 u78 78)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5193,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5717 u103 103),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3323,(R (R Z6784 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z883,Z4616,(R Z7589 u40 40),Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5301,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2473,Z6078,Z2473,Z2473⟩,⟨Z3614,(R Z6875 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z6948,(R u65 Z21 65)⟩,⟨Z941,(R Z4737 u76 76),(R Z7622 u64 64),Z941⟩,⟨(R Z1759 u100 100),(R (R Z5353 u91 91) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2515 113),Z6194,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z164,Z3954,Z7181,Z164⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z4851 u103 103),Z7776,(R (R Z1143 u88 88) u118 118)⟩,⟨Z2003,(R Z5483 u103 103),Z2003,Z2003⟩,⟨Z2751,(R Z6448 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R Z350 u103 103),(R Z4215 u100 100),(R Z7394 u64 64),(R Z350 u103 103)⟩,⟨Z1346,(R Z4973 u76 76),Z1346,Z1346⟩,⟨Z2218,(R Z5611 u100 100),Z2218,Z2218⟩,⟨(R u60 Z3055 60),Z6658,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4443,(R (R Z7475 u16 16) u80 80),(R (R Z563 u76 76) u91 91)⟩,⟨(R u93 Z1495 93),Z5224,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5772 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7009 u40 40),(R u1 Z38 1)⟩,⟨Z993,Z4775,(R Z7710 u40 40),Z993⟩,⟨(R Z1817 u103 103),Z5397,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R Z6264 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4019 u103 103),(R Z7219 u40 40),(R u65 Z232 65)⟩,⟨Z1190,(R Z4877 u103 103),(R Z7796 u64 64),Z1190⟩,⟨(R u109 Z2122 109),(R (R Z5524 u91 91) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6540 u40 40),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4266 u91 91),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1375,(R (R Z4997 u76 76) u91 91),Z1375,Z1375⟩,⟨Z2238,(R Z5656 u91 91),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6723 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4496 u91 91),Z7499,(R Z591 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5251 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3464,Z6845,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R (R Z7076 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1009,(R Z4803 u100 100),Z7737,Z1009⟩,⟨(R u45 Z1879 45),Z5436,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,(R Z4066 u76 76),(R Z7282 u64 64),Z277⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4931 u76 76),(R (R Z7816 u40 40) u64 64),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2170,(R Z5549 u100 100),Z2170,Z2170⟩,⟨(R u60 Z2950 60),Z6576,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4340 u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u14 Z471 14)⟩,⟨(R u60 Z1423 60),(R Z5024 u76 76),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2255,(R (R Z5685 u91 91) u103 103),Z2255,Z2255⟩,⟨Z3306,(R Z6759 u118 118),Z3306,Z3306⟩⟩,⟨⟨(R Z772 u80 80),(R Z4564 u100 100),(R Z7547 u118 118),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5277 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6020,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,(R (R Z6862 u40 40) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R (R Z7147 u40 40) u118 118),(R u65 Z117 65)⟩,⟨Z1042,Z4827,(R Z7754 u118 118),Z1042⟩,⟨Z1965,Z5458,Z1965,Z1965⟩,⟨(R (R Z2676 u120 120) u124 124),Z6374,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z315,(R Z4096 u76 76),(R Z7324 u40 40),Z315⟩,⟨Z1321,(R (R Z4954 u76 76) u91 91),(R Z7834 u118 118),Z1321⟩,⟨Z2188,(R Z5587 u91 91),Z2188,Z2188⟩,⟨(R Z2996 u124 124),(R Z6616 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z515,Z4388,(R (R Z7459 u16 16) u80 80),Z515⟩,⟨(R u29 Z1468 29),(R Z5198 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R Z5725 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R (R (R Z6788 u16 16) u80 80) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z907,(R Z4626 u103 103),Z7598,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5315 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2483 u80 80),(R Z6098 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3619,(R Z6883 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R Z6958 u64 64),(R u65 Z25 65)⟩,⟨Z960,(R (R Z4741 u76 76) u100 100),(R Z7689 u40 40),Z960⟩,⟨Z1763,(R Z5363 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R Z6202 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z173,Z3990,(R (R Z7191 u16 16) u80 80),Z173⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4859 u100 100),Z7780,(R (R Z1147 u88 88) u118 118)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5497,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6504 u40 40),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z354,(R Z4224 u103 103),(R (R Z7401 u16 16) u80 80),Z354⟩,⟨Z1350,(R Z4980 u76 76),Z1350,Z1350⟩,⟨Z2222,Z5620,Z2222,Z2222⟩,⟨(R u60 Z3062 60),(R Z6670 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z573,Z4462,(R (R (R Z7480 u16 16) u80 80) u118 118),Z573⟩,⟨(R u93 Z1499 93),Z5229,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z5790 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,Z6815,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R Z7015 u40 40) u64 64),(R u1 Z42 1)⟩,⟨Z997,Z4779,Z7715,Z997⟩,⟨Z1826,Z5420,Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z4031,Z7246,Z247⟩,⟨(R Z1196 u88 88),Z4889,(R Z7800 u40 40),(R Z1196 u88 88)⟩,⟨Z2145,(R Z5530 u91 91),Z2145,Z2145⟩,⟨(R u49 Z2901 49),Z6548,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4306,(R (R Z7419 u16 16) u80 80),(R Z429 u13 13)⟩,⟨Z1383,(R (R Z5004 u76 76) u103 103),Z1383,Z1383⟩,⟨Z2242,(R (R Z5663 u91 91) u100 100),Z2242,Z2242⟩,⟨(R (R Z3182 u61 61) u64 64),Z6735,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4515 u100 100),(R Z7517 u118 118),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5258 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z5978,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,Z6849,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3806,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1023,Z4807,(R Z7741 u40 40),Z1023⟩,⟨Z1924,(R Z5443 u91 91),Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,(R (R Z4074 u76 76) u91 91),(R Z7291 u64 64),Z292⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4938 u76 76),Z7820,(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2175,Z5554,Z2175,Z2175⟩,⟨(R u60 Z2962 60),(R Z6584 u118 118),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R (R Z7447 u16 16) u80 80),(R u14 Z478 14)⟩,⟨(R u60 Z1428 60),(R (R Z5031 u76 76) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),(R Z5696 u91 91),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6769,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4572 u100 100),Z7555,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5283,Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),Z6030,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3572,Z6866,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7153 u118 118),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4831,(R Z7760 u118 118),(R u93 Z1076 93)⟩,⟨(R Z1973 u118 118),(R (R Z5465 u100 100) u103 103),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6390,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z321,(R Z4114 u76 76),(R Z7354 u40 40),Z321⟩,⟨Z1328,(R (R Z4958 u76 76) u103 103),(R Z7841 u64 64),Z1328⟩,⟨Z2199,(R Z5592 u91 91),Z2199,Z2199⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6626 u40 40) u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z520,Z4395,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u118 118),Z520⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5206,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2313 109),Z5732,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z922,(R Z4642 u103 103),(R Z7605 u40 40),Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5322,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2487 u80 80),Z6130,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3635,Z6925,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R Z6987 u118 118),(R u65 Z29 65)⟩,⟨Z981,(R Z4745 u76 76),(R Z7697 u40 40),Z981⟩,⟨Z1788,(R Z5373 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z6222,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4003 u91 91),(R (R Z7195 u16 16) u80 80),(R Z190 u100 100)⟩,⟨(R u24 Z1154 24),(R Z4863 u100 100),(R Z7786 u64 64),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),(R Z5511 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6520,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z380,Z4246,(R (R Z7405 u16 16) u80 80),Z380⟩,⟨Z1356,(R Z4985 u76 76),Z1356,Z1356⟩,⟨Z2229,(R Z5630 u103 103),Z2229,Z2229⟩,⟨(R u60 Z3072 60),(R Z6680 u118 118),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z580,(R (R Z4482 u91 91) u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z580⟩,⟨(R u29 Z1504 29),(R Z5237 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5821 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z6831 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7045 u40 40),(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),Z4788,(R (R Z7726 u64 64) u118 118),(R u24 Z1001 24)⟩,⟨Z1833,Z5424,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4044,(R Z7264 u64 64),(R u14 Z261 14)⟩,⟨Z1200,(R Z4923 u76 76),(R Z7804 u40 40),Z1200⟩,⟨Z2152,Z5535,Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z6558,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4320,(R (R Z7435 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1414,(R Z5010 u76 76),Z1414,Z1414⟩,⟨Z2247,(R (R Z5667 u91 91) u100 100),Z2247,Z2247⟩,⟨Z3207,Z6748,Z3207,Z3207⟩⟩,⟨⟨Z724,Z4531,Z7528,Z724⟩,⟨(R u29 Z1556 29),Z5263,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),(R Z5998 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3496,Z6853,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,Z7100,(R u1 Z99 1)⟩,⟨Z1030,(R Z4814 u91 91),(R Z7745 u40 40),Z1030⟩,⟨(R Z1945 u40 40),(R Z5447 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2628,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4083 u76 76) u100 100),(R (R Z7300 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1254,(R (R Z4942 u76 76) u100 100),(R Z7824 u118 118),Z1254⟩,⟨Z2179,(R Z5561 u103 103),Z2179,Z2179⟩,⟨Z2982,Z6596,Z2982,Z2982⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4364,(R (R Z7451 u16 16) u80 80),(R (R Z506 u76 76) u78 78)⟩,⟨(R u60 Z1433 60),(R Z5040 u76 76),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2269,(R Z5710 u100 100),Z2269,Z2269⟩,⟨Z3318,(R (R Z6779 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4591 u103 103),Z7582,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5290 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2466,Z6046,Z2466,Z2466⟩,⟨Z3589,Z6871,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7162 u64 64),Z139⟩,⟨Z1095,(R Z4840 u91 91),(R Z7768 u64 64),Z1095⟩,⟨Z1993,(R Z5471 u100 100),Z1993,Z1993⟩,⟨(R u113 Z2726 113),(R Z6420 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,Z4194,(R Z7371 u40 40),Z331⟩,⟨Z1335,(R Z4964 u76 76),(R Z7851 u64 64),Z1335⟩,⟨Z2207,Z5599,Z2207,Z2207⟩,⟨(R u63 Z3011 63),(R Z6636 u118 118),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z531,Z4404,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z531⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5741,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨Z927,Z4667,(R (R Z7611 u40 40) u64 64),Z927⟩,⟨Z1723,(R Z5330 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6148,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3644,(R (R Z6937 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R (R Z6942 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z933,(R Z4734 u76 76),(R Z7618 u118 118),Z933⟩,⟨Z1737,Z5345,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z160,Z3885,(R (R Z7173 u16 16) u80 80),Z160⟩,⟨(R u24 Z1111 24),(R Z4847 u91 91),(R Z7773 u40 40),(R u24 Z1111 24)⟩,⟨(R Z2000 u40 40),Z5479,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u56 Z2748 56),Z6434,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z347,(R Z4206 u91 91),(R Z7383 u118 118),Z347⟩,⟨Z1343,(R Z4970 u76 76),Z1343,Z1343⟩,⟨Z2213,Z5606,Z2213,Z2213⟩,⟨(R (R Z3049 u91 91) u124 124),(R Z6652 u64 64),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4432 u100 100),(R (R Z7472 u16 16) u80 80),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),Z5217,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R Z5763 u100 100) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z6805 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7006,Z35⟩,⟨Z989,Z4771,(R Z7706 u40 40),Z989⟩,⟨(R (R Z1813 u100 100) u103 103),Z5385,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),Z6238,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u100 100),(R (R Z7200 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1167,Z4871,Z7792,Z1167⟩,⟨(R u109 Z2110 109),(R Z5521 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6534,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4258,(R (R Z7412 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1368,(R (R Z4993 u76 76) u91 91),Z1368,Z1368⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6712 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4491 u91 91),Z7494,(R Z588 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5247 u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5954,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3460,Z6842,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7073 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u24 Z1006 24),Z4800,Z7734,(R u24 Z1006 24)⟩,⟨(R Z1844 u40 40),(R Z5433 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2602 113),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4062 u76 76),Z7274,(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4928 u76 76),(R (R (R Z7811 u40 40) u64 64) u118 118),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2164,(R (R Z5543 u100 100) u103 103),Z2164,Z2164⟩,⟨Z2946,(R Z6570 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z460 14),Z4334,(R (R Z7440 u16 16) u80 80),(R u14 Z460 14)⟩,⟨Z1419,(R (R Z5019 u76 76) u100 100),Z1419,Z1419⟩,⟨(R u60 Z2252 60),(R (R Z5680 u91 91) u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6755,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4556 u100 100),Z7536,(R Z750 u13 13)⟩,⟨(R u29 Z1567 29),(R Z5271 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6010 u118 118),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,(R Z6859 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7129 u40 40),(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),Z4820,Z7750,(R Z1038 u88 88)⟩,⟨Z1957,Z5455,Z1957,Z1957⟩,⟨(R u56 Z2647 56),Z6362,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z309,(R (R Z4092 u76 76) u103 103),(R (R (R Z7306 u16 16) u64 64) u80 80),Z309⟩,⟨(R Z1304 u91 91),(R Z4950 u76 76),Z7830,(R Z1304 u91 91)⟩,⟨Z2185,Z5572,Z2185,Z2185⟩,⟨(R Z2993 u124 124),(R Z6608 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4378,(R (R (R Z7456 u16 16) u80 80) u118 118),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z5194,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2297 45),Z5718,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R (R (R Z6785 u16 16) u40 40) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z904,(R Z4622 u103 103),(R Z7592 u118 118),Z904⟩,⟨(R (R Z1658 u80 80) u88 88),Z5305,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2475,(R Z6082 u118 118),Z2475,Z2475⟩,⟨Z3615,(R (R Z6877 u64 64) u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z6949,(R u65 Z22 65)⟩,⟨Z946,(R Z4738 u76 76),(R (R Z7626 u64 64) u118 118),Z946⟩,⟨(R Z1760 u100 100),(R Z5356 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2516 113),Z6196,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z165,(R Z3975 u76 76),(R Z7183 u118 118),Z165⟩,⟨(R (R Z1144 u88 88) u118 118),Z4852,(R Z7777 u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2071,(R Z5486 u103 103),Z2071,Z2071⟩,⟨Z2754,Z6494,Z2754,Z2754⟩⟩,⟨⟨(R Z351 u103 103),(R Z4216 u100 100),(R Z7397 u64 64),(R Z351 u103 103)⟩,⟨Z1347,(R Z4974 u76 76),Z1347,Z1347⟩,⟨Z2219,(R Z5612 u100 100),Z2219,Z2219⟩,⟨(R u60 Z3056 60),Z6660,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z567,Z4450,(R (R Z7476 u16 16) u80 80),Z567⟩,⟨(R u93 Z1496 93),(R Z5225 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R Z5777 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3410,Z6812,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7010 u40 40),(R u1 Z39 1)⟩,⟨(R u24 Z994 24),(R Z4776 u103 103),(R (R Z7711 u40 40) u64 64),(R u24 Z994 24)⟩,⟨Z1820,Z5410,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4020 u103 103),Z7241,(R u65 Z233 65)⟩,⟨Z1193,(R Z4878 u103 103),(R Z7797 u40 40),Z1193⟩,⟨Z2133,(R Z5525 u91 91),Z2133,Z2133⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6542,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z406,(R Z4274 u100 100),(R (R Z7416 u16 16) u80 80),Z406⟩,⟨Z1376,(R (R Z5000 u76 76) u91 91),Z1376,Z1376⟩,⟨Z2239,(R Z5657 u91 91),Z2239,Z2239⟩,⟨Z3158,Z6725,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4506 u91 91),(R Z7500 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5252 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,Z6846,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R (R (R Z7077 u16 16) u80 80) u118 118),(R u65 Z71 65)⟩,⟨Z1017,Z4804,Z7738,Z1017⟩,⟨(R u109 Z1905 109),Z5437,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,(R Z4068 u76 76),(R (R Z7286 u64 64) u118 118),Z285⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4932 u76 76),(R (R Z7817 u40 40) u64 64),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2171,(R Z5551 u103 103),Z2171,Z2171⟩,⟨(R u60 Z2958 60),Z6578,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4342,(R (R Z7444 u16 16) u80 80),(R u14 Z472 14)⟩,⟨Z1425,(R Z5027 u76 76),Z1425,Z1425⟩,⟨(R u60 Z2256 60),(R Z5688 u91 91),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6760,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4567 u100 100),Z7548,(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5278,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6024,Z2435,Z2435⟩,⟨Z3564,Z6863,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R Z7148 u40 40),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z4828 u100 100),Z7755,(R u29 Z1044 29)⟩,⟨Z1968,Z5459,Z1968,Z1968⟩,⟨(R (R Z2677 u100 100) u120 120),Z6378,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z316,(R Z4101 u76 76),Z7326,Z316⟩,⟨Z1322,(R Z4955 u76 76),(R (R Z7836 u64 64) u118 118),Z1322⟩,⟨Z2189,(R (R Z5588 u91 91) u100 100),Z2189,Z2189⟩,⟨Z2997,(R Z6618 u40 40),Z2997,Z2997⟩⟩,⟨⟨Z517,(R Z4391 u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),Z517⟩,⟨(R u29 Z1469 29),(R Z5200 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R Z5726 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R Z6789 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z908,(R Z4627 u103 103),(R Z7600 u118 118),Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5316,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z6110 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3620,(R (R Z6886 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z6965,(R u65 Z26 65)⟩,⟨Z962,(R Z4742 u76 76),(R Z7692 u118 118),Z962⟩,⟨Z1765,(R Z5365 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6208,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3991,(R (R Z7192 u16 16) u80 80),Z179⟩,⟨Z1148,(R (R Z4860 u100 100) u103 103),(R Z7781 u64 64),Z1148⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5501,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u56 Z2797 56),Z6508,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4227,(R (R Z7402 u16 16) u80 80),(R u24 Z356 24)⟩,⟨Z1353,(R (R Z4981 u76 76) u100 100),Z1353,Z1353⟩,⟨Z2223,Z5623,Z2223,Z2223⟩,⟨(R u60 Z3066 60),(R Z6672 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z574,(R Z4470 u91 91),(R (R (R Z7481 u16 16) u80 80) u118 118),Z574⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z5794 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R Z6817 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7017 u118 118),(R u1 Z43 1)⟩,⟨Z998,Z4782,Z7716,Z998⟩,⟨Z1827,(R Z5421 u100 100),Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4032,(R Z7249 u40 40),(R u14 Z249 14)⟩,⟨(R Z1197 u88 88),Z4892,(R Z7801 u40 40),(R Z1197 u88 88)⟩,⟨Z2146,(R Z5532 u100 100),Z2146,Z2146⟩,⟨(R u49 Z2907 49),(R Z6550 u118 118),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R (R Z7421 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1384,(R Z5005 u76 76),Z1384,Z1384⟩,⟨Z2243,(R (R (R Z5664 u91 91) u100 100) u103 103),Z2243,Z2243⟩,⟨(R Z3183 u61 61),Z6742,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4516 u100 100),Z7520,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,(R Z5260 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2384 45),Z5980,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3491,Z6850,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,Z7082,(R u1 Z90 1)⟩,⟨Z1024,Z4808,(R Z7742 u40 40),Z1024⟩,⟨Z1934,(R (R Z5444 u91 91) u100 100),Z1934,Z1934⟩,⟨(R u113 Z2616 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4076 u76 76) u91 91),(R (R Z7296 u16 16) u80 80),(R Z294 u78 78)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z4939 u76 76),Z7821,(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2176,Z5557,Z2176,Z2176⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨Z483,Z4351,(R (R (R Z7448 u16 16) u80 80) u118 118),Z483⟩,⟨(R u60 Z1429 60),(R (R Z5034 u76 76) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2260,(R Z5700 u91 91),Z2260,Z2260⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6772,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4582 u100 100),(R Z7556 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5285 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6034,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3574,(R Z6868 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,Z7154,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4836,(R (R Z7762 u64 64) u118 118),(R u93 Z1077 93)⟩,⟨(R Z1974 u118 118),(R Z5466 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z323,(R Z4115 u76 76),(R Z7362 u40 40),Z323⟩,⟨Z1329,(R Z4959 u76 76),(R Z7842 u64 64),Z1329⟩,⟨Z2203,(R Z5593 u91 91),Z2203,Z2203⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6628 u40 40) u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z522,Z4396,(R (R (R Z7464 u16 16) u40 40) u80 80),Z522⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨Z923,(R Z4643 u103 103),(R Z7606 u40 40),Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5325,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),Z6134,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3639,(R (R Z6932 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R Z6993 u40 40),(R u65 Z30 65)⟩,⟨(R Z983 u91 91),(R Z4746 u76 76),Z7698,(R Z983 u91 91)⟩,⟨Z1789,(R (R Z5374 u100 100) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4005,(R (R Z7196 u16 16) u80 80),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1155 24),(R Z4866 u100 100),(R Z7787 u118 118),(R u24 Z1155 24)⟩,⟨(R u45 Z2089 45),(R Z5513 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6522,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z383,Z4247,(R (R (R Z7406 u16 16) u80 80) u118 118),Z383⟩,⟨Z1357,(R Z4986 u76 76),Z1357,Z1357⟩,⟨Z2230,Z5633,Z2230,Z2230⟩,⟨(R (R u60 Z3073 60) u64 64),Z6692,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4484 u91 91) u103 103),(R (R Z7486 u16 16) u80 80),Z581⟩,⟨(R u29 Z1505 29),(R Z5239 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z5823 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,Z6832,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7064,(R u65 Z63 65)⟩,⟨(R u24 Z1002 24),(R Z4789 u100 100),Z7730,(R u24 Z1002 24)⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4054 u76 76),(R Z7266 u40 40),(R u14 Z262 14)⟩,⟨(R u24 Z1202 24),(R Z4924 u76 76),(R Z7806 u40 40),(R u24 Z1202 24)⟩,⟨Z2156,Z5536,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4322 u91 91),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z447 65)⟩,⟨Z1415,(R (R (R Z5013 u76 76) u100 100) u103 103),Z1415,Z1415⟩,⟨(R u60 Z2248 60),(R (R Z5670 u91 91) u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3208 u118 118),(R (R Z6749 u16 16) u80 80),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4534,(R Z7530 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5266,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6000 u40 40),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3498,(R Z6855 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7101,(R u1 Z100 1)⟩,⟨Z1031,Z4815,(R Z7746 u40 40),Z1031⟩,⟨(R Z1946 u40 40),(R Z5448 u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4084 u76 76) u100 100),(R (R Z7301 u16 16) u80 80),(R Z298 u78 78)⟩,⟨(R u29 Z1255 29),(R Z4943 u76 76),(R (R Z7826 u64 64) u118 118),(R u29 Z1255 29)⟩,⟨Z2180,(R Z5564 u103 103),Z2180,Z2180⟩,⟨Z2989,(R Z6600 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4370,(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z507 u76 76) u78 78)⟩,⟨Z1450,(R Z5042 u76 76),Z1450,Z1450⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5711 u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3319,(R (R Z6780 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4595,(R Z7583 u118 118),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),Z5293,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2467,Z6050,Z2467,Z2467⟩,⟨Z3591,Z6872,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R (R Z7166 u64 64) u118 118),Z141⟩,⟨(R u24 Z1096 24),(R (R Z4841 u91 91) u103 103),(R Z7769 u40 40),(R u24 Z1096 24)⟩,⟨Z1995,(R Z5473 u103 103),Z1995,Z1995⟩,⟨(R Z2731 u118 118),Z6424,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z332,Z4196,(R (R Z7372 u40 40) u118 118),Z332⟩,⟨Z1336,(R Z4966 u76 76),(R Z7852 u64 64),Z1336⟩,⟨Z2209,(R Z5600 u103 103),Z2209,Z2209⟩,⟨(R u63 Z3018 63),Z6640,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,Z4414,(R (R Z7468 u16 16) u80 80),Z536⟩,⟨(R u93 Z1488 93),(R Z5212 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5745,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R Z6801 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z929,Z4675,Z7612,Z929⟩,⟨Z1729,(R Z5332 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2508 113),Z6154,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,(R (R (R Z6938 u16 16) u40 40) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z6944 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z934,(R Z4735 u76 76),Z7620,Z934⟩,⟨Z1755,Z5347,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6178,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z161,Z3886,Z7177,Z161⟩,⟨Z1114,(R Z4849 u100 100),(R Z7774 u40 40),Z1114⟩,⟨(R Z2001 u40 40),(R Z5481 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2749 56),Z6440,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4210,(R Z7387 u64 64),(R Z348 u103 103)⟩,⟨Z1344,(R (R Z4971 u76 76) u103 103),Z1344,Z1344⟩,⟨Z2214,(R (R Z5609 u100 100) u103 103),Z2214,Z2214⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6654 u118 118),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4436,(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z561 u76 76) u91 91)⟩,⟨(R u93 Z1493 93),Z5220,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,Z6808,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7007,(R u1 Z36 1)⟩,⟨(R u24 Z990 24),(R Z4772 u91 91),(R (R Z7707 u40 40) u118 118),(R u24 Z990 24)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5388,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4015,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1186,Z4874,(R Z7793 u64 64),Z1186⟩,⟨(R u109 Z2115 109),(R (R Z5522 u91 91) u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2841 56),Z6536,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4260,(R (R Z7413 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1369,(R (R (R Z4994 u76 76) u91 91) u103 103),Z1369,Z1369⟩,⟨Z2236,(R (R Z5653 u91 91) u100 100),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z589,(R Z4492 u91 91),Z7495,Z589⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5248 u91 91) u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2356 109),Z5960,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R Z6843 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R (R (R Z7074 u16 16) u40 40) u80 80),(R u65 Z68 65)⟩,⟨(R u24 Z1007 24),(R Z4801 u91 91),Z7735,(R u24 Z1007 24)⟩,⟨Z1871,Z5434,Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z270,(R Z4064 u76 76),(R Z7278 u118 118),Z270⟩,⟨(R u24 Z1209 24),(R (R Z4929 u76 76) u103 103),(R Z7813 u40 40),(R u24 Z1209 24)⟩,⟨Z2165,(R Z5544 u100 100),Z2165,Z2165⟩,⟨(R u60 Z2947 60),(R Z6572 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z465 14),Z4336,(R (R Z7441 u16 16) u80 80),(R u14 Z465 14)⟩,⟨(R u60 Z1420 60),(R (R Z5021 u76 76) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2253,(R (R Z5681 u91 91) u103 103),Z2253,Z2253⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6756 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,(R (R Z4560 u100 100) u103 103),(R Z7538 u64 64),Z767⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5272 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2409 109),(R Z6012 u118 118),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R Z6860 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R Z7144 u64 64),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z4824,Z7751,(R Z1040 u88 88)⟩,⟨Z1961,(R Z5456 u103 103),Z1961,Z1961⟩,⟨(R u60 Z2648 60),Z6366,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z310,(R Z4094 u76 76),Z7314,Z310⟩,⟨Z1307,(R Z4952 u76 76),(R Z7831 u64 64),Z1307⟩,⟨Z2186,Z5575,Z2186,Z2186⟩,⟨(R Z2994 u124 124),(R (R Z6610 u40 40) u118 118),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4379,(R (R Z7457 u16 16) u80 80),Z512⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R Z5196 u91 91),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2298 45),Z5720,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,(R (R Z6786 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z905,(R Z4623 u103 103),Z7593,Z905⟩,⟨Z1659,Z5313,Z1659,Z1659⟩,⟨Z2478,Z6086,Z2478,Z2478⟩,⟨Z3616,Z6878,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z6950,(R u65 Z23 65)⟩,⟨Z957,(R (R Z4739 u76 76) u91 91),(R Z7629 u64 64),Z957⟩,⟨(R Z1761 u100 100),(R Z5357 u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2517 113),Z6198,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z166,Z3983,(R (R Z7188 u16 16) u80 80),Z166⟩,⟨(R (R Z1145 u88 88) u118 118),Z4853,Z7778,(R (R Z1145 u88 88) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5492,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2787,Z6496,Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),Z4220,(R (R Z7398 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1348,(R Z4977 u76 76),Z1348,Z1348⟩,⟨Z2220,(R Z5615 u100 100),Z2220,Z2220⟩,⟨(R u60 Z3060 60),Z6664,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z568,Z4451,(R (R Z7477 u16 16) u80 80),Z568⟩,⟨(R u93 Z1497 93),(R Z5227 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z5781 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R Z6813 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z7011 u40 40) u118 118),(R u1 Z40 1)⟩,⟨(R u24 Z995 24),Z4777,Z7712,(R u24 Z995 24)⟩,⟨Z1821,Z5418,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6284,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4023,Z7244,(R u65 Z239 65)⟩,⟨Z1194,(R Z4881 u103 103),(R (R Z7798 u40 40) u118 118),Z1194⟩,⟨Z2136,(R Z5526 u91 91),Z2136,Z2136⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6544,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4276 u100 100),(R (R Z7417 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5002 u76 76) u100 100),Z1380,Z1380⟩,⟨Z2240,(R Z5658 u91 91),Z2240,Z2240⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4508 u91 91),Z7512,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5253 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z5974,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,(R Z6847 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3774,(R (R Z7078 u16 16) u80 80),Z87⟩,⟨Z1018,(R Z4805 u103 103),Z7739,Z1018⟩,⟨(R u109 Z1906 109),Z5438,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z6330 u16 16) u80 80) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,(R Z4070 u76 76),Z7287,Z286⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4935 u76 76),(R Z7818 u118 118),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2172,Z5552,Z2172,Z2172⟩,⟨(R u60 Z2959 60),Z6580,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z475,Z4343,(R (R (R Z7445 u16 16) u40 40) u80 80),Z475⟩,⟨(R u60 Z1426 60),(R (R Z5029 u76 76) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2257,(R Z5691 u91 91),Z2257,Z2257⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6764 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4568 u100 100),(R Z7551 u64 64),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5279,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6026 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3566,(R Z6864 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R Z7149 u40 40),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),Z4829,(R Z7758 u64 64),(R u29 Z1056 29)⟩,⟨(R Z1971 u118 118),Z5462,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6382 u118 118),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z318,(R Z4103 u76 76),Z7330,Z318⟩,⟨Z1323,(R (R Z4956 u76 76) u100 100),(R Z7839 u64 64),Z1323⟩,⟨Z2197,(R (R Z5590 u91 91) u103 103),Z2197,Z2197⟩,⟨(R Z2998 u124 124),(R Z6620 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z518,(R Z4392 u103 103),(R (R (R Z7461 u16 16) u40 40) u80 80),Z518⟩,⟨(R u29 Z1473 29),Z5201,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R Z5727 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z6790 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z920,(R Z4631 u103 103),Z7601,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5317 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2485 u80 80),Z6114,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3632,Z6898,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,Z6968,(R u65 Z27 65)⟩,⟨Z968,(R (R Z4743 u76 76) u103 103),Z7693,Z968⟩,⟨Z1770,Z5366,Z1770,Z1770⟩,⟨Z2522,Z6210,Z2522,Z2522⟩⟩,⟨⟨(R Z188 u76 76),Z3992,(R (R Z7193 u16 16) u80 80),(R Z188 u76 76)⟩,⟨(R u24 Z1149 24),(R Z4861 u100 100),(R Z7782 u118 118),(R u24 Z1149 24)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5509 u91 91),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u63 Z2801 63),Z6512,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4231,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u24 Z359 24)⟩,⟨Z1354,(R Z4982 u76 76),Z1354,Z1354⟩,⟨Z2224,(R Z5626 u103 103),Z2224,Z2224⟩,⟨(R u60 Z3067 60),(R Z6674 u118 118),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z575,(R Z4471 u91 91),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118),Z575⟩,⟨(R u29 Z1501 29),(R Z5235 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5802,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,Z6829,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7021 u64 64),(R u1 Z44 1)⟩,⟨Z999,Z4784,Z7720,Z999⟩,⟨Z1828,Z5422,Z1828,Z1828⟩,⟨Z2575,(R (R Z6306 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z256 14),Z4042,(R Z7257 u40 40),(R u14 Z256 14)⟩,⟨(R Z1198 u88 88),(R Z4921 u76 76),(R (R Z7802 u40 40) u64 64),(R Z1198 u88 88)⟩,⟨Z2150,Z5533,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z6552 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4316,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1385,(R Z5006 u76 76),Z1385,Z1385⟩,⟨(R u60 Z2245 60),(R (R Z5665 u91 91) u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3205 u118 118),(R Z6743 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4523 u103 103),(R Z7521 u64 64),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5261,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5992,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3493,(R Z6851 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,Z7091,(R u1 Z91 1)⟩,⟨Z1025,Z4811,(R (R Z7743 u40 40) u118 118),Z1025⟩,⟨Z1941,(R Z5445 u91 91),Z1941,Z1941⟩,⟨(R u113 Z2617 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4079 u76 76),(R (R Z7298 u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z4940 u76 76) u91 91),(R Z7822 u64 64),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2177,(R Z5559 u103 103),Z2177,Z2177⟩,⟨Z2978,Z6590,Z2978,Z2978⟩⟩,⟨⟨Z495,Z4352,(R (R Z7449 u16 16) u80 80),Z495⟩,⟨(R u60 Z1431 60),(R Z5036 u76 76),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2261 60),(R Z5708 u100 100),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6773,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4583 u100 100),(R (R Z7560 u64 64) u118 118),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,(R Z5286 u103 103),Z1639,Z1639⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6042 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3575,(R Z6869 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7157 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R Z4838 u91 91),(R Z7765 u64 64),(R u93 Z1082 93)⟩,⟨(R Z1975 u118 118),(R Z5467 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2705 u61 61),Z6414,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z328,(R Z4116 u76 76),(R Z7369 u64 64),Z328⟩,⟨Z1330,(R Z4960 u76 76),(R (R Z7845 u64 64) u118 118),Z1330⟩,⟨Z2204,(R Z5596 u91 91),Z2204,Z2204⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6630,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z524,Z4402,(R (R (R Z7465 u16 16) u40 40) u80 80),Z524⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5736,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨Z924,Z4656,(R (R Z7607 u40 40) u118 118),Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5328 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6138 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3641,(R (R Z6935 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7001 u40 40),(R u65 Z31 65)⟩,⟨Z985,(R Z4749 u76 76),(R Z7700 u118 118),Z985⟩,⟨Z1791,(R Z5375 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2527 49),Z6228,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4006,(R (R (R Z7197 u16 16) u80 80) u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1158 24),(R Z4868 u103 103),(R Z7788 u118 118),(R u24 Z1158 24)⟩,⟨(R u45 Z2090 45),Z5515,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6524,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z386,Z4248,(R (R Z7407 u16 16) u80 80),Z386⟩,⟨Z1358,(R Z4989 u76 76),Z1358,Z1358⟩,⟨Z2231,Z5636,Z2231,Z2231⟩,⟨(R (R u60 Z3074 60) u64 64),Z6696,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4486 u91 91),(R (R (R Z7487 u16 16) u64 64) u80 80),Z585⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5240,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5826 u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3455,Z6839,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R (R Z7069 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1003,Z4792,(R Z7731 u64 64),Z1003⟩,⟨Z1838,Z5426,Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,(R Z4056 u76 76),(R (R Z7267 u40 40) u118 118),Z263⟩,⟨(R u24 Z1204 24),(R (R Z4925 u76 76) u91 91),(R (R Z7807 u40 40) u64 64),(R u24 Z1204 24)⟩,⟨Z2157,Z5537,Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R (R Z7437 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1416,(R (R Z5014 u76 76) u100 100),Z1416,Z1416⟩,⟨Z2249,(R (R Z5672 u91 91) u103 103),Z2249,Z2249⟩,⟨(R Z3209 u118 118),Z6750,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4536,Z7532,(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5268 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6004,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R Z6856 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7106 u64 64),(R u1 Z101 1)⟩,⟨Z1035,(R Z4816 u100 100),(R (R Z7747 u40 40) u64 64),Z1035⟩,⟨(R Z1948 u40 40),(R Z5449 u91 91),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6350,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4087 u76 76),(R (R (R Z7302 u16 16) u80 80) u118 118),(R Z299 u78 78)⟩,⟨(R u93 Z1286 93),(R Z4945 u76 76),Z7827,(R u93 Z1286 93)⟩,⟨Z2182,Z5566,Z2182,Z2182⟩,⟨Z2990,(R Z6602 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4372,(R (R (R Z7453 u16 16) u40 40) u80 80),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z5045 u76 76),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5712 u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3320,(R (R Z6782 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,Z7586,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z5296,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2469,Z6062,Z2469,Z2469⟩,⟨Z3596,(R Z6873 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z149,Z3882,Z7168,Z149⟩,⟨(R u24 Z1098 24),(R Z4842 u91 91),(R Z7770 u40 40),(R u24 Z1098 24)⟩,⟨Z1996,Z5474,Z1996,Z1996⟩,⟨(R u56 Z2737 56),Z6426,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z334,Z4198,(R Z7374 u40 40),Z334⟩,⟨Z1337,(R (R Z4967 u76 76) u91 91),Z1337,Z1337⟩,⟨Z2210,Z5601,Z2210,Z2210⟩,⟨(R (R Z3046 u124 124) u127 127),Z6644,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4416,(R (R (R Z7469 u16 16) u80 80) u118 118),Z551⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z5754 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,Z6802,Z3359,Z3359⟩⟩,⟨⟨Z930,Z4687,(R Z7613 u118 118),Z930⟩,⟨Z1734,Z5333,Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6156,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3651,(R (R Z6939 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z936,(R Z4736 u76 76),Z7621,Z936⟩,⟨Z1756,(R Z5352 u91 91),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6190,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z162,(R Z3934 u100 100),(R Z7180 u40 40),Z162⟩,⟨(R Z1142 u88 88),Z4850,(R (R Z7775 u40 40) u64 64),(R Z1142 u88 88)⟩,⟨(R Z2002 u40 40),(R Z5482 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2750 56),Z6444,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4211,(R (R Z7391 u64 64) u118 118),(R Z349 u103 103)⟩,⟨Z1345,(R Z4972 u76 76),Z1345,Z1345⟩,⟨Z2217,(R Z5610 u100 100),Z2217,Z2217⟩,⟨(R u60 Z3054 60),(R Z6656 u118 118),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4442,(R (R (R Z7474 u16 16) u80 80) u118 118),(R (R Z562 u76 76) u91 91)⟩,⟨(R u93 Z1494 93),(R Z5223 u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z5769 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,(R Z6810 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7008 u64 64),(R u1 Z37 1)⟩,⟨Z992,(R Z4774 u100 100),(R Z7708 u40 40),Z992⟩,⟨(R Z1815 u100 100),(R Z5392 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2532 49),Z6260,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R Z7210 u118 118),(R u65 Z227 65)⟩,⟨Z1187,(R Z4876 u103 103),(R Z7795 u64 64),Z1187⟩,⟨(R u109 Z2116 109),(R Z5523 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6538 u40 40),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4262,(R (R Z7414 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1370,(R (R Z4996 u76 76) u91 91),Z1370,Z1370⟩,⟨Z2237,(R (R Z5655 u91 91) u103 103),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6718,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4493 u91 91),Z7498,(R Z590 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5249 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z5968,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,Z6844,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R (R Z7075 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u24 Z1008 24),Z4802,(R Z7736 u118 118),(R u24 Z1008 24)⟩,⟨(R u45 Z1873 45),(R Z5435 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,(R Z4065 u76 76),Z7280,Z276⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4930 u76 76),(R (R Z7814 u40 40) u64 64),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2166,(R Z5546 u100 100),Z2166,Z2166⟩,⟨(R u60 Z2949 60),Z6574,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4339 u103 103),(R (R Z7442 u16 16) u80 80),(R u14 Z470 14)⟩,⟨(R u60 Z1422 60),(R Z5023 u76 76),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2254 60),(R (R Z5682 u91 91) u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6757,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4563 u100 100),Z7546,(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5275 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2412 109),Z6016,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3547,(R Z6861 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7145 u40 40),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R Z4826 u91 91),(R Z7753 u64 64),(R Z1041 u88 88)⟩,⟨Z1963,Z5457,Z1963,Z1963⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6368,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z314,(R Z4095 u76 76),Z7318,Z314⟩,⟨Z1311,(R Z4953 u76 76),(R Z7832 u64 64),Z1311⟩,⟨Z2187,Z5579,Z2187,Z2187⟩,⟨(R Z2995 u124 124),(R (R Z6612 u40 40) u118 118),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z513,(R Z4384 u100 100),(R (R Z7458 u16 16) u80 80),Z513⟩,⟨(R (R Z1465 u76 76) u124 124),Z5197,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2299 45),Z5723,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z6787 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z906,(R Z4625 u103 103),(R Z7597 u40 40),Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5314,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2482,Z6090,Z2482,Z2482⟩,⟨Z3618,(R Z6880 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z6956,(R u65 Z24 65)⟩,⟨Z959,(R Z4740 u76 76),(R Z7632 u64 64),Z959⟩,⟨(R Z1762 u100 100),(R Z5358 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z167,Z3984,(R (R Z7189 u16 16) u80 80),Z167⟩,⟨(R Z1146 u118 118),Z4857,Z7779,(R Z1146 u118 118)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5494,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6500,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z353,(R Z4223 u103 103),(R (R Z7400 u16 16) u80 80),Z353⟩,⟨Z1349,(R (R Z4979 u76 76) u91 91),Z1349,Z1349⟩,⟨Z2221,Z5619,Z2221,Z2221⟩,⟨(R u60 Z3061 60),Z6668,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z569,Z4452,(R (R (R Z7478 u16 16) u64 64) u80 80),Z569⟩,⟨(R u93 Z1498 93),Z5228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5789 u103 103),Z2329,Z2329⟩,⟨Z3417,Z6814,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7014 u40 40),(R u1 Z41 1)⟩,⟨(R u24 Z996 24),Z4778,(R Z7713 u118 118),(R u24 Z996 24)⟩,⟨Z1822,(R Z5419 u91 91),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z4028,Z7245,Z244⟩,⟨(R Z1195 u88 88),Z4887,(R Z7799 u40 40),(R Z1195 u88 88)⟩,⟨Z2144,(R Z5527 u91 91),Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4296,(R (R (R Z7418 u16 16) u80 80) u118 118),(R u1 Z415 1)⟩,⟨Z1382,(R Z5003 u76 76),Z1382,Z1382⟩,⟨Z2241,(R Z5661 u91 91),Z2241,Z2241⟩,⟨(R (R Z3181 u61 61) u64 64),Z6734,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4514 u100 100),Z7516,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5256 u91 91),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5976,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z6848 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3803,(R (R Z7080 u16 16) u80 80),Z88⟩,⟨Z1019,Z4806,(R Z7740 u64 64),Z1019⟩,⟨(R Z1920 u103 103),Z5441,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,(R Z4072 u76 76),(R Z7289 u64 64),Z289⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4937 u76 76),Z7819,(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2174,Z5553,Z2174,Z2174⟩,⟨(R u60 Z2961 60),(R Z6582 u118 118),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4349,(R (R Z7446 u16 16) u80 80),(R u14 Z476 14)⟩,⟨Z1427,(R (R Z5030 u76 76) u103 103),Z1427,Z1427⟩,⟨(R u60 Z2258 60),(R Z5693 u91 91),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6768,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R Z4571 u100 100),Z7554,Z776⟩,⟨(R (R Z1604 u91 91) u127 127),Z5280,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6028 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3569,Z6865,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R (R Z7151 u40 40) u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R Z4830 u103 103),(R Z7759 u118 118),(R u93 Z1070 93)⟩,⟨Z1972,(R Z5464 u100 100),Z1972,Z1972⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6388,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z320,(R Z4104 u76 76),Z7346,Z320⟩,⟨Z1327,(R Z4957 u76 76),Z7840,Z1327⟩,⟨Z2198,(R Z5591 u91 91),Z2198,Z2198⟩,⟨Z2999,(R Z6624 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z519,Z4394,(R (R (R Z7462 u16 16) u40 40) u80 80),Z519⟩,⟨(R u29 Z1477 29),Z5203,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5730 u103 103),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3337,(R (R Z6791 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z921,(R Z4632 u103 103),(R Z7604 u64 64),Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5318,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2486 u80 80),Z6118,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3633,(R Z6900 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R Z6970 u64 64),(R u65 Z28 65)⟩,⟨Z969,(R Z4744 u76 76),(R Z7696 u64 64),Z969⟩,⟨Z1771,Z5368,Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3996,(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1151 24),(R Z4862 u100 100),Z7783,(R u24 Z1151 24)⟩,⟨Z2083,Z5510,Z2083,Z2083⟩,⟨(R u63 Z2807 63),(R Z6516 u118 118),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4235,(R (R Z7404 u16 16) u80 80),(R u24 Z365 24)⟩,⟨Z1355,(R (R Z4983 u76 76) u103 103),Z1355,Z1355⟩,⟨Z2225,(R Z5627 u103 103),Z2225,Z2225⟩,⟨(R u60 Z3068 60),(R Z6676 u118 118),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z579,(R (R Z4475 u91 91) u100 100),(R (R Z7484 u16 16) u80 80),Z579⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5236,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5809,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3451,Z6830,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7026 u64 64),(R u1 Z45 1)⟩,⟨(R u24 Z1000 24),Z4785,Z7721,(R u24 Z1000 24)⟩,⟨Z1832,(R Z5423 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z258 14),Z4043,Z7263,(R u14 Z258 14)⟩,⟨(R Z1199 u88 88),(R Z4922 u76 76),(R (R Z7803 u40 40) u118 118),(R Z1199 u88 88)⟩,⟨Z2151,(R Z5534 u103 103),Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z6556,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R (R Z7434 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1413,(R Z5007 u76 76),Z1413,Z1413⟩,⟨Z2246,(R (R Z5666 u91 91) u100 100),Z2246,Z2246⟩,⟨(R Z3206 u118 118),Z6745,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4527,Z7522,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5262,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z5996,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,Z6852,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R Z7094 u64 64),(R u1 Z92 1)⟩,⟨Z1029,Z4813,(R Z7744 u40 40),Z1029⟩,⟨Z1943,(R (R Z5446 u91 91) u103 103),Z1943,Z1943⟩,⟨Z2626,(R (R Z6344 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z296,(R (R Z4081 u76 76) u100 100),(R (R (R Z7299 u16 16) u40 40) u80 80),Z296⟩,⟨(R u24 Z1222 24),(R Z4941 u76 76),(R Z7823 u118 118),(R u24 Z1222 24)⟩,⟨Z2178,(R Z5560 u103 103),Z2178,Z2178⟩,⟨Z2979,Z6592,Z2979,Z2979⟩⟩,⟨⟨Z505,Z4362,(R (R Z7450 u16 16) u80 80),Z505⟩,⟨(R u60 Z1432 60),(R Z5037 u76 76),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),(R (R Z5709 u100 100) u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,(R Z6774 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u100 100),(R Z7563 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,(R Z5287 u103 103),Z1645,Z1645⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6044 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3578,Z6870,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,Z7159,(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R Z4839 u91 91) u100 100),(R Z7767 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1976 u118 118),(R Z5468 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2719 113),Z6416,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z329,Z4190,(R Z7370 u40 40),Z329⟩,⟨Z1333,(R Z4961 u76 76),(R (R Z7847 u64 64) u118 118),Z1333⟩,⟨Z2205,(R Z5598 u100 100),Z2205,Z2205⟩,⟨(R u60 Z3009 60),Z6632,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z529,Z4403,(R (R (R Z7466 u16 16) u40 40) u80 80),Z529⟩,⟨(R u93 Z1486 93),(R Z5210 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z6799,Z3352,Z3352⟩⟩,⟨⟨Z926,Z4666,(R Z7608 u40 40),Z926⟩,⟨Z1712,Z5329,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z6140 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3642,(R (R Z6936 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,Z7002,(R u65 Z32 65)⟩,⟨(R Z986 u91 91),Z4769,(R Z7704 u64 64),(R Z986 u91 91)⟩,⟨Z1811,(R Z5377 u100 100),Z1811,Z1811⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4007,(R (R Z7198 u16 16) u80 80),(R (R Z193 u76 76) u100 100)⟩,⟨Z1160,Z4869,(R (R Z7790 u64 64) u118 118),Z1160⟩,⟨(R u45 Z2095 45),Z5516,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6528,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z392,Z4254,(R (R Z7409 u16 16) u80 80),Z392⟩,⟨Z1359,(R (R Z4991 u76 76) u91 91),Z1359,Z1359⟩,⟨Z2232,Z5638,Z2232,Z2232⟩,⟨(R (R u60 Z3075 60) u64 64),Z6704,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4487 u91 91),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z586 u16 16)⟩,⟨(R u29 Z1507 29),Z5242,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z5830 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,(R Z6840 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R (R Z7071 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1004,Z4797,(R Z7732 u64 64),Z1004⟩,⟨(R Z1839 u40 40),(R Z5431 u91 91),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2590 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4058 u76 76),(R Z7270 u40 40),(R u14 Z264 14)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4926 u76 76),(R (R Z7808 u40 40) u118 118),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2158,Z5540,Z2158,Z2158⟩,⟨(R u113 Z2939 113),(R Z6566 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R Z4331 u100 100),(R (R Z7438 u16 16) u80 80),Z455⟩,⟨(R u60 Z1417 60),(R (R Z5015 u76 76) u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),(R Z5674 u91 91),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6751,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4546,(R Z7534 u118 118),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6006,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3501,(R Z6857 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R Z7123 u118 118),(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),Z4817,Z7748,(R Z1036 u88 88)⟩,⟨Z1951,(R Z5452 u91 91),Z1951,Z1951⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6352,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z300,(R Z4088 u76 76),(R (R Z7303 u16 16) u80 80),Z300⟩,⟨(R u93 Z1287 93),(R Z4946 u76 76),Z7828,(R u93 Z1287 93)⟩,⟨Z2183,Z5567,Z2183,Z2183⟩,⟨Z2991,(R Z6604 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R Z509 u76 76),(R Z4374 u91 91),(R (R Z7454 u16 16) u80 80),(R Z509 u76 76)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5049 u76 76),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5715 u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3321,(R (R Z6783 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R Z7587 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5298,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2472,(R Z6070 u40 40),Z2472,Z2472⟩,⟨Z3613,(R Z6874 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3883,(R Z7169 u64 64),Z158⟩,⟨(R u24 Z1107 24),(R Z4843 u91 91),(R (R Z7771 u40 40) u118 118),(R u24 Z1107 24)⟩,⟨(R Z1998 u40 40),Z5475,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2742,Z6428,Z2742,Z2742⟩⟩,⟨⟨Z340,Z4200,(R (R Z7376 u40 40) u64 64),Z340⟩,⟨Z1341,(R Z4968 u76 76),Z1341,Z1341⟩,⟨Z2211,Z5602,Z2211,Z2211⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6648,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z556,(R Z4422 u91 91),(R (R Z7470 u16 16) u80 80),Z556⟩,⟨(R u93 Z1490 93),Z5215,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z5759 u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,Z6803,Z3372,Z3372⟩⟩,⟨⟨Z931,Z4688,Z7614,Z931⟩,⟨Z1735,Z5335,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6164,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3652,(R (R Z6940 u16 16) u80 80),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34658 ok34658)
