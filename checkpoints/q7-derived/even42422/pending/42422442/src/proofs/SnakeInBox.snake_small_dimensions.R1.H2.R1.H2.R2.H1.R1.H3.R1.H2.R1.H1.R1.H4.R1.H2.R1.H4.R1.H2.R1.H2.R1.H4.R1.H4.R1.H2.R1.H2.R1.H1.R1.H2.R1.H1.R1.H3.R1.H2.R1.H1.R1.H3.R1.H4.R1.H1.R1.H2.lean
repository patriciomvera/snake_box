import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35998 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 8265060158517142978576) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745223) (lf 963882476215320652) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 1130538762775740532) (lf 15906709733) (lf 15906709733))) (node (node (lf 40134926016521) (lf 954842291477438480) (lf 8707836071577133973542) (lf 40134926016521)) (node (lf 131404458746023) (lf 7896125284738862252062) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 1130538755796418572) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 9002902895471056437256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140973577) (lf 954858784151855150) (lf 8781623065464292442182) (lf 1140973577)) (node (lf 16577405107) (lf 810742495758942252) (lf 16577405107) (lf 16577405107)) (node (lf 118211661586583) (lf 15570526312) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852466233) (lf 91268994875406) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269899) (lf 1135024766928781398) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8265105211006091182126) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1044942876092203076) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 9003083046053221351444) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3162467) (lf 130857453863016) (lf 1089541)) (node (lf 101716168335525) (lf 7527028273677414498334) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 698139315229851656) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 936830095480487944) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 86866653634590) (lf 8560262128882793775160) (lf 13624270987)) (node (lf 385041) (lf 7895981175048344272936) (lf 385041) (lf 385041)) (node (lf 48933972254741) (lf 1107970730014720014) (lf 48933972254741) (lf 48933972254741)) (node (lf 909421) (lf 1153049057083326472) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 1008905279020490804) (lf 1098997070293794904) (lf 12013723795)) (node (lf 1515577) (lf 963864884029227052) (lf 1515577) (lf 1515577)) (node (lf 729175) (lf 972867689868099620) (lf 729175) (lf 729175)) (node (lf 141304224653533) (lf 8707691943194918322190) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140077751713934) (lf 7084306408210998558736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 918833285265195060) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1130531063107223622) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 8707908120375079010326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 11611234443) (lf 6641611579735509680158) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 1130531058946473992) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047028777) (lf 135249057988616) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835717) (lf 107213658587176) (lf 8781541999571487998020) (lf 112711552835717)) (node (lf 1466515) (lf 864783492264230952) (lf 1466515) (lf 1466515)) (node (lf 134704738771093) (lf 1071941933398343700) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566565) (lf 108861046964236) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087049461892) (lf 112163272884296) (lf 8707908156658962727000) (lf 954862087049461892)) (node (lf 516147) (lf 9298167914032467279916) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1130531060959739942) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 107762072190996) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 99517413531813) (lf 9297933711458680799248) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 954868679756546112) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 138004548681836) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178821) (lf 13960003622) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 123158389325859) (lf 8560118003799113007142) (lf 4765048839)) (node (lf 130303739076749) (lf 9297969747952281223198) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 738675560435449868) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792478797) (lf 7231952413996934955016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365067) (lf 954857689941966892) (lf 8781695121958818873412) (lf 87420906365067)) (node (lf 103916265447589) (lf 1134999473396236328) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1098963531296833558) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 1153012773467504652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825393685) (lf 1135019269370642508) (lf 9076897090125446414440) (lf 3825393685)) (node (lf 2056347) (lf 918829986596061230) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1044936279022436408) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 8264952072126085890064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 17181376568) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 15839395948) (lf 1335429)) (node (lf 57728185999399) (lf 1008885487811280912) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 9298122895628379537484) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 6124949611188743929864) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 1134996725959720976) (lf 1153052357631524902) (lf 92918464454789)) (node (lf 1071952929991475342) (lf 1008893184392675358) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 10403037198) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1062963870396416008) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 1135002774548742190) (lf 8707908146763358076998) (lf 114908697059465)) (node (lf 16577405095) (lf 7896017206044386557996) (lf 16577405095) (lf 16577405095)) (node (lf 8191327264458147414166) (lf 16846274670) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862694456) (lf 13959806990) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 156136825651212) (lf 6420178585559972954128) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1071964473856475204) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 13959872534) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 134156257230956) (lf 4630585349)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458639373) (lf 1130493675550572552) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257863) (lf 8707538817509052563464) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167489035) (lf 963857187447791646) (lf 8707908139066776682552) (lf 5167489035)) (node (lf 532525) (lf 783718698971414568) (lf 532525) (lf 532525)) (node (lf 102762089264516544363790356) (lf 16845537300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 9003083039456151584776) (lf 7986913395) (lf 7986913395))) (node (node (lf 172051) (lf 105557948629027) (lf 1071984268622545000) (lf 172051)) (node (lf 3825639465) (lf 7822338316140471222316) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1098968479434702884) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 972891878251495438) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 954862082686828596) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348696) (lf 1130534361642156102) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 107763145932836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 9002893903664964468772) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 783713201815928862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 1130534357481406472) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542568) (lf 7969732104954111623176) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918828891648401546) (lf 783720904101576748) (lf 1044949475913433156) (lf 918828891648401546)) (node (lf 31339638464533) (lf 8265006128515753967656) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 140754333892628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 129751768203276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080563207) (lf 117653516124227) (lf 1153049062452035672) (lf 2080563207)) (node (lf 1548459) (lf 810743595673223214) (lf 1548459) (lf 1548459)) (node (lf 1558297154291384394) (lf 1130537658029604902) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 7527055287578597376016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 918839882334961728) (lf 1613893) (lf 1613893)) (node (lf 1153045214430691536) (lf 138005085552756) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3342661) (lf 130853024677926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 774698305241579536) (lf 8707745999584586399782) (lf 13355786375)) (node (lf 1062944631225090188) (lf 7822284265248361283614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423038629232654) (lf 891797947766325260) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389500973) (lf 936856483759947784) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938927759) (lf 1008913530458210348) (lf 1153051260133146692) (lf 96217938927759)) (node (lf 134702591025317) (lf 9298122875837170237480) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 11141341222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974935) (lf 7969885229540465754124) (lf 974935) (lf 974935))) (node (node (lf 5973155863) (lf 117653516173379) (lf 5973155863) (lf 5973155863)) (node (lf 4362575917) (lf 1135002771931070510) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130534360702631992) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 936857584076898324) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 864770298527350800) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 954875276826345544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1108013062084804712) (lf 1990819) (lf 1990819)) (node (lf 3440975) (lf 127556503011396) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 2097360) (lf 1335431)) (node (lf 7046766629) (lf 8265105194513416765456) (lf 7046766629) (lf 7046766629)) (node (lf 12101460469257547055112) (lf 1135024762163740750) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813))) (node (node (lf 92368171745412) (lf 878296495940796446) (lf 1153029269094957112) (lf 92368171745412)) (node (lf 4362461229) (lf 8265105202209998159902) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 882790748645785614) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 140751448113160) (lf 7449927759) (lf 7449927759))) (node (node (lf 114358941237388) (lf 107214463893556) (lf 9003074066341757288518) (lf 114358941237388)) (node (lf 16577454231) (lf 7527136367765052981292) (lf 16577454231) (lf 16577454231)) (node (lf 9076798001593970114710) (lf 2097307) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 130851414065166) (lf 2056435) (lf 2056435))) (node (node (lf 1288081174635470870) (lf 7526983229984559317008) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1130538759554515012) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 135249997512726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 17181818990) (lf 2483200005)) (node (lf 128104447385737) (lf 7084324430306089467934) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153036) (lf 882790748243132424) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167489029) (lf 1134993975838007326) (lf 1153051259327840312) (lf 5167489029)) (node (lf 335889) (lf 8264925063722461151272) (lf 335889) (lf 335889)) (node (lf 119311307530389) (lf 828747553519894548) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 9002650696090946486284) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 105558351306816) (lf 1071986467645800556) (lf 5704687637)) (node (lf 532537) (lf 954857684640317484) (lf 532537) (lf 532537)) (node (lf 729161) (lf 882796796832153638) (lf 729161) (lf 729161)) (node (lf 210014640652382) (lf 1153049057485979662) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1466531) (lf 6641602564839673528336) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 7896161325630509187124) (lf 140750441922748) (lf 140750441922748)) (node (lf 193520556802136) (lf 1130538759688732742) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391803) (lf 127554355527716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 8781541981979301953572) (lf 1543577607)) (node (lf 7315234853) (lf 9297942726354516951070) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132676) (lf 1130538755527983112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 1153011673687425032) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 864785690750451747) (lf 1107999870696734788) (lf 25840603766799)) (node (lf 64324987297813) (lf 954855485617012776) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1130494776001740822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 6789140486433576091660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 123158389325896) (lf 9003083083436616695896) (lf 118208171532435)) (node (lf 1564843) (lf 9297969756748374245422) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 140754334040102) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 17181081620) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113757855906) (lf 8264925050528321617936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 9298077853035035983936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1044953871208480856) (lf 1925349) (lf 1925349)) (node (lf 3293511) (lf 108863999754296) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 864770297587589136) (lf 8560181054193896308774) (lf 11208417415)) (node (lf 1433647) (lf 918821190503039006) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1044920335097200652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 8781532959386884407304) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 711647915559436422) (lf 878300895061114926) (lf 1044949476047650886) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 783720897994670124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 13154607172) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913385) (lf 972891878117277708) (lf 7986913385) (lf 7986913385))) (node (node (lf 5973155849) (lf 138546787237955) (lf 5973155849) (lf 5973155849)) (node (lf 499765) (lf 8265060175009817395246) (lf 499765) (lf 499765)) (node (lf 794717) (lf 140749837656120) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 1062963871201722388) (lf 3244303) (lf 3244303))) (node (node (lf 127004935774343) (lf 9298023783451228373008) (lf 127004935774343) (lf 127004935774343)) (node (lf 126458200121538) (lf 123151745400904) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181)) (node (lf 3375445) (lf 135253084520516) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 134154915053656) (lf 1597579)) (node (lf 3825541129) (lf 6420223629252828135454) (lf 3825541129) (lf 3825541129)) (node (lf 15772262603) (lf 9298167937122211463254) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 864777994370547742) (lf 972891881070067768) (lf 9597722763)) (node (lf 3154452497) (lf 6641602578033813061672) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158341) (lf 138002669092878) (lf 64327135158341) (lf 64327135158341)) (node (lf 131407344877742) (lf 9002983960264349253640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 954862082686738484) (lf 1153052359779008582) (lf 1543675923)) (node (lf 1107989974287270038) (lf 8265006130714777223212) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288983) (lf 828752501791981604) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585662906428) (lf 8781388847497343172622) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 855771350710796430) (lf 8264852992934283558928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 954862082686779444) (lf 12953575599) (lf 12953575599)) (node (lf 778319) (lf 138002669551686) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 1044949472826425366) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 7969741127546529169444) (lf 10000343173)) (node (lf 1044928033423917192) (lf 7822194193255813709854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 114359612276744) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 783718705078321192) (lf 936857587298123844) (lf 112709673787531)) (node (lf 11289920812058490978322) (lf 7822230227550390878248) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134705007239381) (lf 114359612375060) (lf 134705007239381) (lf 134705007239381)) (node (lf 9224480056519836713138) (lf 90169349013516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966046916740) (lf 1008913531800387648) (lf 1108016364176457838) (lf 98966046916740)) (node (lf 12953526441) (lf 7896161321232462676012) (lf 12953526441) (lf 12953526441)) (node (lf 15034163414) (lf 114360350629926) (lf 15034163414) (lf 15034163414)) (node (lf 141304224555201) (lf 8707538824106122330132) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414894044227608610) (lf 774698305979777040) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 9298122882434240004148) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 138003206504536) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440961) (lf 17181212708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 8781623046772594769956) (lf 2617368583)) (node (lf 130303739125925) (lf 810734799580200990) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794823) (lf 918828892922937388) (lf 8781623064364780814404) (lf 43432789794823)) (node (lf 93091568025198314593222676) (lf 7896125290236420390952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 138002669158422) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980628) (lf 9002749775282748817420) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429708439) (lf 954875276826345539) (lf 1153056759033544792) (lf 14429708439)) (node (lf 1466523) (lf 7822284274044454305838) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 8560036929110215540756) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 7527082309176361648144) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 1135012667535769664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925351) (lf 1130537661385048152) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 129754720993336) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 107212047974416) (lf 1044949473900167206) (lf 1122313)) (node (lf 7449468943) (lf 1008893184392626206) (lf 7449468943) (lf 7449468943)) (node (lf 123159329734800) (lf 1130534357749841932) (lf 123159329734800) (lf 123159329734800)) (node (lf 130307497500845) (lf 7969885227341442498568) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 918841538044854318) (lf 1107999870830952518) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 7895990184446622285868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1704091) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815033) (lf 140751448145932) (lf 7986815033) (lf 7986815033))) (node (node (lf 1261056277933637640) (lf 1135023662652096579) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1024061) (lf 1008901980485697582) (lf 1024061) (lf 1024061)) (node (lf 8389369933) (lf 114362363895876) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 8560262109091584475156) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 1008885487811231760) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 1008923970718318664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1108016360619688046) (lf 7315693605) (lf 7315693605)) (node (lf 3539285) (lf 127556637229126) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 17181491270) (lf 1106053)) (node (lf 2751782921) (lf 9298077826646756917264) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 1008918473160114252) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 140754334679156) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899282953) (lf 963849490866135056) (lf 8781623047872106397734) (lf 4899282953)) (node (lf 131403384938639) (lf 8265060166213724373022) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718215763) (lf 140747891376140) (lf 7718215763) (lf 7718215763)) (node (lf 1135037413930401964) (lf 1153030365385375752) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1140957193) (lf 1008901984982138926) (lf 9002983994349209714758) (lf 1140957193)) (node (lf 12819308711) (lf 7527082324569524437036) (lf 12819308711) (lf 12819308711)) (node (lf 135804653068487) (lf 16846225512) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 101164599672846) (lf 7047159865) (lf 7047159865))) (node (node (lf 156134677839884) (lf 1135030264486920288) (lf 156134677839884) (lf 156134677839884)) (node (lf 16980091061) (lf 9298122879135705120814) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1130531062973005892) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 1153056754470141972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3260771) (lf 134155988795496) (lf 872488965)) (node (lf 92919941079177) (lf 756691604051656734) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 10402988040) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 107212987547678) (lf 8707836081472738623544) (lf 13624500363)) (node (lf 3020234769) (lf 8264916056523206393896) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610133) (lf 698140415546802196) (lf 64327403610133) (lf 64327403610133)) (node (lf 909417) (lf 8781713103371979554824) (lf 909417) (lf 909417))) (node (node (lf 14161207443) (lf 1008913530995081268) (lf 1108004269548552280) (lf 14161207443)) (node (lf 4362543157) (lf 1008900880974020652) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1044925283906158628) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 1153022669206519822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 303139) (lf 756683907067609104) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7896125296833490157620) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1062958374113345606) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 1153049058022850582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 15772000427) (lf 7084333437505344225310) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1062934733338279944) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 17180983304) (lf 15638249700) (lf 15638249700))) (node (node (lf 774698310208405636) (lf 963862690173468712) (lf 9002902928456405270596) (lf 774698310208405636)) (node (lf 1990835) (lf 864783492666884136) (lf 1990835) (lf 1990835)) (node (lf 134705007206597) (lf 1098963531162615828) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 13959790604) (lf 8389566549) (lf 8389566549))) (node (node (lf 116560313360516) (lf 13086867528) (lf 8781695132953935151192) (lf 116560313360516)) (node (lf 1414164371881738282) (lf 7084360467899201519662) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778323) (lf 1062940781927301158) (lf 778323) (lf 778323)) (node (lf 17248813248) (lf 13959856148) (lf 17248813248) (lf 17248813248))) (node (node (lf 95119098552453) (lf 6641611572038928285712) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 963875879145504832) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 130855843618926) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 118758396592166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 8707691956389057855526) (lf 9597689991)) (node (lf 130304812884109) (lf 864777994706092062) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104501263) (lf 747682759690207244) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792478765) (lf 7305739390291907379208) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387275) (lf 954857684640227372) (lf 1153049061109858372) (lf 96216999387275)) (node (lf 103916265447573) (lf 7896161319033439420456) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1130537656955863062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041811574325428) (lf 8707691942095406694412) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5972877333) (lf 116559171977294) (lf 1153052362329145452) (lf 5972877333)) (node (lf 9224227824150015983770) (lf 95662746697774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130531062167699512) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 936856484565254164) (lf 3211529) (lf 3211529))) (node (node (lf 10847144904496058220550) (lf 9297969740255699828752) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 9298122889031309770816) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1130534363923857512) (lf 1925315) (lf 1925315)) (node (lf 3490125) (lf 108864805060676) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 15973613678) (lf 1597573)) (node (lf 57727112241161) (lf 1134986279256702992) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9298167931624653324364) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 936825697433911304) (lf 15906676933) (lf 15906676933))) (node (node (lf 756683911430455428) (lf 1134986279256612880) (lf 936856486981173304) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 1134993975838097438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 16845488142) (lf 16309199059) (lf 16309199059)) (node (lf 909391) (lf 1071971069651173384) (lf 909391) (lf 909391))) (node (node (lf 114908697043081) (lf 1135002771931029550) (lf 8781695123058330501190) (lf 114908697043081)) (node (lf 16577405079) (lf 8264952087519248678956) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571222) (lf 16846323828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 118756785979406) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1279072875734794252) (lf 6641539514444890226704) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592303) (lf 864790089736650804) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1098986071620747332) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 118757322850326) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 135255768875116) (lf 1409392645)) (node (lf 128104447402121) (lf 9297915704756752678942) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 747682759421771784) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831))) (node (node (lf 3020038157) (lf 1008893184392585246) (lf 8781695115361749106744) (lf 3020038157)) (node (lf 368657) (lf 7527055300772736909352) (lf 368657) (lf 368657)) (node (lf 102762974726248130400632852) (lf 738675560972320788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679251) (lf 1153052355618258952) (lf 7852679251) (lf 7852679251))) (node (node (lf 172037) (lf 105564055601216) (lf 1099005866386817128) (lf 172037)) (node (lf 466997) (lf 7896125292435443646508) (lf 466997) (lf 466997)) (node (lf 729173) (lf 1107975678689460260) (lf 729173) (lf 729173)) (node (lf 9445872513900345000124) (lf 1062963870799069198) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 7895963147455695224848) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 963869282075787316) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348696) (lf 1098987171132375110) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 1153029267752779812) (lf 7231862348606289805445)) (node (lf 1417261) (lf 7822203200455068467230) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1098963530357309448) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638249640) (lf 8707601867903835865096) (lf 15638249640) (lf 15638249640))) (node (node (lf 918828891447050372) (lf 878297596391964716) (lf 1062963874422947908) (lf 918828891447050372)) (node (lf 64325255864357) (lf 9298023796645367906344) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 10403102742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838725143) (lf 117660831105096) (lf 8781713147352444665944) (lf 5838725143)) (node (lf 1548443) (lf 7822230230848925761582) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1107976778201088038) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 130851816718356) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 783705505234534416) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 135253890130038) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 135251071254566) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 8781532975879558823974) (lf 10134610055)) (node (lf 1062952877763674252) (lf 7896071241543333707806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920480632667160590) (lf 1130512367516958732) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 7969876220142187741192) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911371) (lf 1135001675037114412) (lf 1153052359644790852) (lf 96217938911371)) (node (lf 134702591025301) (lf 9298167911833444024360) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 16845684774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 8707754992490189996044) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825377289) (lf 123151745400899) (lf 3825377289) (lf 3825377289)) (node (lf 532541) (lf 918829986730311726) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 1098979474550980664) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7969885233938512265236) (lf 3195149) (lf 3195149))) (node (node (lf 127005338443943) (lf 7822284257551779889168) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 1135019264605519944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457359) (lf 129755526299716) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 127557845188696) (lf 1597575)) (node (lf 31338833158153) (lf 9298122862643030704144) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123517960) (lf 1135030259721961550) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15369543845) (lf 6124958618387998687240) (lf 15369543845) (lf 15369543845))) (node (node (lf 92368641532038) (lf 783715955963707422) (lf 936857586492817464) (lf 92368641532038)) (node (lf 3154485265) (lf 9298122870339612098590) (lf 3154485265) (lf 3154485265)) (node (lf 16309182611) (lf 891797947900542990) (lf 16309182611) (lf 16309182611)) (node (lf 7449731119) (lf 8560262102494514708488) (lf 7449731119) (lf 7449731119))) (node (node (lf 114358941237384) (lf 918841538447507508) (lf 1153051260267364422) (lf 114358941237384)) (node (lf 16577257623) (lf 864785691690139692) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 2097403) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 135249460641806) (lf 2056427) (lf 2056427))) (node (node (lf 1288081174635470862) (lf 711647911196475408) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 516143) (lf 9298023803242437673012) (lf 516143) (lf 516143)) (node (lf 6376054863) (lf 140750642962500) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 17181098006) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 135256305746036) (lf 4630683653)) (node (lf 128105521160329) (lf 774706002158518302) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082885) (lf 1130511267736879112) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 108860778528776) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167751181) (lf 1135014319085289502) (lf 9003083065844430651448) (lf 5167751181)) (node (lf 532497) (lf 9297942731852075089960) (lf 532497) (lf 532497)) (node (lf 134704470319301) (lf 882790749048438804) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 1152999579327774732) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 963875884313002048) (lf 1099008065410072684) (lf 5704687637)) (node (lf 466985) (lf 963864884029276204) (lf 466985) (lf 466985)) (node (lf 123709622509781) (lf 1130511269750145062) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014640521278) (lf 9076870019049658892302) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 8265096207105371308084) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025179345) (lf 140750777180230) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 9002902910864219226148) (lf 2617319431)) (node (lf 7315234829) (lf 7084360459103108497438) (lf 7315234829) (lf 7315234829)) (node (lf 8117504253868195217548) (lf 140747891343368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 7231871349203642138632) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 864785697394393132) (lf 140751448604740) (lf 43432789811215)) (node (lf 93089501971846011145191444) (lf 963862685005971496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 882790749182656534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 7231862344203410636812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 138546787188803) (lf 9076870059731589120088) (lf 14429642899)) (node (lf 1564827) (lf 864786790799114286) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 882806692436803640) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 9297942718657935556624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 954868679756595264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1130531064315183192) (lf 1990885) (lf 1990885)) (node (lf 3342663) (lf 13960151096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 8707755006783841157158) (lf 13355901063)) (node (lf 3154468903) (lf 86866653675550) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1130531059214909452) (lf 123709085556881) (lf 123709085556881)) (node (lf 130307900154029) (lf 9002893888271801679880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783705509597364358) (lf 864786796906020910) (lf 1062963874557165638) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 7527055302971760164908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 16845930564) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913369) (lf 1044949472155336716) (lf 7986913369) (lf 7986913369))) (node (node (lf 1261038683465875464) (lf 138551552344142) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107765) (lf 9298077843139431333934) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 140754334187576) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 1098992668220751892) (lf 3375385) (lf 3375385))) (node (node (lf 11745419399) (lf 918813493921644560) (lf 11745419399) (lf 11745419399)) (node (lf 117661100425350) (lf 138546787237960) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149)) (node (lf 3391829) (lf 17181474884) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 135254426697816) (lf 1335443)) (node (lf 7046897705) (lf 6641584558137745408030) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 6051198663690790535176) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 86866250981406) (lf 1044949475108126776) (lf 11476770955)) (node (lf 385065) (lf 7084324435803647606824) (lf 385065) (lf 385065)) (node (lf 46734814781461) (lf 1044920335231418382) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040935598) (lf 1153040260990173192) (lf 16040935598) (lf 16040935598))) (node (node (lf 5570207763) (lf 963869287243235380) (lf 1044953874765250648) (lf 5570207763)) (node (lf 1107986675349635222) (lf 9298023798844391161900) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288983) (lf 882795697320525860) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585126035516) (lf 1153011674090078222) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 999886538786652302) (lf 9297870661063897497616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 963869282075738164) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 972886381565771846) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 1062963871335940118) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 1044936279962468488) (lf 7895981169550786134046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 138002669043720) (lf 112713566560397) (lf 112713566560397)) (node (lf 860263) (lf 129751499767816) (lf 860263) (lf 860263))) (node (node (lf 95117487743109) (lf 878297596123529256) (lf 7969885260326791331908) (lf 95117487743109)) (node (lf 1482931) (lf 7896017203845363302440) (lf 1482931) (lf 1482931)) (node (lf 121510599237781) (lf 1130522263658627092) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007157) (lf 91268860657676) (lf 2007157) (lf 2007157))) (node (node (lf 116558232961156) (lf 1135012670153392192) (lf 140753461969006) (lf 116558232961156)) (node (lf 106115288703145) (lf 9298113870836938735660) (lf 106115288703145) (lf 106115288703145)) (node (lf 15034163412) (lf 138002669289510) (lf 15034163412) (lf 15034163412)) (node (lf 17249042656) (lf 90169885884436) (lf 17249042656) (lf 17249042656))) (node (node (lf 88255274378863047984037892) (lf 7822194185559232315408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 127557308735592) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506497) (lf 101166210285606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 1153049058962374692) (lf 4764852231)) (node (lf 130303739125901) (lf 7822230222052832739358) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 698140415009931276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 8781397851398063046664) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863667727) (lf 918841537910636588) (lf 9002983993249698086980) (lf 43433863667727)) (node (lf 101716973740197) (lf 8265060171711282511912) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1044920335768289302) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980596) (lf 1153011673955860492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 1008918477656555596) (lf 9003074085033454960744) (lf 14429642887)) (node (lf 2056371) (lf 7896071250339426730030) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 114361558589496) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 8707691946493453205524) (lf 3514795) (lf 3514795))) (node (node (lf 56627600613383) (lf 810727102998806544) (lf 56627600613383) (lf 56627600613383)) (node (lf 954875284410613892) (lf 7896161332227578953792) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990887) (lf 1130538760896692312) (lf 1990887) (lf 1990887)) (node (lf 3375437) (lf 130854232637496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751537159) (lf 918813493921603600) (lf 1062963872409681958) (lf 2751537159)) (node (lf 61026049777679) (lf 1134993975838048286) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034097808) (lf 1098963530625744908) (lf 15034097808) (lf 15034097808)) (node (lf 139104127393965) (lf 8560181037701221892104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 95668451000366) (lf 140751448621126) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 2056400) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986683961) (lf 8707836057283482812428) (lf 7986683961) (lf 7986683961))) (node (node (lf 1261056277933621256) (lf 1008923970718318659) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559221) (lf 1135002771931119662) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 138002669535300) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 8707908119275567382548) (lf 3375389) (lf 3375389))) (node (node (lf 2751782949) (lf 1134986279256653840) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964805) (lf 1135024762163740744) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 1130538762373087342) (lf 7852564549) (lf 7852564549)) (node (lf 3359063) (lf 129755660517446) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1138821) (lf 3359067) (lf 14497218648) (lf 1138821)) (node (lf 7046766631) (lf 954842291477528592) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 1135019264605536332) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 140753998405750) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605864921497911300) (lf 1008885487811190800) (lf 1153049059096592422) (lf 79791760605864921497911300)) (node (lf 855780147877691534) (lf 9298077834343338311710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718232147) (lf 698139315632504846) (lf 7718232147) (lf 7718232147)) (node (lf 9298226494919463764140) (lf 972891877848842248) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 1008901980485607470) (lf 9076770970644182138950) (lf 79724190736521)) (node (lf 16577454265) (lf 810742496161595436) (lf 16577454265) (lf 16577454265)) (node (lf 135804116066455) (lf 15838961772) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825560) (lf 107761669537806) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 156136825323532) (lf 6198817656675055681552) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980091053) (lf 9298167915131978907694) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1062957274601717828) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 101165136543766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 135255500439656) (lf 1409359877)) (node (lf 128104447402149) (lf 7822176178857304195102) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 16845438984) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 8781316786604770230280) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 954852741804097566) (lf 9002983986652628320312) (lf 7453250302387237781643)) (node (lf 368681) (lf 9297933724652820332584) (lf 368681) (lf 368681)) (node (lf 64327135043605) (lf 1130485979774369812) (lf 64327135043605) (lf 64327135043605)) (node (lf 893033) (lf 9003074032256896827400) (lf 893033) (lf 893033))) (node (node (lf 7748434236364146507923) (lf 1135006073083625524) (lf 140751985573976) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 1135001672419442732) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1062939682415673380) (lf 6510288981) (lf 6510288981)) (node (lf 139104664527037) (lf 936856484162600974) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 319523) (lf 7527028265980833103888) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8265060178308352278580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 91270471270436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 1153022670682914852) (lf 11074183301)) (node (lf 11745452171) (lf 783713201413275678) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 1130533257969762312) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108541542568) (lf 6125057697579801018376) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918813498284261508) (lf 1008913530189774888) (lf 1153030369411907652) (lf 918813498284261508)) (node (lf 1482805) (lf 7822284270745919422504) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1130537656821645332) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 118756651761676) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 116553870278723) (lf 9003056061838852423768) (lf 1237015)) (node (lf 1564861) (lf 810743595270570030) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1071947981182058534) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 118757188632596) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 125905692598437) (lf 7084333429808762830864) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 1008911876090298432) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 138004682899566) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 756694357259911184) (lf 1153022670817132582) (lf 10134560903)) (node (lf 846771849111306380) (lf 7527136360068471586846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 828747552983023628) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315693645) (lf 936849886690082824) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365063) (lf 963864889196724268) (lf 8781713136357328388164) (lf 87420906365063)) (node (lf 134702859493557) (lf 9298113868637915480104) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 11007123492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 936856484028383244) (lf 2023543) (lf 2023543))) (node (node (lf 3825393673) (lf 116553870327875) (lf 1153055660864077932) (lf 3825393673)) (node (lf 1548349) (lf 963865983540854830) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130533261190987832) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913))) (node (node (lf 10847144907794593103878) (lf 864770298124697616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 9298167925027583557696) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 1099005862830047336) (lf 1925283) (lf 1925283)) (node (lf 3539277) (lf 13960249412) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 16376266868) (lf 1138823)) (node (lf 3825541157) (lf 8265096187314162008080) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745161) (lf 1135023662652096590) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 8559919828922833928200) (lf 15906676901) (lf 15906676901))) (node (node (lf 79174032212100) (lf 756694358199435294) (lf 8707746009480191049784) (lf 79174032212100)) (node (lf 1071961176664227982) (lf 8265096195010743402526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 909359) (lf 1098992667415445512) (lf 909359) (lf 909359))) (node (node (lf 79724123619464) (lf 1135014320159031342) (lf 1153049061244076102) (lf 79724123619464)) (node (lf 12013854871) (lf 9297969755648862617644) (lf 12013854871) (lf 12013854871)) (node (lf 9076770979996205891734) (lf 16510050422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 127552879132686) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1302559) (lf 7084261372214724771856) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7822284277342989189172) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 1130537660042870852) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 129752439291926) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 17181802604) (lf 2483134469)) (node (lf 101716168319113) (lf 6420241643651337650206) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153092) (lf 1130494775062216712) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577847527) (lf 91268592222216) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167521805) (lf 1008913529518686238) (lf 9003056044246666379320) (lf 5167521805)) (node (lf 4362412049) (lf 783718699374067752) (lf 4362412049) (lf 4362412049)) (node (lf 119311307530437) (lf 747682760227078164) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896979) (lf 78074720927756) (lf 7986896979) (lf 7986896979))) (node (node (lf 434197) (lf 105557948653632) (lf 1108013065641574504) (lf 434197)) (node (lf 4362543145) (lf 8265060173910305767468) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 140748495478820) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 8707836058382994440206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193520556818524) (lf 1130537660177088582) (lf 193520556818524) (lf 193520556818524)) (node (lf 3506485) (lf 13959987236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7969885242734605287460) (lf 1105927)) (node (lf 7315234859) (lf 7895990176750040891422) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 1130537656016338952) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638233256) (lf 8781388844198808289288) (lf 15638233256) (lf 15638233256))) (node (node (lf 918828891648401540) (lf 810742501865848876) (lf 1071971073677705284) (lf 918828891648401540)) (node (lf 64325255864341) (lf 918826688061177896) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 738675561106538518) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 135249326424076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 123151745351715) (lf 9003074076237361938520) (lf 47830836371475)) (node (lf 2056381) (lf 7896017207143898185774) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130538757541249062) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 134150351650836) (lf 3260675) (lf 3260675))) (node (node (lf 125905692565637) (lf 7822203192758487072784) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 7896125303430559924288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 138005219770486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 17181229094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 936857585284857894) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 8265006123018195828766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 114359612309516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68726792429645) (lf 8560172030501967134728) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 1153055658179723332) (lf 96217938911367)) (node (lf 134702859460757) (lf 6641611587432091074604) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 12349300792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 9002902897670079692812) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972860937) (lf 123158389325902) (lf 5972860937) (lf 5972860937)) (node (lf 8389140541) (lf 7822338317239982850094) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1130537659237564472) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 8560181044298291658772) (lf 3244301) (lf 3244301))) (node (node (lf 11342766215) (lf 7896071233846752313360) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821735768159698950) (lf 116553870327880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 140754334580840) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 130855037943876) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 129756868477016) (lf 1204363)) (node (lf 57728185999397) (lf 9298167898639304491024) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 8707502788712033533960) (lf 1892455) (lf 1892455))) (node (node (lf 92368641532036) (lf 878297595452440606) (lf 8707755016679445807160) (lf 92368641532036)) (node (lf 385069) (lf 9298167906335885885470) (lf 385069) (lf 385069)) (node (lf 8929188018558074372242) (lf 1130512367651176462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040935654) (lf 8707836055084459556872) (lf 16040935654) (lf 16040935654))) (node (node (lf 114358941221000) (lf 107214463942708) (lf 9003083073541012045894) (lf 114358941221000)) (node (lf 855785096216887446) (lf 7822284272944942678060) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973401685) (lf 747687708499165220) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 17181032462) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 7822131135164449013776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516127) (lf 918833285130944564) (lf 516127) (lf 516127)) (node (lf 778327) (lf 140754334285892) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 936856484699471894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 17181884534) (lf 4630814725)) (node (lf 828755251310133384) (lf 7527046288075924013086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323595) (lf 891797947497889800) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 13959757832) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 774711505823563816) (lf 1153052358839484472) (lf 81000834017446539126980612)) (node (lf 11215908652483279650832) (lf 7084360464600666636328) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 117112149942421) (lf 891797948303196180) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 81373255860236) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 963875879145463872) (lf 140753327751276) (lf 117110136283283)) (node (lf 12953526453) (lf 1008900880974069804) (lf 12953526453) (lf 12953526453)) (node (lf 123159866687700) (lf 891803996086911014) (lf 123159866687700) (lf 123159866687700)) (node (lf 210014103650366) (lf 1153052356020912142) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 29140078370853) (lf 774698305577123856) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 9298113875234985246772) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345490649) (lf 140754334302278) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 8560262117887677497380) (lf 4764803079)) (node (lf 59926403915789) (lf 810734799177547806) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 140754333794312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 936839991085285384) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863553039) (lf 94562832375852) (lf 8560262135479863541828) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 1008898681950765096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 891797948437413910) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 7305649320498383061004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546503) (lf 138551552344136) (lf 1153052360986968152) (lf 10671546503)) (node (lf 2056383) (lf 7527136368864564609070) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130511270958104632) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 8707601874500905631764) (lf 3416479) (lf 3416479))) (node (node (lf 8412526037914533249156) (lf 7084360451406527102992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 963875879145553984) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1130533263338471512) (lf 1876163) (lf 1876163)) (node (lf 3375433) (lf 118759604551736) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 8781541983078813581350) (lf 13356032135)) (node (lf 3154436111) (lf 954849988058873886) (lf 3154436111) (lf 3154436111)) (node (lf 15034097868) (lf 1062934733606715404) (lf 15034097868) (lf 15034097868)) (node (lf 139104127590605) (lf 1153029265873731592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206245908618) (lf 107214061240366) (lf 1071971073811923014) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 783720898397323308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 13288824902) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913337) (lf 1062963870664851468) (lf 7986913337) (lf 7986913337))) (node (node (lf 1261056275651919880) (lf 1008922877850550356) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 499757) (lf 954858784151945262) (lf 499757) (lf 499757)) (node (lf 8389369941) (lf 891820488761327684) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1107999867475509268) (lf 3408153) (lf 3408153))) (node (node (lf 15503581351) (lf 79170072281104) (lf 15503581351) (lf 15503581351)) (node (lf 126457193447558) (lf 1008922871206674504) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852630117) (lf 1099009161364930670) (lf 7852630117) (lf 7852630117)) (node (lf 3424597) (lf 13960265798) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 17181638744) (lf 1597587)) (node (lf 7046766601) (lf 7084306415907579953182) (lf 7046766601) (lf 7046766601)) (node (lf 15772246155) (lf 698136016694919176) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 6124985639985762959368) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 107212987498526) (lf 1062963873617641528) (lf 13624254603)) (node (lf 4362461201) (lf 774711499716657192) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 1071941932995690510) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040902830) (lf 8707908112678497615880) (lf 16040902830) (lf 16040902830))) (node (node (lf 10134659219) (lf 963869282075697204) (lf 1062968273274765400) (lf 10134659219)) (node (lf 1107989974287171734) (lf 918828887084433452) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973401673) (lf 891802896575283236) (lf 5973401673) (lf 5973401673)) (node (lf 14020088509751603462204) (lf 7969741115451901263886) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 999903581552459926) (lf 6346436645261274316816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564847) (lf 1008905279020531764) (lf 1564847) (lf 1564847)) (node (lf 778271) (lf 1130522267014070342) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 1098992668354969622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 1153012775078117412) (lf 13221568645)) (node (lf 1044936279962452104) (lf 8264916051025648255006) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 1130522262853320712) (lf 130305886871693) (lf 130305886871693)) (node (lf 860233) (lf 130851011411976) (lf 860233) (lf 860233))) (node (node (lf 112709673787525) (lf 810740302842593320) (lf 8560181070686570725444) (lf 112709673787525)) (node (lf 12148170899) (lf 8264952085320225423400) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1044920335634071572) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566579) (lf 101164465455116) (lf 8389566579) (lf 8389566579))) (node (node (lf 116560313360530) (lf 1135014321366990912) (lf 140753864622196) (lf 116560313360530)) (node (lf 105565532881064) (lf 8265105209906579554348) (lf 105565532881064) (lf 105565532881064)) (node (lf 778333) (lf 1130522264866586662) (lf 778333) (lf 778333)) (node (lf 17249042624) (lf 91269397528596) (lf 17249042624) (lf 17249042624))) (node (node (lf 88255274414891845003001860) (lf 7895981161854204739600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 918839882200711232) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 138004280246376) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522881) (lf 107763280150566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 3539327) (lf 1153051257985663012) (lf 2617434119)) (node (lf 103915460010125) (lf 7896017198347805163550) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 10403020812) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 9002758780282980319240) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 94568939372588) (lf 1153040265016705092) (lf 81604190059559036492267526)) (node (lf 134702591025331) (lf 9298077839840896450600) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 1130531059885998102) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513849524) (lf 8560036924712169029644) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963857191810515078) (lf 1008918479804039244) (lf 1153051262549065832) (lf 963857191810515078)) (node (lf 1400987) (lf 8265006131814288850990) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 138002669436984) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 8781478922788425629716) (lf 3547567) (lf 3547567))) (node (node (lf 10846892702916925472774) (lf 7822230214356251344912) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 8265096213702441074752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1062977065811017832) (lf 1892547) (lf 1892547)) (node (lf 3391821) (lf 134152767569976) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2751602697) (lf 79170072240144) (lf 1071971071664439334) (lf 2751602697)) (node (lf 96218744414351) (lf 918821190637289502) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734800) (lf 1130537656284774412) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135037413930598604) (lf 8707754990291166740488) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 95662746656814) (lf 8560262136579375169606) (lf 9346855575561)) (node (lf 12416606375) (lf 9297942734051098345516) (lf 12416606375) (lf 12416606375)) (node (lf 135804250415255) (lf 14496784472) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597337) (lf 1153049057351761932) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302683) (lf 1135024764781297750) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7896161322331974303790) (lf 12953559213) (lf 12953559213)) (node (lf 1024093) (lf 972885282054144068) (lf 1024093) (lf 1024093)) (node (lf 3391773) (lf 9003056024455457079316) (lf 3391773) (lf 3391773))) (node (node (lf 22542605918217) (lf 918813494055895056) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 1135030259721961544) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 140753461534830) (lf 7852564517) (lf 7852564517)) (node (lf 3408215) (lf 130855172161606) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 1204357) (lf 3391835) (lf 15570960488) (lf 1204357)) (node (lf 31338833174537) (lf 963849490866487312) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 8265105227498765598796) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 140754334695542) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 1008913528579162128) (lf 1153051258119880742) (lf 92918464454791)) (node (lf 1071961176664260774) (lf 963857187447881758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 698140415144149006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135037413527748780) (lf 1044949471886901256) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114908697059469) (lf 1008913530592428078) (lf 1153040265150922822) (lf 114908697059469)) (node (lf 12416508055) (lf 7822230229749414133804) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571270) (lf 15973179502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862825528) (lf 108861181181966) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 156136825651220) (lf 6346391609265000529936) (lf 156136825651220) (lf 156136825651220)) (node (lf 1135012671898681516) (lf 864790089333997620) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353237) (lf 1130533261996294212) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 108861718052886) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 17181769832) (lf 2483101701)) (node (lf 101716168335497) (lf 7895963155152276619294) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468997) (lf 738675560167014408) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 954849988058832926) (lf 9076770962947600744504) (lf 1155085)) (node (lf 4362444817) (lf 7084333443002902364200) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632900) (lf 10403086356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 202317522370664) (lf 1153051256106614792) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1062977069367787624) (lf 1220629)) (node (lf 3825639465) (lf 918828887218683948) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1071946881670430756) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 7969876223440722624526) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 756683907470262288) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 9298077846437966217268) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 1071965573368102982) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326259) (lf 101166076067876) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 15772016811) (lf 7527055295275178770462) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 1071941932593037320) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542568) (lf 7305649318299359805448) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7527046280383705464964) (lf 1134999476013858856) (lf 972891881875374148) (lf 7527046280383705464964)) (node (lf 64325255864371) (lf 7896071247040891846696) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 1130538756333289492) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 127552744914956) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563219) (lf 116561319460936) (lf 9076843038133824847960) (lf 2080563219)) (node (lf 1548467) (lf 7527082325669036064814) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1098969578946330662) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 127553281785876) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 783705504831881232) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 1135012667535720512) (lf 1728707) (lf 1728707)) (node (lf 1153045214564909264) (lf 134154378502260) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293509) (lf 129753513033766) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 936856485773213734) (lf 11208302727)) (node (lf 1062952877763674276) (lf 864777995108745246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339946054) (lf 882790748511567884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389501005) (lf 7305793433487435923464) (lf 8389501005) (lf 8389501005))) (node (node (lf 96216999387271) (lf 1008900885470511148) (lf 9003074065242245660740) (lf 96216999387271)) (node (lf 101716973625493) (lf 8265105207707556298792) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 16845668388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 936857583540027404) (lf 974951) (lf 974951))) (node (node (lf 5972877321) (lf 117653516173347) (lf 1153056760509939822) (lf 5972877321)) (node (lf 4362575925) (lf 1008901980485648430) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1071957876786708536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 8560172037099036901396) (lf 3293449) (lf 3293449))) (node (node (lf 11745435815) (lf 7527136352371890192400) (lf 11745435815) (lf 11745435815)) (node (lf 56630151028807) (lf 112155421147208) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990851) (lf 1130537662458789992) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 118760409858116) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 16510484598) (lf 1204359)) (node (lf 2751766537) (lf 9298113855443775946768) (lf 2751766537) (lf 2751766537)) (node (lf 12101532535098123534404) (lf 1008923970718318670) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16443547845) (lf 78074452492296) (lf 16443547845) (lf 16443547845))) (node (node (lf 756683911430455428) (lf 774708756708950046) (lf 8781532985775163473976) (lf 756683911430455428)) (node (lf 8781505959233624260750) (lf 9298113863140357341214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 7449731119) (lf 1107999866670202888) (lf 7449731119) (lf 7449731119))) (node (node (lf 936828446616682632) (lf 864790095440904244) (lf 8781713137456840015942) (lf 936828446616682632)) (node (lf 16577355927) (lf 864785691287486508) (lf 16577355927) (lf 16577355927)) (node (lf 9076798002144061472918) (lf 16846340214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 129751902421006) (lf 2072827) (lf 2072827))) (node (node (lf 1288081172555022350) (lf 711647910793822224) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 532543) (lf 7896071253637961613364) (lf 532543) (lf 532543)) (node (lf 794719) (lf 1107993270875504708) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 130851950936086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 135255903092846) (lf 4630618117)) (node (lf 128105521160357) (lf 6641602572536254922782) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052438445024641036) (lf 828747552714588168) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911047) (lf 101164197019656) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020005381) (lf 1134996726899245086) (lf 9076843020541638803512) (lf 3020005381)) (node (lf 532521) (lf 7822203205952626606120) (lf 532521) (lf 532521)) (node (lf 134704738771155) (lf 1130494775867523092) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 7969633027961332547596) (lf 16577896691) (lf 16577896691))) (node (node (lf 696341) (lf 107215269199936) (lf 140753059315816) (lf 696341)) (node (lf 4362543145) (lf 9298077842039919706156) (lf 4362543145) (lf 4362543145)) (node (lf 794713) (lf 140754334023716) (lf 794713) (lf 794713)) (node (lf 9335178535360133824700) (lf 8781623034677966864398) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1135006070466002996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193520556818520) (lf 1107994370387132486) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359035) (lf 118758262374436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 8707755005684329529380) (lf 1006706695)) (node (lf 3020201997) (lf 8264925058224903012382) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 878300894926897196) (lf 1098992671441977412) (lf 1171471)) (node (lf 64325524299813) (lf 92364211814440) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 747682760361295894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 17181016076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546515) (lf 123151745351747) (lf 1153051261475323992) (lf 10671546515)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 140748629696550) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 135249863294996) (lf 3293443) (lf 3293443))) (node (node (lf 6641602578041397330052) (lf 7895990169053459496976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 17181573275) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 107764488110136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 7969885243834116915238) (lf 13355835527)) (node (lf 1062952877763625100) (lf 9298023791147809767454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339913230) (lf 972862741059141644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68726792233005) (lf 8707745983091911983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6420178585566483398790) (lf 810743601377476654) (lf 972891882009591878) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 16845832248) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 1153030365653811212) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5973155861) (lf 138549404860494) (lf 5973155861) (lf 5973155861)) (node (lf 4094074925) (lf 7896125293534955274286) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130538758749208632) (lf 8389402717) (lf 8389402717)) (node (lf 3162383) (lf 1044949472692207636) (lf 3162383) (lf 3162383))) (node (node (lf 15503532199) (lf 8265006115321614434320) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044231) (lf 117653516173384) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 1071986464089030764) (lf 7852597349) (lf 7852597349)) (node (lf 3342675) (lf 134153572876356) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 130856380121176) (lf 1335435)) (node (lf 57727112224777) (lf 6346436652957855711262) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 9298167936022699835476) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 9002650693891923230728) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1153030368606601272) (lf 1006739467)) (node (lf 4362461225) (lf 6420241649148895789096) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 114359612325902) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 8781623031379431981064) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 954862087988478004) (lf 9076870049835984470086) (lf 1204243)) (node (lf 1107989974287270054) (lf 7896071249239915102252) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5973401685) (lf 1130494776941264932) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585663037500) (lf 7969732108252646506510) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 105014031999119) (lf 7895918111459421437968) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581247) (lf 98961281581108) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 114362498113606) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 936857584211116054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 1044936279962468516) (lf 774706002561171486) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082829) (lf 1130512367248523272) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 118756383326216) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 878296496611885096) (lf 9076897063737167347768) (lf 95117487743115)) (node (lf 1466419) (lf 810740296735686696) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 1130512368053829652) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 7969669056758351577100) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 1008911880586788928) (lf 1099009164921700462) (lf 117110136283269)) (node (lf 12416622761) (lf 1135001672419491884) (lf 12416622761) (lf 12416622761)) (node (lf 14564376788) (lf 1130512369261789222) (lf 14564376788) (lf 14564376788)) (node (lf 1720439936224313406) (lf 82473304375316) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 88253503491431971867082756) (lf 7527046280379342618640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 118761215713368) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 135250937036836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 8707836070477622345764) (lf 1543626759)) (node (lf 95119232770189) (lf 7527082316872943042590) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 7969741112153366380552) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 107213927022636) (lf 8707836088069808390212) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 1134999473396187176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 114359612391446) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 936838891842076684) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532423) (lf 112155421147203) (lf 9076897081329353392216) (lf 118208171532423)) (node (lf 1466539) (lf 864786791201767470) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 891813891691561016) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 936839991890591764) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 810727102596153360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1008911876090347584) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1130534362850115672) (lf 1876131) (lf 1876131)) (node (lf 3408201) (lf 127555697705016) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7305658333200028598407) (lf 89619861930000) (lf 972891879862108198) (lf 7305658333200028598407)) (node (lf 7449468967) (lf 963857187447832606) (lf 7449468967) (lf 7449468967)) (node (lf 14027423888) (lf 1071941932861472780) (lf 14027423888) (lf 14027423888)) (node (lf 139104127590573) (lf 936857583271591944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206245908614) (lf 918829992434565166) (lf 1098992671576195142) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 7822203208151649861676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 16845946950) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986815065) (lf 1107999866938638348) (lf 7986815065) (lf 7986815065))) (node (node (lf 1261056277933637652) (lf 1135023665269669972) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107757) (lf 963865983540903982) (lf 8389107757) (lf 8389107757)) (node (lf 761941) (lf 1130512371275055172) (lf 761941) (lf 761941)) (node (lf 3424537) (lf 140751448211476) (lf 3424537) (lf 3424537))) (node (node (lf 8486285992611741450374) (lf 954842291477479440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 1135023662652096584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 1130537662861443182) (lf 7315693637) (lf 7315693637)) (node (lf 3473749) (lf 118760544075846) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 756691603649003550) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 1130481580922486792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 7305577260705321746440) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 918841536971112478) (lf 1071971072872398904) (lf 11476787339)) (node (lf 532527) (lf 7527046293573482151976) (lf 532527) (lf 532527)) (node (lf 64327403610181) (lf 1130534357884059662) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976937) (lf 8781695088973470040072) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 1071975472529522776) (lf 14161191059)) (node (lf 1107989973884518550) (lf 94563235069996) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973401673) (lf 1130512369127571492) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719085) (lf 1153012773601722382) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459918) (lf 6420223621556246741008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564831) (lf 1135006070465953844) (lf 1564831) (lf 1564831)) (node (lf 15101321431) (lf 1044943975603830854) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 140751448227862) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7231952429390097743908) (lf 10000375941)) (node (lf 11745468587) (lf 9297933719155262193694) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 1044920334828765192) (lf 121510062301381) (lf 121510062301381)) (node (lf 860201) (lf 134149546344456) (lf 860201) (lf 860201))) (node (node (lf 112711552868493) (lf 864783498371137576) (lf 8707755023276515573828) (lf 112711552868493)) (node (lf 16308936883) (lf 9297969753449839362088) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 1130531059751780372) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415253) (lf 107761535320076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 112155286896707) (lf 140753998839926) (lf 954862087049461892)) (node (lf 516157) (lf 9298122878036193493036) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1044926383417786406) (lf 761939) (lf 761939)) (node (lf 141304157438144) (lf 101165002326036) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 105558351347776) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 129756331991148) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 13086818339) (lf 1153052357497307172) (lf 4764917767)) (node (lf 130304812884133) (lf 8264952079822667284510) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 16845471756) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742797) (lf 1153012773199069192) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723237347941498886) (lf 107213927071788) (lf 8707908145663846449220) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 1008898681950814248) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 1071941933532561430) (lf 65426781003799) (lf 65426781003799)) (node (lf 1103514964915290292) (lf 9002758782482003574796) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675913) (lf 1135019267223158860) (lf 1153052362060709992) (lf 1543675913)) (node (lf 2056363) (lf 9298023799943902789678) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130522266074546232) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 9002839851673342902292) (lf 3383707) (lf 3383707))) (node (node (lf 10847144907794660253730) (lf 7896017190651223769104) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1026937276495052932) (lf 9298113881832055013440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 1130533264412213352) (lf 1892515) (lf 1892515)) (node (lf 3440973) (lf 135252279214136) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899086345) (lf 107212048023568) (lf 8560262118987189125158) (lf 4899086345)) (node (lf 131403384971431) (lf 7822338308443889827870) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1107970729880502284) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 8781541966586139164680) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973581) (lf 107214061289518) (lf 8707836089169320017990) (lf 1140973581)) (node (lf 12416606359) (lf 7084360466799689891884) (lf 12416606359) (lf 12416606359)) (node (lf 135804116164807) (lf 16846094424) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597305) (lf 81373390077966) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269907) (lf 1135024762163740739) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9298113871936450363438) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1130522266879852612) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1153049057888632852) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241189) (lf 7822338300747308433424) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 954875276826361932) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 140754334629998) (lf 6778560549) (lf 6778560549)) (node (lf 3424599) (lf 134153707094086) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p35998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1602a9284a54f45d409c52a587320eaa8abc2710d3142de31183e987760fa2853d0b70dfe1bf485350b7a16e1c0c8ab52a38c5e1a52950c3bb00c20faa94fc05300c23a0294ec2bb06c54a6e37a86f321414a661a5835d04c94a5e0d686310bd541c6029805520e14a568cf8760a527048c2788494a523089c318806703ed4a3e3188694a51b09c434d528ba516278c36189dca5171b143638a0ea51312b493c5287810a1e4e3c9928390821d8a3d2c8330f491e6e3cd928301094a161dd83e90f9702143e59283907e1d82940c6f11b9949fe11f8284a4fb0df491e527b894e21243fac83b0fe949e61e0803d07bd1ad62f587110d6a159a3cdc1a50f3521163128644837f068c90281be8eab21143aa88150b5520e642487090eaf1d5c41c43cf87720f3a93bc83f0f9549d693a8fc503f63ec293ac211040a3e92939c1a3037549c6032808c93430cc44d0526f850a1a620f4c1e90d3149b61b98716a4d7189432152658e224992934c76d0f29499e11f8362a4cb1ac42b35263859217cc01881bca4c308fc04f80eea4bf1b54395525d823a04ea066c4170ada10ba064c0c9000a033292dc39101b6064a3ddc6e90e6119be1bb866f0e351cb640d881d0f7506760be819c876b481c3c541438b121cb209ec13d000e050a1d9c1ab00761844174822d03a902561da83450765024e04a80030125496602383daa4af196420f43f980e60fe292ac5ad24a71cd43bbd17d1025141641d877687f30f0c282863307f1494630283d8a49f181c926c2250c8d492e2f981ba87ef0f0c1fb5249898214d2261c4b30986159a923c2c306c5491615d8316a48700540ae43f387860fca920c3c10356012400f523f8912159a91ec23f04c9327e64f8c9d0acd48ee309804907b91f1e40887c6a47321043c943f389f60fca91bc62924610fde27d83f68f330114177813e8ea71d4c3cc40a58302029291ac0a101e148ce1e183f2a4630f0c1fa522f8c5e48b631b8286a44b0f0c91252238386007a3c3d2230f0d48ae344828a8f1b1d643c6519b8c1a1a023f5d19b0fd548a63298694a44f485c42152258c6e0fd23f3c7e72447214c4095221847e0a2a90fc585099548761e183f8a437482c2d65219878618dc1fc476d90661db290bc8530fcd48562c08452a427160c1c192118e1e1cb2907c8410f851fee42987faa41b1df440a47598eb21faa905d18b102948263fd88531085200e40e8802a40f1d5c3ff52058f8e20443cb52038b121162900c37d23a147663d5883b0efd1d7e0be818101e11a76239869d0ebe480439c920123b2271c15882ab155247a457851d987261a34150829b13ea27ec4d1859922ea4762900d1fd13ca47fe1508b52a3fb0acc14f89c6a3f70e3c1c98b528f371e6c0f151f98d8a0dcc38c51f78ca619fa8fac62d0d2947c611f8286a3d7189c32151e38c061b6c2ed86428c9b193437e86ff1fa919367eb87012025192e32585cf0c9920867ee90190e06408a3afc8210e721a7423991e30ebe47aa428c5db0bc21a523c1c5cf0ba21a523afc3710ebe1e0c5f9475fa3e247d419c83ab068e1d7c4fd82ab16491d7e8df884303ce1d7c18b88510dca47528fac37123c21e0e2be875ba37e21343ad878323e704b40c351f186e20df411f83ab06420ce48f0857d237e1b144218849109a1d7c3ab875b10a21eac3c18189014e09940d982d5068247be2cc9194a3db45b442651eb93ae0ac41558ab7160247a61be91e786720eaa8f2c1890e36029c32e91d0a3c720841bd869d23c60eaa415c85110a620aa8f1c335104147864fd82b115ad477e3af88510e694776312864a905f1d6441751b586ea46d28edd17d1085476639a89d710aa475e8c591bea3ab16648e9c68b0e6147161be83aaa37f0dc48e251ad863e0d5c147492b835e06c41b148218e7a1a7423985b7235a2794410817d033a067c07580ed125e24ac38782ab161e0e1433d823f04ce47441b180410242007a8d6c36b08e6474c8d682af056646fc1928599071e1a2c8e7d1cf0749474e15989f4a3a308fc13551cfa2de1cd28e6c41b0acd472e1a48286a3931c3c1c2867b0e5d471e37986f1202547162be86c50e31470e8d583a4a37f11cc4eb91bf134547063db877d908e1df28dfc381047e07048de844904cd46f60e0838104c946ee091819c8f53211c3d451b9878a0f1c2b3487790f221dc00f51b787ae007a8dac57d0cd21c6a8d9c2bb236308fc1c08362a35f15f40c351ad85520acc4da51aba3161eda8d4c75f0ff6139a8d3c57d0e3146963018642a347183c1ef51a18f22467e41f879a8d3b11cc34e839d13ea271c14f89e50736263c8cec0db23051a761cf839d23391a6e34d85d90d3946768ce82a1148946763de82a116c520865df8a630f7b034c8c140f79e2203d607a800d01ed1d763ae87bc8e931d2441085cca33720c442c51998d1a465e2ce8734a32b1a2c39a519387321cf28c8c11d003d463e0be819ea31b1224266518b908e21128c4c193230f1ed48c2c8530f0d460e2cd868b072a1cd48c0c19322ff216c3c7c81d0f1d45f64298850a2f70eac8bcc347062d45de42888590ebe1d6442187eb0e3615042365175867645ce1bd83aaa2e30e04133516f90a2214c3da516d8eb61e0a8b5c58d0b5945a62b8836b030d16c62c8838d032116be2d8853d0b5d) (ReplayFast.packedGroup 6 0x1804321503b80b6188c13a903b216d4bce30583dca5df1e0c93552eb90a24db295bc39f253716848c7525f8f06190a925c625245120ce06f883303c140ee3e987a303c1214e10d82012075211e31881f6908318a490e483f8c124bf241dd1b926c520c631a92b690530164975482182fa4d92326c64d1041209e1e09380904b013c9aa482380a64c2240ec3c125e9206e030932890230eec977480f8de24a6a406c1a32495202e387925e8f7716543dd41b9834606e20dbc1a3036d06f60d181bc879b0ee41e643d387720f4a0f2c1a503c907760d281dc87d70eec1f541e1834a07820efc1a503bd0fb61dd83ec8f7f101c97947858f7e1e123d8c81d0f611f8e40e881a8f6720743f14779903a1de215cc7b305711d463d987508e9f20443a747d190221f423f0c8310fc11f6641887d88f5720ec3d547a7908e1e9a1a1c84706851f7642387dc8fdb214c3f6474d90521d323b5c8410ed51d1e41f87468b9b209c2e64807904a1732402c8230b99152640785488fdf202c2a447ed900a15223d8c80d0a911e9e4038548890f1fbc243474d8fda121a1a1c7b106850ae63d382b880031d34000474b8e9600023a3c74700011d3e3a780008ea31d4400052fb8e3e182497d53878bc219fa9c2c62f07e14cfe02d933ea5bf14cc96f530d80c24c3217dc3c305f54b4e0d592d2a55b1c4495641bb8bf206ea949c3c7252542de03090b6a4af0f1492b41438e1e050a92dc59b24b5498e10a9262a4b30f0492c5383873247121f9c07307e549461e0925087ef01cc1fb524f8c56493a092c17f02491ae638886b8849306bc12441f7835a07da20fc3c5083d075e0d581d683ab06ac0ea41d1835607420e9c1ab03a50f6e1e083da87c30f041f0472b8e1e1caa394c70f0e511c9e3878726892b0f1c24a41cf8356073a0cdc17d033506860be81a0833305f40cc472f8e1e1cba8d3c379234d0f761e083dc87b30f041ec523b878248ea8e4c58923914e0622183dca6ff0d5c1a88316a6fb007c2ee81f684df1224283426984d20d2413752f380664bca9bdc06926f318bc91853778ca619f2992c60b26494a461ce91b2850306b4948827f05024dc29bac2c5027d1e8e3d987a2a6e7106c22b537185fa0d8a9b7c5e90bbe1bba9b6c62d0ddd4dae01e831ca4ab163c92a47ff8a921ffc273536981164d9e00280f2a6cb0e7c0cc52dd8c664b723f9c8470fe54bce1dc85f125e54d661dd9358a6c749942b381230929131603a9218896b131425a5361834a09ec0f043d187720f420f1c1a503c54d7e0d2861903c54d761c18362a6b703f404253198c124c629acc4d907d54bfe0d292fea6af12fc29b48098a921ffe3ff883b10114d5630c9308a6a7040c04253518c6a1bba9a7c04724b9140e329871f0cf913fe28184fea69b1e8c2e687b3104d4cbe039932ea69712c42b353498b0a13329a3c62907eb0f0c03483f48edf20fc3b7534580720242987c605097e4c3a3d7c8530f5e0d0a9a1c62925b54c260d2820326114d06300931ea67f186c23283e889a700e404644cf899e1534269533d8c0621121efc3c107bd1f3e06f87710f9d4cee3138644a6730d2414253378c92174c3775335872e0c541a383aaa66718ac1159320a64b0f04992533185d604f2997c62907ed4cb62ee85df003d0bfe17f8362a65709c4079532987764bbc9869301a6021f42993c3c30c024c96021844f07b91136226843b0acd13fe27f8566a64718a4990c6050c914c4e0d2805326254c7e3298680a63b0ee401483d0a637189434c52fda5fa1c7c11f91bd0d0d4c3e1e0930ea5f34be433e53198d5e1c7c36c5283848e0d8a3e1d2830f854c5e014850ea62b0694989c62103c54c4635786eea61f011c1ef530d834a188c0f1530b878218141ef530984ea078230fc3bb0c3e135c1f553078006004c30784bd07bd4c1625f813aa607483c3e6530190221e8227bc4f709e2159a97fc27703c14bf638f92fb8cfe4be62f086d88a1f0ee42fd849f07a1143628685550a1d489603a9224a5ef122428552f58d5e183c2f552f389420f42978c60f097a49e28d1c3c123453b5e01380231dad4bbe30f84e107d51d9e4088766863b0194048431b86360d3c18e52ed8c061922931c1a324c54b9e0d292e6a5d7069413a81e101ba20ce3cf877190661dc2974c00302b94b9e30c805d03c50fc61e183f0a5cb08cc04942fb80de0fd217bc2fb068e0bda971c73325c345fc0c852df8afe167c2e052dd89f20fc296dc6050c854b6696c8f3f02da3f5296cc16b02e23d12109d2d925b63ec41098fd6a5b7085c10f8fa6a5b338e471782151c551b8e0d58041039d05a60b48f451faa05847c541698dc63cfc0b48f368dc705bc0b18f848dbb047409c46878dc6174c36e46838d0e174434152d78d8a1b1c5ef52d58e7a171a969c61303ad12d625a8566a5a3194c34b52cf8132030a966c6af0db5067e1a583450b42067a965c30506020d8a964c39d06294b1e2f4801ea58b04740ae42558b9e174434b41bb834600b412a81baa587026407752c18e1e1cfa95fc67b0e7546ee0be91bb0acd4af61cc9220a57703cc120809904d917261a882668b8f17242a585c6a573173c34b52b78dde0c4c28452b586161422959c5a10b814ac604c80c4a55f060406252ad89161ae2955c09901e14aa60d78241003d)) (q (ReplayFast.packedGroup 6 0x15c43d3554187820f14228553f8ada53b2a9ec6cd0da617aaa9dc39f0b4654e60ac819caa6f176c2e786deaa6b15c4a9144698dd20f9427184690eb22002a99c39f02aa0662a98c5712a4654be90685aaaa5b1634a95c5712a4654a690685acaa4f15742ab850aaa4b1e1c2d5552386ea02ac0c45521a1923a1c1ff90f0a9f3195420f428d872a53e2144c28d06a20a22a6fc59729bd547e34e8476aa3b0e74a8dc1e72a334dfc14355178dd253aaa8ac7fd231651f2a89c6c50d8e2fdaa81c5832a0554461cc8286aa1f15bc8fc412589220492a86c37f2421542e31f8ad6aa130dfca83c739076148661fc9219062d465e1ca9196a3330e448cc550586de06d419482d8a95b049ca5655038e724842a80c5790e3553fe17586daa9fb0deca3a48398dd220e48d354fb8e1251e439954f9a2fe0652915c0cf245553de30681d0a8d715fca3554f583ce0a1aa79c62d0d2d53c60e886110c1a1cba337c5790cdd53be1a082d6a9db105c21854eb8902145427354e98a6e539e2cf85c4a9731654a5c54e58dd2538e1c78732a9c3213ca3e47e38fc620f2a6fc3952971537623985810b81534e05d94d2a9b745f48cac59b072a4652a6cc1c105e1535e3158642a9ab1a3439a54d3816e007aa68c2bb05e9533e23980bf0cf64e32a66c60b07bd532e372814506351ece3d9842ca993105c216482b90561a9aa63c41708db1a2c23654c58c1e0f72a61c843242e11b2a60c48d024952fe0f980e7050952f6085826aa9771e143fc54b98dd21ccaa5bc265296b18340ea54b38e3e099aa58c1c105e552be1be94748a13122428454ad8d760bd2a55c41708d94e369c68456a95315e433394a786f21c6a383c63f0e0d5296036801ea94711dc2e354a18d861b145cc549f80c603e2a4ec111022a0994031822d28c9526e05f826aa93315d48fc549787260e54522549586fe51d2a36c3a128d9524e1ca91810e65524631983f0a91f1fac233548d814e1974135548b8d261cd2a44c5d90c85521e8c591f8a90b1cd43f5846ca90709ac051865b083d520609381868b9317241d5547f8aea1b0c38c547d8d86469aa3dd1db0e3151e63ab8856a8ef1ec442d547587320ec2882c51d220951ce1cc828a895f12bc2b354718aaa1322a35c59f28d551bea33842ea8db03a494d546b8a66170aa34c0e9051505cea2b8172a8cf1f843c0546580760242a31c80310b5518631983f48f671ecc426545f8c220742a2ec8490eae1c323adc3730eb5516e20f8566a8b3212c3f08430a8af1df43ba545584ca090c33e5453899a1324a28c04725e550ce0229432a89f182436d85e10cf945ce1cb833522e5513602281cea8970e540ca8733289305143728318a88f079c14254458672192aa21c60703a151060399232a87f17fc9f2543d8c0e50ee01d81d2a87308349f250e78c0618148735359a6b21d828c8c06b232150de31181e0a6bb1b7c36c82bb26b950d69f28103250d1e662608798a867047c09c5431804e040c9439418a85f0a0c0ac80f8a85b01bc9bc539b894a4e6aa15c46d0fdf1d643f754298c26209a423c06d108d509e30c804f0ec250968cf81e2859301cc28541b7859206daa09c613282550160229404a6eb17fc9ba54238b46463aa10c6071089507e022861105de0752a0ec04307b5506e2df810d08f150662f993e4a82f184c02483e0a82b17842e886dea6b7008c027935aa82701241ef44f389e613bc2b354118be2502aa07c4bf24b150363028826a717011c9c548278086209aa05c3d1079e15cc240940988621f843f754078bfa4f9297fc61d25fd5016117860728070b9c0ea54018c3a208a9fdc2cb27f54ffe0399236a7fb17fc1e753fb8bfa06f29fcc2bb06314fde31482faa7eb021494a81e0a7e707e432553f18c5219229f7c62b0c914fb631b81f6a7d7019c04853e98e8e1da405a532b80c6041404c932aa7cf041404653e5805a093c93953e380660b240de53e180ba078a9efc61103a94f7615d839d06314f6e2e79230a7b30e048e853d7817e1152554c20504ea2aa29eac39922e94f4e2aa85c0a7a300d42ff93cd05921f243a981bca79f018431192fea79b12841e853cb8422101c9e4c5ff24e648141e853c783ee075494881d2a78b184c0ea53c3828e1d1a9e0c37d07560d4413553bf8c26074a9dec03b039d4dd601a83d1037a125c9ba445b8c32082c0f0445588aa153c22d5359a33e4c32995c62300c2467c99581e0908f0a0c423449389261adc092534b89764d2a12dc05f26b1026e12d865701354eee1cb83aca77313749dbc5ab0f4e20523e7c05b267e09e43e753b585760bc29d9c2470bd54ec626383e0a75f176433e409b813609229d6c55509951dbe31293aa81bb1dbc06e53ab8c0219129d4c5830e4d4e9e1cc83aea74b15fc26553a38b0211429d0c65310394e7e01b8110a73b04d4092539b8bf60f429ccc27503c14e5e11580908e970d1418f40df8e96037a9cac03d272718141ee483384ea20ca9c8c39b03314cde3139336a06f189c988485393b60c944f4477190a6410410290368e971dc43a5538fa6060faa9c6c5570b81066e2d0819aa717131c8d1538980d248ca9c0c0691081347e68e8d1f0acd46b61ce91aca6cb0d5c18f53638e9e1e829aac61707d14ca602c82750c320782984c62f24394bf6980930ca5eb) (q (ReplayFast.packedGroup 6 0xf2428985530ac2185430b86191b6613243df8daf8ab615846d78d350d5e20c26d9c6c90f7e36ca670c0290dee1bf42f88763241e0f44351851519c2185430b8619005217c41e884971b660f0c7024ce18d4600a42f88763241e0f4424b8df50ec249dc6568ce11b6537d66fc8dfd263237d2670c62f0ca60f0c3518761233e1d8c90785f11c0a014c8ab81e0995b01541f547bf8a26156c2b08181243a1efc6a5850b1bf231fca17935b19411efe1fc922902ce337a287c21d005217c43df83d10a1e125c67693170206021467080531a8e4cc4656531798b24cc463d4ce182ce4c5c183813d05d6338298bc307194538160149317079e0f4421084970a07140c9148df48a0718246a78df90a0638126a7c6090d5e4c646fe8d4f267b194c94b4db39b5e36cc98c8daaa65b05fc0be84fb02b94c860e48264a58f05fc0c085e7258d37be3058ddd88820f726dfc17f03024cb2661c17f02fa057263ac60527dd22464da80ad16391b263648d0490d7025c07f80b48e8f16fc1d846c986960d74135886b11221d1c6118c75007a33c42a98565007a116401c803b04a610ac661842b0aa6159422c834b06b24de458e8cb507fa32f431291a505f21b246a1c2330c95330e9bc8b1d1986333667a83fd1a01330e01e803b007233343128cc325d933361a5855306b2158417c84d1160604cc5944cc3807200ec1a5835904660bc40968b0298eb306c01e803b007255443528c71199a31646308c670696154c1ac856118f60be42688c748e8f1d1c62e48f980aa06040be80f90506318c10186232ad51d1e3a387658d4a34023a3c253112221ac010834b06ba09ac2b2855306b21d940d981a30bf2083c9f28791199a23e422b8cc307760154a1a83ff1af2371c02382f919720b4458180a902521d1a661c5650aa6115c666820f0bf24f943c881a30c4a040c129807906960d741358cc31b7e043ca168d429b7f00844db88692abe02a40238747025232e2661c04f198523e63b2820f0bf24f943cb8767112221ac010818102fa48dc6df943526b601540298c9311f234d26dfcccd0c4a350c1ff84031b7e4b6c6be4dbf8aa618942b292db08b2364c6d1c5bf08e9350e2a9834b0e5e083c2fc93e50f2e1f1c129802106ba09ac6d585650aa64b6c22c8d7508560f4c3618b2e9a4b365c2018db69987325ca168d968ed7189496d47659122094c435834b06ba09ac0bf81810eca1dac9208045038e08bc66686c98aa6159422c834b0ac21cbc2688d2516062cbc59486c90266330a692c42b1aa6362c65982cd0cce2c323b5c25306960d741358553199a1cbc694876b0c4a01e42b285531a4a4b6c22c4d25965e4b6c36286c300962c0c09b8b28999b180c9354c438f8602123b5c62508564b6c68d47658eca094c03c889106960d74135876b2aba4cf431285650696154c3978aa50cce2a7c99084588ed750844484765912221ac1a5835d04d633343b594210c4a07dc13882190642040c129834b06b2310c3b2933d0f4a0bcc15a832515311dae44882250ed634860c0817d11f30a0c07c476b999a040c129886b004232347d6809711f21d8c3b58d21016923e60278219004223e40424d2180f210840868476999b192c11282291a3132ae1ac85610612553c35c4c75894a0b445834c43820600842b2855b0aa6158447c808500aa01440b88d1f199a4cbc69048f982d605c40b28cab1a423334023932f1a360ffc68e48d9aade0432465c18102fa368a45bc1290e9d22463508d0690d70d2c1ae826b02fe0604ab2886b03564904ab3801f112222dc1298c42916f154c2b2845906ba0d4c63a8def116e0a1c6a18277016623e245bc2250d463772448cd0506960d7413585530aca06040bf886b248211640d5801f036655941a99553050e2242435d56506960d74135817f06a60604ab6955111b2232c1458287035a007c43588b718871a8463b48b7878210ac678486baaa231d469280ad10d6555c6df8ddd021222dc1078c42919755440bf8181119655cc4488def1a4a09dc6a181ad003e1774aab81f71bba07e445b4891919606040be80f902fe0604ab881ad003e0f044485573919606040be8c7704f203e462b5551aae6554463a556daaca0d2c1ae826b0aca05fc1a98553030211641e0801f035a0a1cab79571119655ccab68c74aae7093c1298d24aae355c413c82751a8955c62b2855b0aa615846478277193d55be0c0817d01f155b66318c5718c209d412888caaacf05fc0c09566aad706040be80f90ebe09c407d93f4aad34a54042556783a606ac2ea801eaacb05fc0c09563003e36162ee8d84aac7177c2f28694aac30e341d248d982fe060446c88db003d557e636842b1af122460be88df11b6224406d8c910856315aaaed55d03f6083c615555d9a2a080c613555baab608441028d14aab7348c0fd8d3eaab304243af55558bbe175c3214da3821203ba6c2c5e30d2922de1e08d850bfe093c01783c31b4622dc1158c4307fe5552aabc3c31b460f046c283fd11ad555602a9434aaa717541e0955304a6236c2158d1b03a608943528d80aaa731840e982250d4a31c2465c17f0302232c464801eaaa30944630418f8296063a405c5870706202aaa7c2e903a155360598188aa971c4c32c8566aa9306bc0d68284aa8f15c48f9554582a2055c00f55438b1e) (ReplayFast.packedGroup 6 0x191c2878e051b7541c60bf818118c249043a343cd8f860f326fac50f246e34026b0c2650d0534b6042929525fd34860238cb8995732e40b58d5a98a704344cf46478a1e191c6804c4f82fe01141738138989708646b046478d920d741a586010c8e09943218dbf0386192a623cc631a8a34d43e78c8e985f0a1cab74747804600a4633464f8c56312a323c6c90c9e191c6968cab0d9218041ae83530e8e535c1434c2199e20ffc67a48d986960d4c1d5474799561b2432786470c0230bc46c956f06960d4c61089c70e8e30d631486428e8f0d2c1a98cc30e8e11ea618c22f0c9530beab7810d1837306c14f829513653086ab8862b03ee08a41d54c1da2d6536c4094c1b935e0aa44e2483f95e20aa45a948338bfe50d235fc60129121a02327c60108821a042ec92da8c8f32ac6238c1b0d9218041ae817f06a60604627867f0d06193c2f185e50bb2007c35f864718560a1c30e956f183a025c07f8059107e20cc0fc82012aba553c617483f88ca48dc61a464799561b243008c1b189e1a0c33f864f0bb206040bf85e50bc6007c35f8c311842191c0c0817f0d92180433f85e50bc6007c2f082250096314c41f81370db53086210802f03ee55bc1128229183a309c617809701fe093c2ff9439169749a405a46bf9862311c1ae835316961afc60e828b04f2308235fc42127ee30d430d86bf189708a432346bf8d7e08946fa46bf985e312c2fd802f07720d2c1ac8c2705e6068c12782cb28722c343c887970e921f1c35f83d29843312c1a5835903ee08941148c27185e0bcc12782cb15d92d2e6188c4b0bf6311c1ae834b06a6154c1ac856118560a1c13b956f183a016483880451a42308426882f5169630ba838cc2b184e55749f28ed7a3424bfa690c22f0c8d313e6188c470c020d741a985530ac234846d98c2b050e09dc627822f2a9e50146258c2109a2129457b82a5155d313e6178c530e3e312c97a86270dea313a5a5c4a5059a2d2a6fac34b06b2510cab3804505e936ce315924c9a43311c97a8c270c2a18ac3148c2b2aba30d413b8061287e46840f04cab9c0a32aa661ccc308060ffc6be4cc39aea10246cd4c61804e008c6304cad841e50fa655c6c9195a32842878c71187e360401181031956330c691943f0bfe1e5c3b38db3286a4d6c0298c9b1a4234fa6d9c3ff26f2367a661cc3f195618346d992290c2a18bc31890711a7e02143b0956b233e208c64d4cab8ca607e4101820f043234fc6918d61035a18c430695671956002c2f54cad8d92143c1ae834b04ca37d47028c710c1a36cc081802326f2367c02a92290c2a36fc31880451a7e32f4101815f010a336c3b08cc324ee13546564e05a4961b226fac50f0d92492c61f4db3830205fc92093791b6649ac61f4db39b660ffc9358d9e9b6749ac6c0450f8d920d740bf834b0302143c6958db31bea49041328ca09beb4de46fa840b080a23e26facc3507fa30c26d9cc3906960d740c0817f0a1e36bc92082651a5605f4206821d080a351c6db8c6d1dae3eb46cb81a3049e5064a1693090f22043c64b84fb10d2261c04b804f2786335a6d7cc39081635e26c9c15f1971363e3518d889a970d741a9818102fa03e491682fa8a1f143c695c6a31a0d3306660815f19bd1f2e3518da68a1f352c2878c230f96040c01186c9043a4de491486150c6234d4029956b010a324c3b0919f104923e69bc8d748a1f308c6a587cb0206008c0c0817f2482087430b8055010a1d8493b8cad09aa143c0bf817d25d6363c408815d19a5143e611850f19f2352c3e58103043a008c30b928500aa02143b09277195a164c3b1920f0be20f441e785730902108421188f919fa506c68848f98d12033ca1547cb830205fc920821d0d92197463380290d4631dc9bc8d2b11f231a430b80550f9632b247cc02926f234ac47c8c689a9733e4611821d0d9219741ae834b04ca1a8c6a58c6118ee009c9bc8c690c2e015469580850ec249dc65688f918ce32863058ca091f3015430b821d250a02142c9876311f2483c62b845d2821352e3518c23043a364c6a58055286233926c9d3791a0d35c62208d53897a0f62695c0fb0ebe34aa6a7d32d19a5352e10e86390aca156c2a985611a3e50c43518053009e01446d38d351926335442383070479351e0818c6c9a5b040c62e4d2b8202040c62b4d29822a1d7a3e7c09701fe11943e74ce18c5a48a23dfc2112831143e364835d02fe0d2c0c0850f0f7e30c4305924104ca1a8c62386530dfa312c629871f0cfd328e31792289943110498f47bf843a144c364835d02fe0d2c0c087030dfa1bdc3df924104ca32846518c7b1ad634a4a1880530612351a650c21d18fe34aca1886a300a6013c6fc8d4b1a423282651c18102fe49041e0821d19464c646418d2d28621a8c0298d4e9947131c6708ca31ae1338638f8ce09947059c0b6830b1945338630583c102fe060433f86830bca46da3dfc5530ac2354c6c58d930f7e363a287c5130d920f2438186fd0dee338410e850e99c3154c2b08c2f1896314c62787bf8c124c64357871f29fe132a287c6c90dee1bf438185130052338428787c1233e49dc3518db31bea1efc6d78521195936be6d78daa9bfb37f4318862d1a9537f66fc86351a891efe3df862f0c6637e26fac05303c20a840424db38d92338435186f70dfa)))) (q (q (ReplayFast.packedGroup 6 0x32843e78de10c62191e9148d0483e313840db804d0a1e0804682835d06a6318464680850ec648e432381f11a4707cc14246479b3e351c4068d1c83e306dc3238079047207c4287804d0402318468284e1191a02143b092771a4636046299431236d36069688d049a4706dc03c823903e201c4287804d0402318468284e1191a02143b092770ec648e40088d2318e2326c66d943f286a1f3c4088d810bfa37846f493a11bc9323694c81b7000632342028ca198ee36ea646cd9f0816365c6ba8ca10f9531de20283ff1bde3602629cc8d267e349a627c4652509191e03c850f0402314c94c850f00f2043462744e18a1e06dc03c820106ba0d4c03a806f050a138494c82390c8e043c4cf8c4f852a2672323c079036e01d4270823906a601bc1ae8285009a000c1008d050d9237bc3238d3f1a2a318c6278d308c8f06dc02686471bc2349c63b8d89189f102ca18464798c24a640db804d0a1e4bfc3d08767010a53fc13d8a970c8e102c70244e186a606dc037835d00ea0a1403980791a0a138411d8d930d9208046279401193a1a8c64d5401a8421d848cf8cd3104a50046f04cd39a7e1a8c6a24c4f9a0a312caa9840b19a6313c0af8cb2a9ff326c2058c909b2701e40db807509c208ec039800329fe01e468295531b5e103466b94cd1b6e12fc6c9555399b6313c0af8cbca9ff0804026807527db01bc64b8d39284209d49f65421a6b63172270c1b706a601bc1ae8075050a143c03c820109c255c4629521ba4361c6a625c441247513861a981b700de0d7403a82850d923412100cd0503f24fcc100883f29fe37d40db807503f24fcc10094ff1bea06dc625883f00da01c41ae855b06a6158410e8d9f19b6326caa9942106120a2c6f085111bd209e427055539b3e11946f0954f8c6248a2a7fc21d041e348a100c2011845508632993f303f20d642b0883f189608741078d230c1a37d40db801300064a5c0ea82e906121ae2625c21d189537d60208df4a0e3011c43b4c27a0e2309c61f5071a0e234fc0fe8d22a0e3082c10b8d14984f30ac0ff8c269beb183413081d2840308046748067284207e40db90711be90806a10820119d9536e22492aea94f04140db549d806e0242838c26120e15086a109439800600dc0db48cb82fe0604465542f82fe06042f185e5003d5086a1081f92856019c325955aa85707e404844e189c22ddaa10d42103f218340e9826103f20d741a5949d01255086a0d810b036e019c0fc864b1999506e0fc8092a83309c48cf81e0a7e308bc9f853eda52a07726a9c60f1aa54f0e8d09272a6630d741a58181018a03240208266a65b00dc047531b82fe06040d68075003d4a1e2ff8035250e49ca98cc1fd01094c5e8cf81dca60b16740c952ed800603e296dc06d01f14b1e6e192ff1a7149a62be94a6a30f461c1d24d7d881610346be524180ea4fb26eec57d0e353336680820519d121de0bf9304907f080c10e8d3e8d9318bc968450f836e317407f81031912018c61141b78d9206dc67c8d2b199a0d741a583530a1e20fc13281c50386070433981ab046208b46df92c70bd60f0c1d5924d122224bc1918cec907f1b240db8cf91a5633340bf8353030237740d5860d0076088c11881d7003e0f0c41f9175249a24bc15388d6907f0f0c695817f030220fc9268876907f0d741a9810919120a148ba924d19d209d441f4ddd8d9206dc67c8d2b19e206dc67c86c91a5633340fc850f18ba10840178ce5049e50fc3ca876d10d63772916c0350bfe48b4a1f4dddaab232226e8c3ab1835143e36481b70a1e33e46958ccd011211da6cdcddd1ba20ff42038d9a9bbb35d46c084011af937466e88d9e8a1f05fc0c0850f119717542eb801e8a1f1b240db8cf91a5633341ae817f069606046ee801f0bc6232c118850e919706040bf8ddd003e178c3648681030205fc6ee801f078636fc36481b719f234ac666835d06960d4c132822324824b6c6ba8d3124d20a1c6c488cb04ee4bb4648524186ba0d4c92083c31b3e34fc1ae8353050e3784465827719364bb623288fea5b70f0c1ae835325b60a1c465957111ea0ff43e552db9b7e49a61ae83532483556414292d09bbb1b241ae834b035617942874d2b8c1600f46ee4ccda5b60d2c1ae81b724d200ec13292410c964bb462e8cf1049e2a7466693791a554bb601d8ce4a5b706dc934803b248208446725269812206da926cccd19e137461fd8dd0a483192c680522da40a0f3a8dbc6a318ed41c601d95669c0b31c41278d228c8f191c6334df599ca08346764d478aca156c2a9856118d2093c68f4d299a2a09d46464d218ca64c6a655cdbf246130be4f980b3136920ce1ae8353185d191e1278d1a8a1f099434041b786ba0d4c0c0817d0c8e37d461c8d971a8e38146e181b7050e34e407c8277021e325c23289ca836f191c61c8df51b2e01548388d4718da143c6dd835d02fe0d2c0c081ad236e34a41328fad1a4208a46ad8cab036e007c1e08d7907fe20ca0dbc055036e011c1ff8d789a433eb41278d97236e18ac2ad85611a420c1c184851119ae372c2708aa09a433eb4127834b06b2356c9768dc705e60b2c54c41b7849e0214a1a87630bfe48e46bc81b71a4134a6323850f1b7618ac702835d06a608940fb8d29051546de10782191f5a356ca02830722af32e40af8cd69c0b) (ReplayFast.packedGroup 6 0x325c43bc05303b204040428761104b467c96347cb800606dc30087ca9047000c0db80430c021f3c3e5c44925ea176434080bb0f951f3e6bc83ff1b2d1f2e22484768f3719f4060867e8d7317fc9f143e98c524bd2038c003246e014603c8d0500e201449928d01080a102c6d78d7d0a0635d41f48003007e32cc0af8d4e87d30f0c1008d0503024c6ca6d80cb1a62041c12582610c32324468d8823004e468440643598356010400f40519a0201c403c8d05030201441e183e9004200a401380252636140c1ac80cb10ee1ae21f4c05100e234143cd87cf0f960fa43e783c307c64c6c02188f88f9701c4028879b07861f2c98d80431b1d1f2e03880510f361f3c1008d050f9621dc3518dc28f9734c43e5805319220404412808490ef182c4134825aae221da3e7cd050a060804001804d00ea01bc957882501f637bc0428d31284e32423cdc05100e20804682835d06a606043e7879b000601340378285104a112436494db019603ec1258261010a4a1c6948876904b209469c479b8f9e01440388d050f360fa61f48d3900a6316a1f4c35d06a61b241f4828498b7186462d4825992e0404ab4882498b70804682835d06a61b24ab582848f371f3c03882010f9655c43cd804f10ee315e080808490ef1d848cf845b19a520760808c968f9f0144038807526f201d41e1931b008200fc03c835d06a61f2c1459241047a0c1c3518cc08f97033c3cdc6a30aca156c2a98561193e0fa46e14793826206f2270c05319d10d6668d8cb30c1a37d413081d705ce08ea028c0711a0a0d6402880210052009c2818181019609849928d1a80a30804682818100a21e4c07d80c529b6030c3e5824b04c21f242708fac8f2701441008d050f2601540428763241e1e6c3e5c42110391e6e1008055010a1d8c91c920f1a0a029c0c080cb04960984406879b1f5a37bc68d4793840234140c08d970892536c08380cb1926092c130804f1a3a02143c9880c80a334143298201000600fc3e78051084202f43e5920f103b326c28147cf808200fc0018201049602ec3e59239101a33923e5c7cb02fe05f43b187cd010a040467a861707d613543af815d190a057c64347cb830205f402a8053009e34d4649828301dd0146020803f0086029c10080c901f61f2c3b1808500aa014c0288cb51a6a33540b583071aad1f2e1008d0524721f2c6598d1b0be606f434082d10c12362a3e5d20f1a0a1e6c65a939b1b561824340479b8402015430b8085250a1d8493b879b07d513863a9880c86b301c41ac80fb1a0a15942ad85530ac204043518c9f1b86536c001875e86b301c427087cb014e0804682818100aa185c94280850ec61d84907923924ee0fac35187cf0f3636241ac844f101a206e12580ca8f37164c2f8879b079d1f3e2c980a7008601046c48d270be24ff43cdc41728151ae61308fac8a0711242278d7889c334140108029004e1a8c1acc1811b120d6469343e9820e1d7a1acc44f03e309840654071836e01c403681f119a608040db807100da07c468284e106b20fa42818023236d140e0db804d04021864287879a87d306dc026850f18e234fc6f080231a590d660db8003191a0d646508d9e86b310141ac41f189c206dc0018d0507d207c46468c7706b2367a0f8c0711a0a194c0db806b00da1384026850f0402140c0f88c691a6a335401180850ec2467c97341f18402143c0db804d09c201c4036806b1a0a194c28186b919c207c235cc201004602143b0919f24ee1ae4667928d08b51ae61008811261a1a246828dfd2451140e6cf8c711a7e336c0118623103602146f48761283253ca1f4cd050ca606dc038806b00da138410083e90a061ae46cf8d3f19b6206ca798de88d73138403883e9036e01ac02680030a1e080435c87a10ece1f440428747004600946348c5b18b221dc30b825b18dd1ae610084e100e20fa42818d050ca606dc035806d29e61ae469a92e719a91ae60db807100d601b41008d3919ae206c6e54503836e01b402682710a06367c69a86b908b5140e0db804d0a1e140c6388d3f0046188c9fa4503836e013428785028d7306dc026850f0f421d9c042802318b9140e6368d39004655a422d43e99b7610146cb41f198e2316c6318c7f080a206a038c4e103e201c46cf8c93040231a4682835926b61d848cf93291a6a553c3e543599b2e102c6258d7480e307c427081b7009a000c28782010f9e101430b8d4707d2008c04292850ec61d8490792770a0601c43518c9c80e301c4643868906b1140e0db80711a0a11941ac954f19bd0d66026801110220d6428181d91bfa34146bc8dc31b96194c40e8dc70dfe0c246ad450383b237f40018d051bde48a46c4435983b237f4682860d0006004c1ac85610be20f3c1e88421092e140c62b822103aa0ba418486b9267a37e2281cdfd1a0a1bfc2814c57a452359a1f4c617080a08046828c5728421d8c3b0920f24ee0fa41f5845d08c631b46f787472822319a6a3c1b7000634146a38747004637bc6364d47836e1014026850f040202143b0919f1a8e4c346474d47880a06dc026850f040202143b0919f06a60d741428201080a4ca434d8c46993717c41e747cf836e0134001850f040234146388c9b004632840428761233e1f3c66d80711a7e188c41147cf993631c40db84e100f2051403b8d050006)) (q (ReplayFast.packedGroup 6 0xd8c49582430bd5356e1c08d5a9b13308456d4d81833a463c03580f29afb0ab414e8ab09af3034c6bac59b032535c60e482689acf34449484d5b84ce355e16d83629a9f1d741d24d47871a064a6a2c7b70efa308269fc39f06c534e62ae84509a6b199ca804d318afa548a696d1b50afa47b4a91426d86ae09b2694c23f04cd349e107943490ef0ff443b4d25842250c268fc583299d347601a93ca9a370e4ca6a46478bfa191a087c10f1b75063e2cb818e9a2b1674a494ce986e247ca670c3812961337e01a93c899b700cc9e64cd780b24e623a6c3bf0e99121e1df8486857306a415c4c8f86ea323a63dc59d18f5311e1bc8c4699ab00d49fe4cd380c250da667c60121cd330e019939a998301949624cb5840a4ca2659c3c325b9204602f8810995b0e6c94d4caba14e1bc437c86f721492aa63068aa8903b183c40e4ca180924efa64fc37f2a053276118943c992f01249694c93872a46148be859d18f6064437281450a1532462b685ac991f15ecaa64c8d8af60e948e0954c990f15c4642c3710a5e16ac906954698ff48ec992826498f70e543994c7786f215f43be918b030e52b48d345758aea04bc1bc818698e3079c9644c6f8aee548a610c57b184131b62c785aa98d3204c2d54c678b1631962b885aa98c70d441a2826698c3165c0a5819098b716442d6925510261a248c292bd019e064a62cc5ab0eee1cca629c39d288d313e143828b01325292623c57d0311310e0568bbc828719ec0a14c21815a062226ec4dd0f4d2aa6020826103ad112e21c844b0acd23e6304933c90ef185c01485f10a5614849c783d090670e7c0ce445b80a6116a412d20f24724dd240ec0472761206e01e80908f9f00d42ff83d086b305fc0c083588f97182497c476f8e3e1d1e2df873a8c8f0b440de45cb8c1635c2281c00324611386983923088c301ac07c41f180c6529a0f4ccf119fa0fec67a40718bfe07a2010c071004201a4a1c8caa804b02fc33e40218042308c0128cf8821f365c1fe8d78804b50e40f880251a0a0d741a98d2b021e11840db806700c60a14270806319111386033924d19d22aa413a8087138d07c60128d0083d300d441940259a0a1804a6b8d050c0249ac100835d06a60a1c012807100c655c40f484e103e2143c1ae834b135e267c118826489c3143c1a583530496192c04382331ba107a6012800300e206040f4824b03e2030a0f4cd05004a000c0268071021e4c940f481f1810e192a0f4c2011a0a060406182611f5a35e402888250f21043e08594da80e300846114051806a17fc9394025804234140db8025006e1f2c61c40259a0a18046df86428043341402880711a0a01449258d05004200940f484e10a0607c413b810e8a0734d41ff8d311bde34e2270ccc31bde3492087cd05004200940f481f106ba0d4c143805100f213843e79325261e06dc2878503021e01ac8ab450382fa03d44e58c9708ca365a270cd05004200940f48def1841118607d94db0a1d07c66d383ff1b1237bc6e141e99a0a0fa402840259a0a01443008c351a0a0144010846103e237bc01282011aea13840db850f009a02143b0919f0a06156c01285530aca15846828051004211846f78d7509c231a40f8850f040206dc02680850ec648e46568d1f0ec2467c30081e91b4e4bfc6d98d3489c3080468281810892536c08380cb01f6324c130804f09c23472230c02508c233d2270c027010a1d8c9078181250e206c9fe446188c2008402882011a0a0f0c98d93270ede1d1c3af80fb09c233c41e1931b030205fc00f81ab0c8e00a40428763241e55ac2e583cf0842032c125928719c9191e3238d308e8f0f0c010931b0e8e014c0278c8e8e8f0d4c1e1802126360d74142876f285e11840288d05264e18a410086990e8d191e0c08d150c8e206c943476f88c2014468293270786008498d820106ba0d4c026806f050a1d1c31492d08e8f20746bc92c7005255a2323cd151a62009c62193fc88c30094010820108c206da281c06d1a6a4bfc9258da688c301340098d9726364fb2012c02100a205fc2308023004a140c3a38c6118b24c3ca028c6f18ca1dbc0a082ef0c8d1dbe028850308c2008c0128c590e8e4c3c6378c61280a319426386478e0231ea281c461004e3394682802108c200a40c082610a06032a0f8c027005206046f787471a3611240f8446180aa00841008d050302311c32384611bde1124a6d8107019603ec1258261010a1d8493b8c53250e324499f8d8888c3191c623805500420144100876f08c22074042876124ee325c99f8dc288c3341443b81ad014e05fc0c0817d00da4aac00f80fb0782015410080850ec249dc3b1920f1b8635e47d6861b27fa17fc94283eb082e1184a054877844a37d23b7c05506ba0d4c0be82870ede03d407d80850ec2467c47c476f992e21dc69c464780a2189432341e98c4a194c1ae835324de1dbc312865303d206da623cd0500a2492c02a82010a1e02143b0919f0c02313ca6b83e3188e55c4a1b4c4f80aa143c0428761233e06dc03688f99a0e4bfc6744833879e4814939481b8842206a411c61b11f100866828051004201c631592f48043208c0388d0500a208049258003036e010c6988d3507fe00846a288330c36323c47cc101189d208e0388d0500a2080441187cb2496076401080031066) (q (ReplayFast.packedGroup 6 0x31e0068003018d56262ce83950321561e1c186d50b0e1cba982c395260956161538be4ab07161422c855d09a1560601e8454aaff4abc3da4bf58a6214ac5fa557d86f64a92abdc53f09cd55e615982ab163155de34480cf051155d6304867eaae706bc0d68286a303465c1ca859d230155c60789548aadf47bc544556d8c1a19fa941c713250555ae30086452ad3176433f556782aa053c00f51dfa3be1deaab2c79b15d5556e15882ab154548fe2c2923eaab3001404655579c7238b40ff8e2aaaa7000c0794c158a563052aa7c77d2a455536a3184e2aa0712442b355018f1653fe2828176a9e70a4c5a0495b92b6257400f54e1a3b64efa957c59d072a4abaa6dcb4105262e12957d18522fa4abaa6bc39f062d0ae63d782b90b9934fe15d8d3e9b8f0bcc3068dc6a9ab216c39b4dab9b560d8aa67c3951af152c601c813aa7db4fb452754ad90b61e3c63054a7a2fa31ea9e5d3cb05e5529630691f6a9270ccc03e817aa35746ac8d3548d85662c641498b5c88a3161422853fd825e4ff2a45c33302f1511e51e93c915f5439e8b6885a8f37439c698443181562d0214cc55f0aa2132a104c2091c5e3eec1058fd68433086414982991545086655882a315f503b615980ed0432197421891c922e62f3c2bd80ad0f3607b4a238db38e86202a3cdcdb30f0110c607682190cf6197436a86bb22e60acc5ee9447179e14ac2bb81ed015a1e043bf87e10fea10c42a384aa84330e0410c81c11a521e6a8e0d1c107491e6e15991730f3552168b98742a8af1d0c9085321a8ae05ea6bec577264108666be80ed0e1e086432e8021252151261599448843335f411f821901da0e746ad544985622b22a23c12f17b950f62cc9484a84315dc1b59321825e061a10cd17301da1c3c07d8d7d28424c849488ced184608641988ac8a64308fc990943980c6019c1425421873a35f216fc35705be099aa05c33106662b226bed1731afa502a6adc70f0702356c133855305d21cba16dc38105b65082a1bc38103924f32a1ac00b003a04eaa13c3810da619dc39453ed8f7a2de29e5c34f075d4b8e372814525c507b6056818481db03b41ce81eca67f0de46104d2fa84e1e2a0f6c2b303da1e6e1508b5c842b0de48d741ed872e03b610a80ed05664cfc49b893903da08fc07d833703e64c84564873f27da4f2a10ad33f056603b449b893903da0aec0f981f503ce4f2ca1a8ac92582072c697821481db0acc99f81ed287207b411f91f101da0acc99f817d286e24e449b91f1047e0a1434a862d0f36372c15e814f063d03b6159933f03da03b4a1cd17f14d903b6159933f127224dc0f691f1047e0a14076878305760c5c3169434a5c30e542ce92e1232d50de38994369ca33a841088e50a86f194c6ad532187024cb49905435a7961c4438985ea8f3717642e783810f3550c61fe8e76a2ff0e548bf5321a642022aa17c2bb0629477e2cc91dea84f14140bc41ed85664cfc5ae829905664cfc564833703d94d6e1bc935aa50b0de4942542184b20d8aa08c19d00d6463a99fc3811e071cec1d84d2f870234ba707c6d905e5364e1ab826483db0acc1c080fb075624e449b8b5d267e50440e082bb03da07bc67082f11e0608f4301942114da364c0688e0f1912322c08191b706c63ab42f5803f0d5e4aa408e8318a8430aec67081c1047a180c1c082f105660eac49b893902fa54ec8db8be1249217ac29086af0dd2406a781c2b328220e0499f81ed07562d7407d822b284229b46c980d11e1a3c0c37c8d14a84307041c082bb05e2338415983ab2a762f8492485210e7e4072a08c3810756502ea058b5ca67f0e041d58b5d126e24e4a0881c1046a08dc15d8317062a33841788627267e019435786030072007c2f58181236d506601b808ca8230e041d5940b85322b229ccd3991cbd500629a91589a5f072c30182f2842b35cc6f682151a5d4ff61bc91af0f0a538210fc78f10b631ea104c21f0412081c71c421f9f8a087c71653ed80fa31529f1d015202e1a7c809417386f205cc8d7536980c64da29e4c391279147ce1bc91f2a79b00dc13253cb81f64a448d881810042143c00f865d01824cc23cdc1c904ce1e6c132517f847e0a148f880cf0d1245fc98253c98d1a363c8bfd17f232d4efe2ca8d1aa76701fc9d8c53102f54e86372939b828a0c7a9ccce5103fe3a829bacd7915bd4d6e8d791a71b5f049c6d7533f857a0474178532986ae0be2993c36d0e314c6e39f8fe0a5f34b0468952f58dca3452973c68d0d3640c296ec1c104d14b4e3a18fe0a59f0dac61052c78b32522a961cd4f10b94abe63d944903214a662a6855d08b14a1e0d88dc2a457465c9159304a50b15f438d9261a3da311a920c34f05e147ce8c5877d070215f463b8c470e360d5ca4651b78e26090c1b14d8f8b3a363a047c063011d46c60bf82bd2361455e2be837921ce061a6e5c0ed1b95439e8f691a6a14f463c04c8d80a14b1b6417b4e05803203c26fec38b071a293a6fcd545033937a620d8d809bcb0d5c1a4835d1b3d37461ab834905e5372e075801e9b8f0bcc17a804503a5239e47388e90bd52cb63348b2c9b870af400f4db38fc253b45eb4daf8d760be26d5c419083609226d3d0071f5a07fc7e04d9f92564ecc1b14d9780824b3a6c9d261258646f26c7c0d1032509b613682f89b17) (ReplayFast.packedGroup 6 0x175c70756278b220e343c3c5ad0f0e064ab12c20519a5588e297870aac4345f48c2922b847e0e749154141801e000c0a0557b9f4e510c7eb4dddaaf647e2359c3790efa462c6238ddd014e1acaa80c5210296540463051db9a36476c69a561f8af633a2b0ed1db0e3556962be95a523690bf61b182fd0509586e30091f6aab7184436d4c17aab6305c5dd555b8d8a556ab0cc32b06622e42aa9c0052aa5585e002800301e158562cc80d52bfd584e8be87baab9751e43854df98b4637e2acfc64b204d51261be83992b954d369a68219843251229a6d34d043252bcacf561183fe3a1ab07c62524e9363e1c98d8e8f1b1e34a5552f78b464bdaae6c39d2b99556e3618bb2a9ef1a2c59a545f836a3ee29a6c2192ab51ca6a2f94f70e511c5e3348716843307e410c41df834a4d340ef560d86da1c6ab05c5fd24e51ad631986b49bd3155c6f447178d8a1c5aaffc69329551c761b9871ca95b0e54a5694b8a5c70e740f383950b3a31c49718316abbf47dc32992b898171e0c9bb4b2d965a302c3358b40965b199c5964143870a050aad8c38d230e35e2ab8c017002255c2ad4c38506c54dd61b895de9b1309943298d458c1a19f2077c017002203ba60bc6c7182d1ace32e826888630dc409695a919d10b5e1bc95b0843308646a2823f01da10c455e83710d660b5c5148a891b121dec8c29374a88f475c3bd42d781da2af41b88219047e2a246c4832b025a0b5a544c3850cf6568c8e442d78e1e0e841c2823f02fa0d8c15b83710f021dfc3f087ab05ae0b4c35d81b32392099c1328adb0cba029c2bd94468d6710c457580ed157a0dc435995e315911ace10c95f91a8910c66a282192bfe1acc07696072c121a2452f8a6d06e20e3c21883a50f6a45f439a8599151158260f3839d22fd581e0f3839d23e1473e1c791ce980f02b460346b3843257fc35983850e8203ecb02c47b2021580e11f8c529b970e842ef85e50d2a55ca359c2191a8a08fc3598265038606acaff87431b951ace0be8d450742086411f96030e1e0d8c49595ff01da1d0c359867115520e840f38dcb23e200dc34a86250471580eaff873f1a8a0864b0283a103ce47c43c18dcb038603049bb8d289b9708fcb0183a1047e079c62982c123e236146e55605856624dab01c3a102fa344c1b15601802a001c06255ff9a8a57f410c51d7a30a45f491546b39a521ca490881c50d66475aafec37d2b9157e639d94aea7db0d9caf34d459a8a0a849f655ed872e479a6a2d5ed0e8657b410c80ed2bf20e140a195fd169e2d745b883711a8a579aafed5ed043257e407695fd053a2e42afec29d06e20e140a18bcf18421dec8be93bf2a762f82afcd5ed01da57e45a78b5d170a57ee1b595e2abf30a740768b910eb62f92a4cd5b723da52626a7c3791a9d57de19191c119d1353e42a885d235e353aafac1ab035a08daaf6d5ed2b3d57ce0e180c104d157c6346868b16f157be01b80c4abdb08641cd91e8abd70e6caf4c37d0761579e1c794f2ab9f1ed4ac2d17d29714d8e1dd9362851f46148be9305232e033c147557988f23b0a10cc2192af10a3e344828e88630c945364219aab610c4ac28218ab930e648f3558587320dfc8f355658af653b2a23d4ed15bd47668ec8182843308641559446875b0e5c19c83aca91b18a42f5421984325232a6dc39f2845475e2c386de84330864218837f0736479a218d5650862475cac294db2b6a2a528d6c1e723594d8e030936319a556d61ce81e7067256d43c7885b18f6465c37286892a3156d619c83950b3a4c140c880cf028a56d462951d78862572451e80ed16160de48eb838d2bbd475e21895c9147a03b4585956516320e5c19c91d72b9a573a8ebd5c915f610c451e80ed1616475c3c4925b166957262188d312b7a5722adac35718e110c621895b52b0b56145a054ffa9fe1dfaadac43101da56d45c882a7161556d61bc95b52bc70e3caefd1d70f6e53ce19283a4a35f0de48d74431aaca577c0768bbb06e210c41cd833929e62e140f3917b0dca304c096859903061dec8be95e2abcb0ce404a55dfaaca577c19c839b01da34c43bd917d2b5e0a4c5a781e722f61b945d685992bc71cc434482872bc30d241d5517b83ce0e6c8bd55df81da2c2c3adc57d0eb55776426916d2b715596ab28aa2a6eb0e549ba430d861a0a12aedc2c106c5576634487baabaf08fc8e882670082575630381d4aba700ec0ea55d1a55e573e42191beab9b46148be92af06ae48aaae5c23f23ca21543c4922aab9303b45858a5f1a620e543bd91851af22eb2ae3c785109e47e2ae2d1bf23b652e2ae1c6030c8a176c36d55c18c0e09a2adfc65d08a956f63c2884f237d56ee8eb8788a35f1df48c591af059a469aadcc57d19d1559657580ed157a1b14ab255b786e215dc0998186ab6b56bc58c51e586f215f43be918b23c948ae1ca922aab6700e409c55b1a67e47b469a55af8d8a1e6aad6c5cf0db556ae3be8186a78b01249e255a98efe1eac16955a78c061b6aad2c84d22da33a2045c007001e022aad1c26b04ce568602093deab3f0a841588ab0ab3b155c22940ed81da45ccabc559b808200fc178559987420eaaa53d4a70f69565e1c791eeab2b000c09d5593867e1ccaac8c3831b8e1cbaac7c04705e1563617a804505e54a5e6c29296ab170a2c143806d2555))))) (q (q (q (ReplayFast.packedGroup 6 0x15446f98da50d6a1bc481552818e26158c1b085590aa236646e486b525013716b7896f71b321a8c3528dc519463702b7bd6e92dea4d7c3ce920f2de217bcb7b840b263a125c29d85bf1a255bde3878d950b7e0ce439f542980920d7c1a69428a6bf5bc40fc805326bd5bd6388870f2de5429e8539634ade70ba4aad4c9785ce325a937c71306be0d54317942d24dd5bc6b74822f1a0550a6a148def04d55b766b4862f1bc65bc463982612db95bc61af834d014e09ac6258dbca5fb1c4437784d525f95ba6b7481d704755ba61aa835b2dd25bbe3038642addb31ec146c59d05195bae37492fda5fa4a82b74c627062d5236389871107865232b73c62904755b5e38786f12dae35b425e9628adcb5b646b947478e1e1d1cb6b56df880a102c6bb56d9869a0d54703c70f07561cf20ebc223045a075c1ad8355062935be6e686f91ab935366b986f91c0d075e0eb83f3045a075c1fc96df2db2075c11683f91ade5b7a0ebc223045a3534b6f81d72dc35b9c67b41d780765b84b72941324e213f425f81d6adcb33cc1fe8cf6adc30d541ad96e1062d5b566cc83fd1af5075e01d835f069a0d6c30983dd25e20bd40eb80bf04d619746958dcd0df25b52b6cd6d91abd5b86b7096e52dcf100467f56e59ab21c0c6ce56e199ee1c441fe86ef0c5a14e4b7096e38d463712b70c03b24e211cc91d8cf2adbf08c468156dd8d42377ab6dc71325455b5e37c86f71abd35361188223045a353468156258b9e1bba6b4c7130e2206ac1e086130bd535366a68d658e26359435192a31ad135961e187130ac61c441b085590aa206ac6b286b50bd618bc35186f91bf537c63518df09acb183430886a50dfe37ca6a6c7132dae1a6c1388d652c4a47d46a656258dfe1a94b128da51b5a1c0c6ce8db50ede3662b12d6250f421f4495084d50dfe1a9438186f925d640ac6ed8dcd1c0e1dbc7004d658e261c3c35287831aba35cc6b2873b0d3a19f26a6c6f91a9935be38186f71add5b6637c8ddaadaf1a8c6b486a50dfe37c46fb87031bae37143b78dfeadab35946958d5cada736846c183ff188117be2f885ef1b195b4631181fb19ae4684028569d86fe5a72b67c25124e55b36006841ead9716e427956c98c1e4632b63c30710655b16333921aad8719ac3348a02ad8318943188238ad7f555c10b820b1f4953563c794d4861b0d5c186483d871e15bc41e56bd8d1a4952b5dc3770cd2486ab5cc37d23c9589e0699626ad6f16841cd819c837f17fc0df55a185d25682b5ad6b52d6e3a0a3cfccd710d61db43cf56b7a18a102488356b5ad6a3a6c1ff90dcad6b0fec2018e74ad67018c04653538046080c9a95319804e4c62b58c05304060212950c6232541481601a9204ad5f0b2c86756ad90aa462c93456ab8b0a1162b54c57f09915a9e2cf8508837f06fc1e95595801e5652b52c0bf04d15a8e01a93fb240b48141e953cb86f64f2ab50c66b15495a7e29785ae9bf30e6c6fc569d8e721caa8c6c57f0a664632136c381038209b2b4dc57d0b4e482c8d355bf902a1df48c58c4724d2029cadf483d86da31b462c8815103e462c3ae93270dea0e92401c80310795a6631483f0ad2f19d4368872ead2b1694b49c74302855a462c585190b555a3e1b88186832b0e540ca568d8dd213aab45c39318b145ee19c917a83db15ec0f6487780aa21da6a5d42d1a95596e1b5965aa58f0e4c96346478062191aaa3c3712a8d5a261ae80210cba0d2c1355573804e3eb262dc39518b511a62cc8468a8971674a254c4faae6313a98bc057262d486e2b7921aa43301cc90c567d86d659f2b43c3931129494e2c792530b555a16179938b05e13cbe8418f1d04ee3cbab41c37503115a061a28318acb70dd4b2d567f801a000c065537d835a4df2b3ed1c1031159563029654acf712fc2285679897a0bd2b3bd1ed0cdd59d61c68c60ace74d2c25782f4a43b01cc90e5671801a000c0614f098c6e17aa367c6cf1e1159be10b81fd20f159b6803821d1c6958deb1b83daac9f4354735964f1d2559ae2ae854f099959a61c1872eaccf163ca715665869e0d14179566388563b0ab30c11f0275594e0d59652acbf0e3c92a565d8a72132ab2dc379163512e62158940857b123415e42bf857e12e2b2cc40b218d34fe0be8d3e991b0dd4646565798ee2052b2ac04307bd5936053836b03114356b2690d507fe43f2b29c1af04cd5946b268e6b2c9f0ff473c564d880a102c85d564b8cba008277ac251049e3bd2b24c6030c0e0bcab1bc0492c6d0b7e1c082deac8f22d415388beaa7b0e0ca9e872e98b3163c62c5039a072395c0fd8e48a073083c1019038ac8b261c6478990838f071c0255643ac8221b41488866ac830a9c14e88c8ac7f323c518539d817a007a15ec2bd273950ee306943aa55b566c06246cf820238d225cc6cf255912be25c84ae9b170e046c5563d8efa0622b1dc77d191d58e6877911b080a3a12a92c60b07b141fe01c82f881fb3c2476180fd1c6941562c895250321355e01d808e85c30b846ab41ffa0aa41fc0ff82171cad41fe724820b2071415682a8e9303fa41fab1bc3810086011c13656359d86040c71a563386ae0d2417c56318bb61252b17c06b00da50ba6e1c92b1b860d8ab16c069022558ae13c82751f91420e13c8275210558a62ed85cf0db1383e0d581b10bd2) (ReplayFast.packedGroup 6 0x378c12d86a101150a6612d86a50117017c14c8d771b4a075c35a8c372876092c6fa8c6b005e30cc6d080750116108464d87c50eda21ac64a81091aad1ad60eb8df518d600bc6198da100ea1c4c08186a31b52022c94784211a6e326c31ac7c32d610a6603a81d70e261c440d583c315520a646c18ddf1bea18346398ca30bd600bc6a086150c5e378c13b85ef189231022f7c2030206014c9fa42998e264a8c14c4361840a33aa14cc3c30e26158c1b085590aa206ac6f886a30c1a1ad46b28dfb2dea30f212dc05f1b322aa46de825b00be36645548dbd07861c4c2b183610ab215440d586110d6a5bd46b7425b9b921bc437e8dcd190236e20e9c03b0f06074a09fc71306be0d5434a869b0c620a12045c7130e1e351202fccfb00be144c14c874700be144cb7c805f0a26157c2a884c90e8e04fc03a81d710ee096c568849f094231340458cc484b71e8c3a3413f9866096c6c1805f0a2601d42a8870f0abe0a642648de72a261c0424f86f31732358c6f582e7027d096e12d805f0a260f8c38885590abe1bf437b8299189a380410588311a91096e02f8513053230cc681805f0a26157c2a884c900ea185c2f786351b1a1f4c12d8ce30f460c1c1028d488f4718d43d1805e8fa701d43e6920f19b6331404587a38e0635b2045c1d71aaa0b9c045860d192e513231ac6fd00bf017c31a87470f461bfc6af47a38e8e18d402f87a300be32923d1c6ff1ae51d1e6198d028c6b33240f2cc251a25017e65d96f500be3094701405f8e8e343c65d8c3300ea1c4c3888c2518aa04fc30b86350dde135427e830900be01840f292a10d2e1f4c13887a280bf34cc6578cd11986017c9c746359976309431a8d510c5a32ec03a8c33184a315409f81e599765bd46128cbf00c201d40f2935518f21f3265fcc790f3907960308cbb0c2e309465f81e498f3483c63c4cbf8d1e37fa09fcd83197e330c3e0919f24ee336430a86350c5a35046f18061027e42da66cc7110dde135418492a11a813156619807503ae3554173944d0b9e18341848cd918aa31046a0820325f9336664b809298ab31546a8820b25f932ee3a38c3307c601d40eb87110ab2157c6e98d7f1bb6185cb7a8dd919b232ec6aa85cf256a1bba66cc3e30e22157c2ac88311a7a018466187c1233e49dc85b92a109aa4bac6eb813f8d260792045c03b05ce022c09f4cc99bb20a6630882988e8f337466487470de2309468547478e8e3372664cc331bda1b9466c96f51a9931e67018d9518f233226aac0452805342eb7a8dd899bb30cc6e98c251bd91d1e37287471a9933666f686f11c05326610393128533075c388870f283e0a6264bc35f069a52f214cc2990db131f6389870f0cf931466128db480eb01d4619c1d70c9530962df870f0e7501d603a8d0284f75b7c61b83fd186501d603a827b19ee1014612427b80ea325c13d96d518f909ee13d8c9703ae01d43098d6900c6019c0328d9906aa0d7c142869b2dc633641aa835f050a34ec2ac83550342326434d835506b633746288de299bb09d42ac855f08ca29240a58b771b7a4cec2884c9780ea075c1af834d0126042c67b8c7d07fa33cc6508d2b04d531f613d806700ca004c1aa87130e220d6c0d58d030c0e17ac628c627063d307e0d2936280eb01d460f81d7189300ec034809080eb01d45548c491b062aa40eb96dd1941312603a840d03ae31246508d6918a21be437896d72dea50a46e44c518ab20f0c0d585510e26158c1b086130d6a075c65094291b9931263888d7f189231f46c84c498df21bc46aa96f51b1930f63788df6983f01d46198c3b03ae1736a148ca080eb0f0c389856306c215641aa855106b606ac03a8ca30d6a1734039831e8b9b325c20581ab00ea328c203827b0e260f0c2ac85510ac60d8435a8c3d06aa0d6c1f9831e84f7075ca324075992e101c20586110c1a173c2f883b905f64f6c026807500d230b461e8c45189a307c30c926f1892194413d85cd190231422e6c1a50d5217343d1c7a303c9325e6818aa98356181ca4641d783ae2aa411082250356328c3088d03192e342a0ebc1d719ed328e389871107863c220ebcca303ae2aa411096d918a9331ea0984bf2cf132961a683550b7e0eac9604ca3955208941108ca51ac60f8c38885590abe331c6f386f51bd6328c41884fd02ca3372663caa9044a08846b187110e1e556c177816b197d329655482212dca37145548221194a5b647014ca595523754177816b02ca329418986f9198d3756388870f2ab537165548221192d328e3889350992f1bfcb724c818e2231f2554caa919d531e61fe8cc29553075cb748aa918f2315263ec63309f21bba63cc70f06721cf2554d6e92dea5bc49af8c97080a1a943d0876700a64d4c389870f15521bc463e8dc51be52aa6b78935f03f2325c20280532dd21a8c35287a10ece4d4c6518c810c5a0cdc6f88aa918f13206389870f205632046e2c2612ad9328e389869525fa37ea64bd35f0f3a483cb7896e90e221c3c6e28c9719465bcc30983c103564a0264bcc9719475bd42f796f90052102c1e886a30d4a14ac6eb8d9d19463752b7ccd8d0dfa35fab7bc5f108164c7264bc7110e1e5bcc625861306be0d342a8855f2826209c266826b192d3716b7896e903565bd46e283c10092184c9408def0d4a1c4c2b183610ab2)) (q (ReplayFast.packedGroup 6 0x7a60008972834b0e848c740a98b025502000c3c307820004054866d076e069443c81e8876f0f0c67b83fd12a2340a0d2c1a5078a0f1c16683b70b6a16ec2b343b78786254455442cd878a0f1c2db85bd0acd069633683c320060fec43c901c815300041e183c112a20b347f18fe51fd210142008e31093a02a42d788150efa085401583c107863f8c1db80130016023404881091e0a016c04b876d116e06940d186988153127416683c107863f8c00089511fd210147188fe5076e004c00588610cc202a40848f0500b6025c048876d0f8a3d0401588b68f8b002c009800107820b341e18fe312a23fa42028e3108023f9c3308091124612740539435098223d23b6c7a10f2e32d43df86999f7a088c7d44661859a0f041628661025a3d02330c01d001604e224ec2cd07820f0c7f1800112a23fa42028e311fca004c0058ebf02160232166c00112a2004c33083ff07f60ff48038e3918663f5c24e80a70216311c269877d0f0a3d1c40a884f0b5e469c16680a8893b000433083fd12a20ffc71c80130016023400089510cc20ff476387150bc6175424e824b04a619fc80f449d800219841fe895107fe38e480381091e1a1c547638c83005e0fec2f185dd0baa179c435876d0f8a127440a882d0b5e239c4b6846520421a9c34c865d0bee4f641e99499124512768c5849d234e17ec1e94c838bc61754210842b0cfa407a619c01300160234048810b021208b41138ec71e1a3ec47e2824f2da1198600089510786004c0058ff51ff2102c2f88e330cc23f440468091021604240fc822d044e3b047838fab1f7e32d48d093e48cc300041e189511ff2101c7fb8cf70782493438a85d5078a179c61986d9095e1be480084f50cc130ce1e1895118663fe2640d1a127f530f60978f4492a317742ea86429283102ca1848f58bc617742ea801d0026002c2f3801911ea256c4a0884d22da0854647812711ce252e1c081c1265246f24a0c5e30bba17542f392690cde197496e88e691eb0f141e083c70b0a134422c81270cba12e625c821491830aec1c094d8913b59dc6474343834e06a41a147b38afa1ecc9344879992a33e467d85232021217e1d0819c900b0dec3a6c2bb066a31da355c0ad28dd19b63368c73078216dc2de8cf319e246e2336c3c11fc919862ee85e70ddd148e2dd85b52371128e3bf87f5095110961bd83b082370e3c1d240a9910e03b4491400181522544000857d084a251c08d84a3102a325c2d644b9a3da49a208dc00107823f9c29188150efa462c08d8c4724d2161425c4523815216bc4a844258152254400083c1084a3f9c24e88150b5d12763be918b042a12948d344258152148c4a840a9800202a44a386c3000202a44a387150baa179c1e091a7109a45b410a86d9187a4062054c3c1078e15fc05484cb03b71aec093915681530f041e396a880030de400583c10032144c6408941000202a443c80c5015a30843be8785102a213c633926912a2076c2df85bb0b6a557c62f91b883b7320c6578ef881530004054894709aa1c542ee85d50bce1b6437786c30dd240ca054c0a9000215fc08d8855295a4efc44e946d11e9046e1e083c70efa462c10a91a7024e1aec26840a9800201ee26a85388003144c64089411946217c2be83b7003a004c00583c10032252c65289510b5620543be918b042a311c64791a724d2049c01580a7084a02a446b86bb0cba10ac33686610f4e1274355811b0e9a20140008ce9122209b49ec88c126fa024403d81db1ca5328e65b894b194a328a65bc5931285329629993fd128d32562df8d11195d320664a8c81194a22740be8caf194532962cd8942990332042c08ca392a2325e2c68942992b15f464b8c95194a32bc4a885ab2d36328c40a85850efa251c2528214995f16fc2d985b91a2646e2652c553194625442df8d10994715f41e083c70b565a6c40a86bb0efa085409384a509a2251a64acc95192f15f41e08c810b022544adf85aa992b32544a885bf18e532561e085af2d36205435d877d231608546239269024e029c32e95830d86251a640c3c5078255042298c798cba029c9424c7387823fca251d18b0efa0f048d382150d76049c25184cf128d31ae25283d28c6b17c4205863526390c0e181937098ab173c2ec868098a304bc55c4c4d86ee19a42b7871a98831db43e283d289b313647c384db2001136626c84d71f2130f625184a11fdd30de26594c50999075e2fc81d698671bfc7ff4ad1a47602fc6504aa9a00a401c2008ff4906315fc2e047d3812a0eac3e1c37f0e751e8e108820d1fad1d1e106909a8d6b194c95c867c8b9b18fc31e8ad486b700d41e8425b8b065a720ebc251041a49ca02fc25b06b636e402f8d6903ae4f1435a8d5d05d2372437e86f30b991ad637d87030b9b37343138dbc86b7075c2e6805e85331a742e1425b83ae017c9e2834d06b6331c02f81d7194250a412d864b1b79096e12d81d700be3284a148dcd278a0ba43788dc884b7017c6b4862d0c4e075c65094292dc636f2045c379238649a203ac52f1079017e14c825b0116017c03a81d70d6a35dc6d083b90bee181c3a394052dea32dc6d68cc30f82191430a86250c4e18ac6d48db11a6e194435481a50e911d1e02f8d5918a236743a386270df636c23a3c05f01161c4c35086951b511ad655482992db6) (q (ReplayFast.packedGroup 6 0x16bc28984448bc715c42f185d50cfe000447689610efa337640a969e92c3323cb418961014e0f12641c68b0f75235e05488d719ba251a46bc0a90ad215c42c7852f0b5220543be8cdd11ae31861ba8d7c92870cd49fc4927872a318210bd39903fa085c84248db8dd2454a3b8d54f102908363b8820d042207ec8304755a0421a8480f471b87363614074828b27220a241a4830707551a1629785aa8bcf1a8c89845238d42447a13dc3930d260354a1e410f8eaa1c6a054c5e30baa0b342f387390b7616d42df810f0cfe02a446d8d051b8246e2087c10f06fa0b342f385bf0b6a16ec39c85230cba00848dc8013001602342ee85d507860f04321827b1905148e6b780a92662193c8dc410f86fa0b342f385b50b761ce42f185d51ade02fc33e864f0a4605f41a9810f0755193e1af8d44821f179c1d387390bc6175416685bb0b6a35bc05f867d0b7e36141e183c10d0a34dc8f885230c9e043c6414685859a179c2df80130016006407c8113067202422f3c9430b02160c2bf85d50bce1b64166854b1302178c2ea868511b6249c8b24943928632561cb950892870b3464a85dd0bce17142cf86ef128521fe346868b11fd119623288a311fe034443f4d778b4220ca6b9c80929d535be00981b723720d341af805f04c90a061be82809adb03a4a6d4d69a32e5a1c39a44dd89ba119a4bac37b12e935962c78c869ac7163c3984d5f996e551a6a8ce751aa23a0a6aec0cf2301069607481a49ab358748cb4d5786920c1c1424d5187fa3a8246dc8db11da19ac4b043c5878a0f04b5547658eca00826a6cfe52cc640226a4d63d1029351602f82669a830e5492949138bc61754340958712250a064b68281270509ee13d96d29a7b0dd412981889a6f017c1af834d04cd11161668569088a325a699c36d1a69342e2b8893899f7052c7c44951878225447f9490d80022432679c4051cd133c66be812f2641338e1f2846699bb14ec222472d8e5a0e9266dd63b1029336664289108e8f08443a349139226323c46748f1aa8e23c24c1d487102925762c68591114524e62d4920d2a8d248e2c284d0920f04b40bb47e38fc61c32474c41728b1239e02f93c6918b061c3be87b7023522deadb94bb095522b6294808302f5221e1948fa68f570f2c7f245698f5624e4000898306d622dc1e283c10662221c3db877d030e060c2b4857b014e257422c867b055223a2443c5e30bba17542f3829f074a55844838389115a0acc15782a9110e231447380e903ce49fa3d5c9230f56241c19c829b1189248e2ee85e30f56241c8b98923116e007400586970d1a04e41958f5c8f571754005917319b20754462892306e222dc66d89830afa1b148df8849109a1eac8b69505031623a4053927c99b7248c46283290baa002c0ea85dd0e1e0dfc322863f19b64e0c82081b511d1336e31f88b7003a002c152813911d23d4c65e823f03f60c0c7ac4cd987320ce43e94cd186760252657c38f195d25d619a93ba916f22dc0968922916f049c4ba8cc7116d24f61bd893c99930e0c17a4cc787820f1c36a858709a133161ff8e38995f0d9cae795e699470f141e0867b017e480a639c3c1078e25ce2c384ca924f328c4938c72927b0aec19a82f4924f144c2bf85870b0a15442a983c5269600044c18caf0b5e204c40a881f230a1df43ae9547124e24f4948890c927b0e040008cc5127a57ac459925b12e533161b5838b074a0c84a684cbf85760cd41cb8314995f00044b08cbb11d931ce6578c73094a251c4a8c3c3200625441fe90269977323c65bd20d0b5d32be00e800b02763d424bac12f12e932961c992529947344c68891b890df52ac90b877a90c7218c43f925b10dd26061cb95e88eef1ddc2d3494380022604374900e859b11142f185dd19461c3c4a186950d1632948188d070599329622289430d16178c2ee86952015328e2228c8291b7199c33488da990700044aa4c7d8736508a2e4c37d0b9130ce224868092db0e6493f48f580263812222c44512da100447a85dd0baa0f043218fe892db0f0447a83c31fc523d622283fb080e0f0c4a88ff8916f00044c1486b8bf25b3a3b6c37f06f6569a222c86b078211144a8876c888b2544222486184a201423e2c2512da111161e0886b0f8a11148a08d850d42450a24ec28301e5111624e865d004211140858449116d1116222896d0bc617744a88695228511164b6886b10c207e424e83c10d1211140849013046208ac14488f51e4e3abc78b8f1d287e018476b48f58d12119484188fe888b0f1447a8445078e19740108c7d0ace30cc23d4c7d8bc61754387834d06be017c132867e98673b1400c80130b4203c44358f0b01fe119443f496d90d60ff41e08fe691eb23d432e8021116f175463e88b691eb21ac430849d078223d47f38faf07fa08c480948f590d60f043e2849d0bc61754340810910c2092c43583c120263f9c785822b2da23f0a45bc47d059a528a435c3c31fed21861e18ff70bba175432483c1105b404c3e2c3fd1fcd1db686383fd223512761e083c3093a254434cd0d50806103420490bc8cdb0fec2008e6c837f00d40df449d87820f0c2ee85d5093a59443218e92893b17542ee83c30cda0fec24e466d8baa17741e08e6b0786399c20086431cd919862038e7a893b101c3218e7a876f3f9c7fb83ff1c6d) (ReplayFast.packedGroup 6 0x1c3c466838318a20bcc38f8d10991717942eb83ab06fe19fa644c0ab064206b40d88c89111e54ec1cf936f062d322605588c901f6063406880ef1b823224645800900360e5c495837b027223340968efe9b8702ac1908009003606c40d58dc1065623341bd82f105e6049c35d813b22ae561c4754dc18662234a6dec253049e3eca6dcc925064624ea6dac9250d8e25da6d8c6c3122d36b60fc833c9b53079c9224da5ad8626dc33389c09a930cfc6a44c2d851630b41424da1ad72205247cc0ed13f121fe3368e668c9f0aec43f871100be193c47c82f2818b003400180c49b3f0e6ca844d9da30e06426ccc57b015a59f26cac69d24660f948824d919fbe3f5437b8fd69b1b168467b4d8b87424a6a437c86f184136160a5851b20a9360e1d080e9033112ae36384aa9aff146c6334d7b871e35be1988d03a97245bc0054ce7ad6e0d6c65645dd847e488414291d10bba0992462c36b1189114e02f864f19ce114c1088d029ad30dac1988d61a38235f26a2c38f18b122de2bb8133116d34ee01381fd00a64f0c0f14d2384b2097c1b14d0784064bfa3c9c02f07a11276036849c86b7026401f8000806300c490792390f260d6a62bc04f18ad33fe03792328ad715ac2d5426f8b3e09ba67bc58108e6171267ac60f0e5d195632a8ceb813a107a000c001232133660008df8998f00046c54ca3800254f264bc001250d31ce0008dc298db0004ab34c518002367a627c0011bc930ee0008c4e86b300041ac4c2d80024cf247cc00111f13096000954492c30004a69495d80024aa22f5c0010bd5007e000801e92ab48c42ec841e92a31cec9a6408f8212023a4a3c9471c660fec71849478812100c7f1410f8ade163c08749438222023249ccaed160a036c517492f807a0f6a412c11d00722092488c9110cd2199c5814911974e19ac58646b5846a192a229c7130e1e180433e407186aa344c038834d1c0d01c603889111a050d86029931880e301c4b6d86a31a1101c61b08d1300e23094b70436188a61ad467b8ceb08a60d84b7546b586c2343c6758cf725fa1a8c3168d0888a7344c0388309184a343c37b8cfe827f089c04840718e261c3c038813f08a624ba304c3370db91546a16811288a7182c33f413f80be0d7c1a68265264a193a038c9111a0624bc02f8fad04225b8c6bd805f1f5a1c4c387813f1876102c038824b0d06577caba842104e2372466a87c1233e116c22940718816017c7d680350e261c3c038880d08421e4435a867d233e09c4304845b1b92114e3788938827f04fc02f835f0ac60d342a8870f08a6358209fc943027e00dc9f3494380c604fa497cdc10d4a24ba49ccdcd061234ea497c9111b79245636381bc922707ec1078c2c9223344c38794450e792436345868d16ed23fe346868b16c523c6085941891bf00e493848bbaa2652845cf48b3891214cc26448a3825e061244fc00104d6099c04c9222912b08fc629839d06c631c4010806b0cba1754133487f80020e7411f82bb252246c40c096892b36007cb178d2290f30d5c1a482f08feb000405c939c8fbf3e14717815f1e7d1c6e19583311569178e0968c508bbb0004306933c8bab00041ac81b6879b00a41e680848b53001c97445698ad238e41018fc48ad308741028e2c88cb0aec95744458fea1f7a1e1c0ad2af10f06297833101e315c407842cd81d20e8491041e986ce53ca08dc3a128d10006000856910f20b32000c5a5023600043a18950823700044978c970a5e046c2b8836b190e16ac48888150efa45a46be8127198e251a08dc001125e16942ee85d50c8636143a289552062409c1b6869f243503c663680a9903e1d74005c36b0235000622280a90ad203c44ae85ad102645f41e0800b000222cc68d8c5b1219002e22280a90ad203c44ae85ad1026485c8be800b0782361465181e9113e346c44a92bd019e531c45141e9888a02a42b480f112ba16b440981e9088a02a42b48c5b078107a68be887f1ad103c605485690b1e0e6c1e0837d075615c42d68813102a45f43be8d1b01e20cec46f88f081e3002c05485690b1e15c42d6881322fa346c6c285dd0baa191438d88ff11761a2c31f902080331cecaf540138ae2233a005c3c11b0a0f0c009801903d203c400592bd191233d42328d0683d305f4005c00b03d21c3c2d480a90ad2163c1e0852f0ae224e4b458915252223fa2d4c0a90ad215c405485690b1e16a20f4c0a90ad2163c005857103d216a629785a9102645f48e9400b801602a42b4895d0ae214bc2f185aa91db0e5c4a1400b91da002c372839b1226007619a924480170e6c1e0837d003a004c005801923ce4df2489c0a90ad25a7c409881522fa1df447888f58b1e346a476c3c106fa02a46c28399047e218c476817d07620eac39d870f060523b66c283c111ea4af246fc39923d20f0246bc76506c5233e1c996bc90c70e648f845e3902646148be83c11b0a004c00c80f1257a218c2f188a31b1e23fa2f1d4cf258e2252222c0a90ae215a21e3c58f0b590f0646b80a90ad2178c2b88445102620548be877d0782551c4678cc7024e237c0c383c5867e47ba1e0c0a90ad215c446b85e3088a20543be858707820f1c1ba9683030e029c09384d1198e163c47683c519b21c7c4a848ed8bc615c41ba8187024e31cc2898d5f1225111605485690b5a)))) (q (q (ReplayFast.packedGroup 6 0x33c44788dd071a55842cd918884f30cdc466871d11a6374c47b88c907160e943da918522fa32bc472953b111e4c1413c919691ef0cc438e88d2804b17942eb81af03560994012965291c300b45a5927291270e7c1a2839d0bca177c34a81ad0022005c07c88930db758ac36d4893914a06bc0d588fb11c2224c8cb8dc110aa25bc13296530fba23dc053865d2ac923ae2bd967c91c31a2c47d48af83f6084484248a58e1e0e5c62e871c8db73c0413b8f108c930acc15088f28bd30dc461042a3ac8e0ab415188d289831254a2d42f1895a4a4a172c90f05c6247c03a892485c7002400d864905c614cc09d82e5122e14cc6d885d70bd21b647a642e585ca19241718533114a175c2f486d90036002409d81b10356238417c42e58c920b8c29988a506420e3c17242e385c60bc426086db0746251c1a2897c914b175c004801b0bd206ac09d90a48db70bc432485d70012006c2f486da89830bc432485d70012006c2f484c10db71b6c09c918d1b6236ba260c2f105c637ea178c2e30c9206c40d5838f066213044528e0f05e215fc2448127115e0dac0d781ab074a1edc3be8da9030522be1c7859f06d623ac1d28c8d0f6a1edc4af877d030602ac44484731bfd229632482e3066213041c7836b035a06c41a283a50f6a50bc18b917d02b21b9463d88ae8983175c004801b0bd21b6c09c8925231a04b46d88f5e85c70c8432485d70012006c2f482e319dd0b966b0897685c70e3c32484c106d60c841d287b512c61b942cf88a50912324c457891b05c60b948c648a586d60e943da91851ac2175c0d68009003617a40d881ab02761b6445282f92b120d149cd4963aa761922260c64909820e3c190836b074a37943db86bb0efa462c10a8127231a51f41b583a50f6a45f44b1859929c513061c784c09baf1aec6eb44c186420dac26083a491c30e0417182e5231a0aa49fe88e099df1b6c09c918d19de245c4bb8577118937fe9598c93115d37ee1c0894699df33bc6d7c91722ad36a605382649a070cdc6d4497d835a06bc6e09563050d23be23988ee928f06c40d581db85e6076c178491b871e0dac0d881ab0afa37946d788c4918716840ce46498bd2177c37781ad0c920c844a3831a8c930e3c3248d0312f919261c785e90bbe1bbc1b585d7035a00240d881ab0afa37ec6f288c50d761b14093891b05ee0be419b834511860c7c18e86490e4937ee1c78d029bf31cf4a354df78f6a37ce8c2917d1bc537c6418857f28e137b66de8ec91bd7094c1288eb89a3b093c68e4de78ade4c9a6f2d1ab074935861b58d609bc74c14abb91969bb716442978dd98ade16aa6ebc127231937560d681af074232226e9c36706d223326e6c0ab0305370e292856a922f04bc09689169b83370446482a911e5370614a829f11a51c761cb871c991709e413b8f1e91af12b4226471d80e21c740d781b106fe0d8c2a980210cba1cbc2ef91a50e3a06bc0d8837f11ad1c7638e8c8b1b860dec6e686691b81370e645871d035e06c41b181ab19cb09446724c8ba2e6175c2f486db1b86322c6e6c009003604e26e0c1ab1b8224926e4d5552be9371612982511db137060968db584a23cea645cc8b1e9936c66da8cef8d8a36c2644c0e905091c76010871d1255317e821824f1dc51c7638e88bd83f2177c2eb81ad0356191493a471d86f6002400d871d119a22d495388bc8e3b0dec004801b0e3a4a9c62f9285117a249262fc5e50bae06ac62f48bd8bca175c096867f1e911c761bd8365117a231c2be8c890f0a213c362871c9913231c2be85e50bae06ac0c48c5f8cfe36f262ec1af03620df4b29964b06c525be33d83852ca5251e0d68011003606c4a6b815c876f251c1db48ef8b024e32392d6bf2aae3f140fe8fb089830e3c3da917d23de25ba176ce211ed20ffc7b1429386e257da077c0fb0bca175c00481b10356005c3928cef01de1aec14982f307060dec0618eb91d7a19fc76482511b810a4e67782ed098206c40d68317119a0a4ca9d936e85270a4c07d957085270a4c47744c185da03bc35d8cef03560e5cb32890f054e2332176c0ef19de1c9407d80090356005c0618eb905963af2077c72505da0e5c1cf839d01f603bc0d68009002e030c75d8dc51d590bb66e48cef191207e439280fb0bae06b400481af0bd206c40d58017062e0c540618c5f1d723aec62e8ebd26ba0bb426084bd1d6a3afc35c8791233e4c341fc8ec085db1c9407d8009002e37240618c5d035e317c67781b1035a0c541b18ebd1d8a0bb40b78eb485db0bb436e4dc98e4a03ec004801701863b2a6e2d64304ea23ca677c0fb0012005c3928c89066e0ce40618cee9b87233436288ea99df002400d81391d6a322c09682a7121d322e09688cc9913322415888b499131c940d781b10546322462f8c5d054e22fc1cb836306fe0dec45e88c70bae17a436d86c51d95322607d8009002e030a392c0ab056203ec45a8725066e0ce446688d3191233bc645957099df0ac445a8725067259044694c8baa7632bc4724c8981f60e74b2147258e4a0a844644725835632247d3802d035a3eec6768cef056222d42f285df0bae17a40d8839d18e2314418b8c8b0f3a48e40dd92731fb217f47ee87250cfd322e98683f91fa132262f285df0bae17a40d881ab064202ac6e18c89073a322c469867f064a) (q (ReplayFast.packedGroup 6 0x400401381e11fe20214812862900a6102480d83f727ee3e4478981bb02063b32029c085204a07847f885ff004e014c016900105c23b340dd81e3a7ee3c4a042c1e11fe200b480086a5010a1a8c81582710d9240ba0f0c053005a40040fd81e1204a078c97f8cb5205e50b478941e3804e1e7491c87bf10d63b34992902a83c300b49a19000837709d4016900103f606ec435902b010a0784812408580a607ec205845b233e02120f0c02d07d240020ddc27500a6343468787910f2e467c3b392ff03c2315c81786150812406c807891707e213ccb65844708e9040e13a81fb287e4c5c3c8402d83f601842148103005a39041ff8403201e3fc480d940d1d9a1dac81792ff0d421e7481592390b96501c819402d8852188c03081fb03763fc401a85ff201e00b49728fdf03c61e7491c93e510d601449fd8ecd2056092c819844918aa46920f1c1e119ae4f841388f131f22018c9b392708377403c214860500c207ec695940d20563b340dd8791233e4bfc935902e820710a4311806103f606cc0818e41201e00b40f18ff11a56503481582691d9a37ac0dd89b50f22467c15081e083c710a40818e41201e00b40fd894703c64b947ef41038852188c0308027201e1ae476682e1020617bc2fc892504e240ac690902e8d73009c21481fb281a3fc42ff86b90ec21e443e08c5724e63354789824b0842247a35cc62300c2467c97f81e1251a40ba214c061204a17cc41284291c820b8435c900e8853409441286a303f6403c40687bf0f221e5c352919f24ee1f1c8158cb5216e4a8469585931fe248b43e78429084652ac24087ee904b409431181fb080a0ff4720900f1fe200b4406803d011a1efc03187911e26467c66b480da04a3b3435c840507fa39047f8802d006e110c062808c8d733b34311806103f61ae47209425010b009c2f987610f22021415592728d7317cc0fd86b90f221f04352902b206a34ac7f8803500a21f3c0de824b092e1b1c97d90328d73467c9958cb51e2500b631181fb021604247668f13049e00b466b879f2da21e742108ff124724e54406902483c7078c7a786b927a21e443cb901b24ee1f1c95087cf09aa125c29b41e38c460184412879d03c5251e972894689b3143426c8ad2928f076418d492586c24a54444491f820e0322381c7032035246e3818fde922f027421b925692130cac362945d05c910fe21f8433095a159a3a3c2e927bd193e01d93ea858705fc4b0968883e70e74aa4823f050a07cc3a392210c9e0b0c344890318a62424b44836306fa245ca3694db12362b2c6bd8ae8923715f448d8ab5157a2aec1c7851b24a5246e2be95fb19d22b24563920d1afd245e1ce9549047e0a140f982c30e8e2424b44836306ca4884327890318a6245c48d8a2b2bc6286a48dc39d2a9208fc14281f305861d1c484968906c60d94910864f0d12240c629891b25c24abc2be877b0f6a061c0b0800a92372afcabf93ec922f0e74aa4823f050a07cc161874712125a241b1837d2442193c4818c53143a2b2cae88ab4921308fc629839d2a92240c9108689050a07cc3a380a7017e0b0c4b0817f06c60d941be890904ba311c359877b10aa245c2cc95cd0b1e288ca368ade922f0e74ae687310e6a1b941c78319029e2872484cacb15ba2b842bd8189071e477a3a3c39d047e0a1491087110e261e0c94b45dd8e8e3eb2161c39d068e0b0416189610bb9240e1ce823f050a07cc3878385120625840bf95da92070e14387839d047e5a2492385dc8c9f0e0432748fb8ae206c61c685910a5e16ac82a88150efa23ec1b581b091f705848b448f78b2a5a32475cce50041239602f8d22914715dc45148c98b1e5392459c03318d519b6201866c861b0d3c186488f80a64d4a444c0531a0d09be299826e90db0df49d3401d872e0072433c57f11651cb62c49696832b16740ca427986a209e238bc06f1a95195621e86548c93017c68b446980be30a217ec39d05f90e2e28e846886bf5494b1b42e586de1c5a16dc05f05b50b860168d26858f017c170427986be313a131c48d099506c639685aa802f0e1433d949a802309e40d781b1002e00441be96530cba00841318893052d09ce6458f3504ea4222131c2631212219c150888884c706bc0d5802586fa099405396530cba4a12008c01704f206bc0d580252ca609a48b88365070a029c1728011111e24ea008c2e5014e0b8c131829d0716192405f80111b72029c0d681ab188e1dec3c2884f234e0b1c16587af04e63e92324c8890afa0c94b3e4263911e2422012c01704f21974131864911260092324c65d004206bc0d88297004b009414f864910d90a5e38795a8804b00941c082e5053e0b8c484890324d221348b6954684c7197413c88c9014e2394131865d004206bc0d8870f052d2396942893a919309e40d781ab04ca09e432e838512760e0448795dd24d1223e2be95c7188d219e1be80248bbf06bc0d8870f070a594c32e8021052f224c1b140178bca177c0d681af073a1a5414340118012004400d80172cfa23ac2b8895a84f31c744698279116a0a8c14b886711921c7446988b51baa0dac44781ad065e23766fb9560919b06b40d78287050a1a246ae427991ee175c0d681af04f257d47dd926b1fb609dc464839d050d09e647b871d11a606bc19b80ef1ba6219c13c8c531baa) (ReplayFast.packedGroup 6 0xe740f3828711ba0d5c19092e28a83150487183ff2219150620584052189117615d8cc884f711742a0827a8af315e41e345e5877a0efc3d345df8a7e14f42ebc6e909c5172e1bc921a8a173f3c7eb83fd1fa113662c1872e89af01841fd861f26061f3a250c5a101de067224ec4412a4912661ce83392a35118e1c7836d107a15bc1d286fb0e0251ecb33445d87261a4c92a445b8aea149465b44298ada0f1a1f4c74520210f3e47c8b9c870f3ff426b901686b723fc818431d81d20a22171c0cf23062b3a13ac12d025e2e620eec27500b20772170c1052659088e111864e8013002448142c380120b0a151c00919cd0a46004889e83af00243fa4001801200020d7c00919b106b6004948c8357002465140ef801231b202ec009184900960048960803f00242f5401b8012007a008c05d2629002645e81af0022009400d8009126e15c40d6852f0b1e316464385ab0dd2243c4098933066e54ec0eb8896801303bc00482e1127617942eb81ab11a619fc3348dbd250900260d585df11a623ac3878893001224aa077c2e30bbe224c4be401b85221c7407782a280131c744698009003606ac6e48337121e0e1c09c812d1b6a3d443918f4885470e3c43983950726225c6ea88f2852300941c78291072a0e4c44b8dcb11e50a461c491e8804b06bc01282e1054506be170871c804b00940d788a5117d06be148888c80230aa40084025918e22340d781ab0522009445f429185c222d414888b9073a2332170c24b00210096012871c854722d445f82a3052221946ea88b8844f0e0c36f4217915e3ee2105c217273240f4105905a844b15bc8b541d7a2fa46142ce81d70321081e374802c83c751eca6f41d7a99631ea0ddc4890a66142a0a6c3a1052d04960e28d288207011426740ff9c86080c7e640df8b121cba042c6e929721484ae5407b8392325a02bc23b007608da027d3031021010602b809701bd00b60b89025009e3fc4016840b1c820ff4800937b010900c602092b0805b403c0168e41006205c4812804f1fe200a49078c9b084240d4b7b849700f6406c37e903300a610a203dc02d1c8200c40b89025009e3fc4014920f193610846d1903480a71c7c3e540318f9a1d8c0278ff1005a39040148171204a08743518c57205e3c4ca16900110ee015430b901b07d6403c26a85390b7e40d2016c171204a00b47e580532002185c07f812500621f34351900f205e211c81a8f130b7e016c03d83ea8063013c7f8802d1f96019c09293451e9e040c0b890250be2483c91c8cc3206605347ef83b300623eda0a6c06702e2409468692631f6e00ec30883e8824b03fc0168fcb02e24094352902b044e3f7c37f9033206a1dbc80740ff82e240940168fcb203603fc113891a81ff406c07f810300a60c7426c410382e2409408182111f6d040e0168fcb00ce00eca1540ff82e240940278ff1006e00e401d8ecd1e9e3edc2508d1c80a700b4029408f85820492016c171204a08140168fb7009e3fc40b89025037640ac306810320021a8c8178653201e023c78980ff1d9a098461940ff8be232d403086190f421f441f5879d241e40ec22e846304ea00bc04b80ff0f26326c60f88290ae61454240814d0ffd023e0b89025005a3edc807803b011e0424116847b1fbe40d42df8702837706ec0b8c64b02e239040eb85cb1f9505c60eb8fcb009e3fc40b88fdf03c60ffc800802d1f6e181c9f841e382e23f7c0eb8fcb03c608947db8607045e2224422902e83c7075c7e5849d0f421d9c3ce920f03ae3f2c0b88fdf009e3fc4a02822f1e9e330c81995a1111e3b320b8c1d71f96013c7f88029044a3edc0f182070f3a1e8490787d102e2406c0b581651e9e3e4408e932f0f32400481992a1216e17ec2c983cf263a105c2b984991ae5078e02781e31fe1081e103900102ca4ffc7c8420783ae3f2c103930c844b116c0ebc04f1fe2192c11582291c823f7c0eb81e387fe1024800901b265e05947c841d78be63d3c0278ff10c9608947db85ff045639041148fdf03f206b40f1900100aa0b84766835b0ec648e40eb900e86b7013c7f8802918ae05941ad41d7809e3fc432582251f6e17fc1158e4103c6400402a82e11d9a00a41148fdf03f2075c028902b049611249a0891f205e208c78941e3809e3fc4325822b1c8200a41148fdf044a3edc0fc81e30ec6483c91c87cf03ae01449fd84972056092c2f7903283c7013c7f8864b0456390401481f918ae078a2f9c64b04563904114816b1fbd17be97d90348b9708c424ec02d1f6d0d6e7c8835b1e25116e0168fca888f184c6aa4053a44a3f2a027d00f00a640940278fb7189610a2027c04f1e26014c22381bb205639040168fcb204a116c800840500aa403c69286a31d9a40bc04c81070939116e0168fcb204a021431b828325a1111e81284291a56403a0ddc6a52049013e0dd8fb700a640942238e41009e1a9481593251d9a349422d86a3080a000c81793792001111e01e845b088e3b3222dc2110be603fc04b824f11c21a9421092f32055111e99284298d4a40aa1f4c8e70c6202120ddc053204a48ec352902b0882403a029c1bb1f6e192c118822f00a639020f0c2310c9506ee0168fcb2666390463a822900a73f7c0b8816b20364c3c7a7402d80a63904016900102074d1c9bd9025010b1a8c8174053805a))) (q (ReplayFast.packedGroup 6 0x367c4f6836b0662473c3458a06849b284c30c89ed049a26f41c78a0723de0abc42a8d4f1356277c0e086b2849b0e2c503857d071e0de444195fb0c6e0cc43da8de5011623148e786c10d7a198c12681290d220ae230cca1322e61862394c5710bbe265c503916b0d161c644098815103249544f6917d0efa20bc19f839323aa06244e786e5014e45ec4d5863f0d4e1974152920113791c762e586a12cbd1c66345965e8e070dec15d83352cad1ae63be918b0d711b263da881310860e946ec87011bcd177e2ef89cf233a281a35cc38b06f215f410a81891a6a046401593e88ca70dec15d8c770bad193e15d833725c517ce0f38de28bbf17cc2ef89ec8be7193c50994950e7217cc508464f877218663ad89de8c2f1ca4a2f45f98e7252ba2f9c571183a281a2f2ccdb1921177e15782a9135658244de45d78f12215463d8573ab120efe372814511d90ef637d802c8777183c1ec438b8716163c2b883bf077a14bc9db43b9866a55f21c5c38b12d60eec2b9897b0dd214848ea83b928c6177a2b9c38b12d61a2c2b9859907760ef4a4791ee8ae715cc1c58395072622ac6b689048ae70e2c44280ed124204b4195896b0e3a1fa428293b3129d11c606784708a931bcc38c442d930616aa208c75910b24b1a207c3b501c2006a1dac0e52a650ebe374832b0e110e2e1da83bf07760ebc2ca86e9071624b428e84e3240e215c8ea893087170e2c1d7842d0a421ba42ca83bf0776138c903885723aa17cc450438b875e1654b5b8145081e1c0c2be8801240e1f6442b838b0a26367c4a985490822222a2a4d46d277e242a1c5ccad019e16841df83bd0c62254c1c58970885f11cc95943af875e0ed449a842f1152367c4bf875b123a17942be83bf077a1ec42a4884d0f0a469c253c21509471aec093893c885f0ebc2fc8968885b10b41df83bd0b2a0ee420787a70a3a051442a96b729be226a216c3af076a24b449a851d0771103e1df83bd0b2a202438143b9877e0eec1de85950bad0ebea9d83af025e0ebc20784a70a6604b48b98918875f103c217857b094e14cc1df83bd0772229c2ce87ed0ef65a3c10a8187123225e41b28397066a1ce41d743b9885e15ec253851307720efc25487f1085a128c3b088b0885b10b421744a3885e15ec1df8572885f10bc20784a70a66144c1dc83bf094621ec4408577025e12a43fc87850aea3184445886909cb1ce40a144a3894e14cc289859f07720efc1de84e519ee25642bb812f09521fc425189568ae70ef430c44e5894e14cc2b984e5114e17e44b244e5894e14cc2078573128a144c656946d019e24044b2869309c915ce2538533081e1ce43b38513077e0ef43b086170fe21fb42cc8970885f129c29985130c9e15cc217895908221f5c3f98616885f15cc253851308221f5c3ee83b9077a02b42bd842e8ae7193c25385330a2624fc4a2842d0ec2254a216c573081e129c28983b9077e0ef464f825b0cba1aec216464f894e14cc327840f0ca625e439c81430556238a329c4a70a66193c4a2851308221f5c8c5877d0e2a251431e807f01f61d9c6748215188e548c8d392691232049c05388e30d76197413680930c9638e2327c4a70a261d8430b87f70fb2129c289864f0822254a327c7f90f0a1fdc3ec840f094e144c39c814318c2104446a46178aee129c28983b9077e04bc254440f876a24c41da864f076a129c289892d0b360eec1de840f0faa485c30b45f98b3a0eec1de8652894f129c1da85f90c9f54ec44c45f9894e0e541da864f1261129e253859f0c621ae42fc89528d73167c35c8299094f18f429884a68d7324fc31e84a70a6224fa253c3b90776129a318c5830e72170a251c5990fd90ed61da863109461ae44b286c925bd128e1da852709451b263e582b310f918c61c786b90d9225a2272c3bb077a103c23592170fa9111623992de876b111449f83b51136168414c85130f2613943df43b5876a111449f82990b3e18c44a442998b020a642e047cfa3161df410a8dd7234d103e1dc83bb081d06ee2cf81ba8f9b1b548e447cb888a11cc35c89568f7f128c4a247b380e2159a35cc59907760ef435c47a187e248cc2e7800307b91dae1ee88668dfb01cc91846c98a3a1daa355c63305f510461dc83bb00fe104230cc59d0fd917962cc8968888b15ec22244a79fce404c9a18ff6888b0ef41df86190b3a1fb43ed85e510aa1bf48cb442d885a111425343b58a26128c1da894509cb14cc4a443b58b2e13941da9674881f18f4207464f87760ef42cc864f23dd18662bd86ab071e22841df83bd0c311aae35583a30d9215eca36829f077e0ef447e838f0c33166430c45f987720ef42fc46c990fa16643644793871e1daa3b7c6c7116d128e1dc83bf0aee04bc25194208ed70efc1dd86e929721654aa647678afa15dc4bc47638efa4cfa3b0c57d07720efca3e86c324f51c762cc83bb077a185a355c3b9077a4b3c2bd86aa8e070efc1dd86e909d91bfe345943c8dfb0ee41de86a108591b261dd83bd10fa21d435cc64f2b2d194e8ca864f8d16523a31bc331001518c62cb96750a421e2c90384e48c3f0e341988d9c8c3351dc8f746178d16119a2fcc6670f6517ce2f985de8baf1e9c2eb45f3a40e215ca6f44e5877e0eec0a584e48baf1ff42eb45f18b4614222f7c37b2539095e12b82c68bd7) (q (ReplayFast.packedGroup 6 0x99244fc68f0ce51a465288a410d22291a44dd1b7003d226620684071cd1225e2b88d7d0a4a54ba442c885204d220e6e1920d0ae9035606a888314cd035606980d51485224e2a68d38911f1694b02435f87b2183c1af450d8c5214323fac5a50fe9223629d9004835716240d5488b8efa1edc9f6488587fa400a441c0d116ad1fc62d287d788f61fc2247c3850a9a123c39587d7242122062d283e988f60fa20a6c23f029921f67fa900707fa10147f2803d1c6921ee01e92f290ef56dc4ea4875919e2732439c87310ea0ff466248759ff2102c71948739fc63fa42028e3090d305fca814865825e04b44ee4829a44a41da412c6c513b5208e1358269008a25723c3c5910f0d17fe31085ff1a75204630882388cb31964406c0a1083d20260ad81530035201e96b8b930d862e32400cdd104c91ffe29d901c8d23163c348431f85760c7a33ccd452d162712339c6790ce6007a3fed521128233cc85c47f992aa159a2a0c5411aa11fde00a849128b51f5e33b86de8f570b0414b442d8e3229621e3c27b019a52bc126827b00ea050c216880b0b4a15c43d583c7119e20545be877d114509ee12680cd00ea1ce413d87d705562cf213dc24d019a1f5c2b887a704f6359458482b127aa2a823ebc0cd00ea1ce43eb87f72706093419c82b115cd1f5e12680cd0fee45cc9c183390fad1fde06680750e7209343fb82a117011fde8b9842c8faf35941588aba885b15c421647cb90f252cc17b47ab980e15c405688cf16dd1e360e091bd04d21c7c6e84781886a11e21c5c52f182903361c580cc85b31b1c38640cd819a01d412687810fae1f2c1c291c90cf634a435d91d1036607040538b8f06e204b419591d905b103361c5824d179a03345358bd501a6166ca67868b0f19126e1e582250f55033612687cb093603345ea474988fe5022066c0cd049a01d45e685990d1605f43879291171e0dc43a4886e89371e0412641ed8a5e0ae20b8d03702e1033612680cd05662f82066c24d056601d4126858f2a562c5c066969317990336126807517aa15c48b58813102a1df43ee858d0ae202b42f481ed2a7e033420b8b8f0cba1fb4ac3849b17b51f9e3f394aa826314ac09847f588f21fc63a190108fdf19dc338801e8fd30e74a7a47cb85561f2a3ebc2b305622b1a3eac36d235e55823e5c2b3162d1e0615082b316b51d8e2e993868ea303243a88ece81d703ac15347618c7e567a2bcc5790ec620523a8c0ad01562caa3a7c6670cd22caa03ac24d00ea0acc15882ab05422f8c5748b3f2bfa2e0a3a4c0cf1b151c762cc91ce8d1f1c44923407580ea0e2e159824c80830e2c02041df8716077a253c38b0ea10a9e1c58806853b0e2c3a440eb87161d3a03ac0eb00ea0a74253824d1a5a1a3c1538a3a8d1f51241dc875b14b9129e03896b702fa093469682ff0eb645cc58442ff87320df411f82ff27050a9e3de871c853b093403a829d01ea243434d82a70542293214ec24d02fa16841cd8cad2d6e3604002809f0d36243468485ef0dba3d2c09682a1169905ce096812f176103ae0758a6b053a0932075c075049a129c5e6868f1a5a2c5c2d083a1033a051494d80eb02fa15f45e1807100fe4a445c7812d19d205cc3c28327109e2b1c93484a10cba57ca347c24d05422d6a253c57d267e02b433387810fc253b45ea42ad82ce3e4a153cf1101a2034c5bb429d8f7a2f52112cff303d316fc7f34075894e07a4347824d00ea15bc0be8741054e344c3b083a1055a089414e88150efa551c94887bf8e322eaa156c2a7162e163c15695470f634a445c747618ade0acc4678b5a855b15bc3be88150b5614b45e14225962e2cccafd82251612204c156917d1542599c3728d028d1f07a412682b317c507a60f484a7894e3062208c4112c29129e12680ed0eb62eda0f4c68f03d201d4126839b02fa129c3d8837d0ec11ec63d8952d0eb62c22253c37b094e08fcabe82c704ce31e413244a78f621634112852f102a5a6c3be84a68f632ccc3d3c58f2a551e4e1e4841380fe18f4209471d9a5a2cca347c1e90e7625d4347469186e65b12347c56f085b163c2d688150efa233caa38b4c854f163cb5d429d8ade0f1a13dc8cf15f107a60f4858f0ae20ee46428bb883d309345c1827b182101d6126842d00ea2f8454880ed176e0e340f487b5230a35e46074075854e01d414e46198ade1c7214ec24d085a0a7415386190b1e15bcb5d85ad162e58844094619856629aa153ca93085a093414e8be3054e2cfcb0482ad15d10a9e1538be2853b1864347824d0ade0a745ad8d8f230a204c1128bd4853b589c14e8b768d1f0934535829d149918661268be3053a2e0a216c24d085a186460c8a912892306459e80ed2b5e2eda30cc691170110b6126868f085a0e6430c823f0b2215c48eb87678a5e31a230cc5912a5618623b0d1e519b91ca68f288148d1f0934216868f085a2e0c8ce8c10885b163c2164653866a194a216d17308591a46548919d181d1a3e2b78ddb102620548c2917d2316363cac48c7b23f2051437288ed1699186659f86191bb60cd4331d5cd1025186659f8b090ade260c6ed442d95262974297856f0859177e1cf84a101324a6a255c59b0d1e036c3c6925a826304c425541db8702070415d81da857314d480e424d849a1664503424d8bbe265c3948a11049a) (ReplayFast.packedGroup 6 0x20543ee87a9102645f407881fb0152261c4c9866b054a26148ea91ef0d1654fc372833f06821a9c12788b30df21bc416a898a9233199c59b43c3923203c40fd85a501920f0a48cc8150efa204c8be80f103f646544ac48d1873a4a723c3c247050d1c6e07180e70035198e0f3936518a517ce067800885eb52a45ec40f18e360bd42f98429102a1df4b1f833101e117ce054839d0e360bd42d280fb0e8625e4409918522fa17cc15d89191016207c3ae88150efa204c8be82710cc60c84647800b11a22c548ca87869233204c48c8321255d246640f875d102a462c3be965b191e5584a548b1a8be717cc3f3471b81520bd42d292f90e861c6c68892910fce581cb018689019e163c6488813102a485c3be891912d51c6e2d287430b4a4be4688929112ee3f8419996090e3525de19e81e712ee25e2078c52f0b1e15b42d588150efa03c4b1f49779be6204a3f3c33d1fc21dde199871a85eb1ddc054897d0b1e0e642b687e712fe0dfc29785ab1026205440b917d0efa1d5c6478977066a0bd445986e523aa28da17ac2bb0a5e285c199863f2c461c3437286bb27f2564417a958d02a6161c09d497f8bca28fa3f3c3990ada0df411f83b912fe002406780e705860a5c34782c1039a07d443186890a5e321c2d587e714b125fe6438a6092fb02a41cc856d12f2204c40a918522fa475c3be958918f608fc6748c8f028a1b94476856d12f7307458249798b2232424bbcce9191e28ba3bbc7150152169439d94af28ea0dec38a8683205a1d6c48847318b1e1ddc3984973811208e24b8cce9160525269068c608fa3056447647038a5e163c3ad85ab0e0627623b8c9fd164e1dc4b4f42a78fa20a9a495c69b0e7640c2054c0a900262dacb4f881322fa4654a9d8a46835f33a45a340a9835e02a4495953b14a20de44a440a98a5e02a40d7892b12c7169439d897512c525be8b98b4892c715b42c885ad102a462ca54896292d7551c52c49699abe29624b2cd65145d258e6af8b5092af255c20f4961a01609dc7e046359fda3f2431a8e3c92bf59fc086488d8cce19ac51f487d9f8609dc80b41af8a5e06ba232c37f12b6357c52083972b0e1b5419a82bb05e6197401088e4839b00943f7826b04d2090c4ae81cd003d06be054870f0ada169423a888d0b0e12240d7869b119e357c232900b0d160cd45a44465872e16bc409887d0d1625042328b4890fb16bc409917d1a82358c84f8a410dea1b5489b41af8d3605f41cd85a30ace31f40ce9005035e402c05084fb11fe107c43e85d1291122362d2888c920f0cac483495b8ada163c46785e51459256664789b892af196c1b149418d162922469c04711a5123e244848e88f30acc23c458d8b1a5aea2f7c3970bdd12861cf84a0827f019c09f43c783f60f1a170c06305c122ce1ce8d028bf717ec45948f9a70608fc1cc968906fa23e20d8c38d1b3902a62b889570362255c054953b1282291a4abc0a92a762d54521856d183a2d5a4a9c36b22d20584ab040a98ae202a4a9d88cf0ada29948ce8bc8929f04640204949ad8a163452449478482090c20f49458b5a20548c594a88f0f16442b685ad102a1df44099185114635f4058833f0f0e06440a38040820702ec134923b020525062b680a98b1e16b419880a8927f04bc5c6493b80ba067249bc039021924d669a88b9a44e52aa45ac02504d51fc634689ca88f30a841558aee850308dc11d803b011907ee3f888b9295e1fc445c83b90fe222e41cc823f05020df42d2953b0e761c3c9c18339151211e467c82fd0606033cb0b8fc1116a07ec4c29183134d240601089012d1124ce4e9950f138524c63148506925b32ac8a2491f827a3d421f0c03d07c122e645c82810fe224b49b48c7d0ae2247a496c8b9050224b42d2864b08f659b2496c013133d24ae2b688ce924b1a34652492186fa57b248fc8cf131230744e5491da47631fc13348e78c4234ea31ac0290c690a063f88281295e239a48dc21d041e416a339c23f03ea19cc181489ba602334a375c6eb0dda226a48cc58d2955245e4ae8264921f3ddc7cf815f1d210fb631183ec92171bc489e4905872e1a3a481d1a110d50a063f888e7047e1694140938322e60ce4544873a85031fc44739383067245cca9d89030b4a1cec23c870f0502585c95888b4806308fc1be80308e431c84338945a85034af414086ce9207008428789018cba4cc247ec6c7151d23e6163826491370c0444d48f3891225ca12bc6012b8107ee67c81fb040a3eb4803860704ae0752473c5a508f61fc447380f50736168c45c8093214d239e45c809311cd23ae351900a91cf169423d86ce91c7005409c48b98fe20df445c8397075523860e193cc90f3070443c91bc919b122446688c70119235612080a491a74bcc9c5872e90471c7c41148cd807a00e426548c780ca01a428447cb83821f2a450d225118d19f613588a10cf9023e0a9808e918f5b9c45fc23b2dde08d245ec40919bd22e619c87f08063480401882668ce71c443398d36916f070c91e416582ca38620d7c39b0b4605f40ce81af014213da45ac23f06fa52dc900416fa5b23864717816f1c6d22c62a5855708b122be2e793ae905b20b47fb48ab86ae090495645e79156179c89348ab8d421a9489448a9a8aa09a2453ce0d040a3822452ce55040a3a1a450c26b0c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c17ac70319d109f629f91a8835f09f40d782f50ae25a44409917d0dd223248ea8bc884fb06bc17a80a9179a15c43c341af89ba0efc13e857105ea06bc1bf870f2d22204c8be88f50a9234fc2d386e923aa1dc22d3c33506fe0bd41dc88ab1392169c1588aaa8a935a44409917d0dd247543b341af8ae20dfcb488813102a45f43be88f522e606bc95282071b05137605482f50ae2163c2978c870b562e8c409917d11ea0ee45b743bf85ea0efc2b885492d22204c40a917d0efa23d43fa83b9148d0efe17a858f015215c43a642d58d161ba4398427d8ae202a417a83bf04fa5a44409917d102a146c3c682d507822f4216ad18b0efa05f447a8c4d0bde0b545aa8b1105764a441c0805f09b91e3617a80a9077e09f4b4888150efa1e346749173174d1e36b48881523161df4409917d0b4a1cecaf588f5189a2bcca7e89708f0f1c64600427d98121e1c13e8bcc8f0f30048b5858d119e205459596b916dd17be1c7960d0d42494a1dfc57105ea0efc2a49691102620548be877d11ea1fd452383b90bdd0efe2b8858f05ea02a454088fb077e2f323a8c58f2a5109f613e8c088e9b2a041dfc3950a5e321c62c9055077e2e8a381c12d29fd1b2623c8c1a8d230cdca174679855228b22f2c33729a1162e19a93b48adb01f4a4541ed8b4a07b2110c221296913768c5877d26b512a619589d485eb0f0417a44658e322c12214c719175d0d063a182b990160ae217ac4290ada02a417a8341019a146c2c785ab102620548be877d0d22323c4d9442981520bd41a080cd0ada163c28d85a50b56204c8be88150efa4be4214869102fa146c674839f0dd227548d98678885315b42c780cd0a3616ac40a877d102645f42a486911319108e1cb82fd0fa50d0617a842908ca13741a085e50ada163c28d85ab102a1df41bf870f0a36163c6858c8f13620cd415d8d3f084626ec36a958705e6195c8cd44238fe61df428d856d090204bc4519543084612a2214c2f508ca163c28d84dd0bca15b42d588150efa32ec214880513811376232858b0bca13722d3c78d19a113762b686c90b1e146c2b685a71026485c8be88150772342c26e89da8d93163c28d85a7102645f440a877d1a16233c4e183350be635f40c3887508bb049c36a845c8b1711942c585e58b1e146c2b687030b4d162e2c7851b0ada169c40a837d0b160ee4364458b8b1e146c2b685a7102645f440a918b0bca1d342c54703902645f440a877d0d211b2668591e513c517969df89d28b174efc49944658152162a1a0c58f0ada02a42c5851b0a9216ac40a877d08ca59141a0895a88cb02a42c5856d0b1e146c2d588150efa204c90b917d0a92179446784dd08ca0ee44b544658ada163c2d588150efa262423280ad1146292a348cc210be70cfca5c45e58ada169446795f913120b5c528458b849a09ec1e3875088c7079c18e42f58be6118c348856d0b16146c2d588152316204c90b917d11ea13745ab82f501d217940048b1289bb105c34584dd23a91a462b6858b0a3616ac40a877d102645f40be85e519d21a440d28d8322e6156417f8c8316091a462b6858b0b56204c8be88f522e619be6418b48840f0c2c10345f388c605f42b680a90b1e17cc2f285ad119e2c5c40a8b5b0efa069467485590f6117ce23180a90b1e15b44678c91102a1df40be856d0bca33a42f981a51b0645cc2ac82ff161117ce8b98b4c88c702a42c7856d08c616b4409881522fa485c3be8c8f0cde15245188a6711ea25143458a4314de17cca55466f94d646545ea446388c6163c28d856d0a92169c409921722fa45cc4b4841723aa1a2c9dc846688c719bc1bf80a90a5e163c2b685ab08c6204c40a92a50efa45cc3488d6514b91a46b1086c888c7163c2d5881322fa2434929919708c519be297856d0152163c2d588150efa204c8be917311ea1a443378ce914b919be40a918b102615b460e96210cdd1a464b186908cdf2ccc3378c108d9315b46748c8f066a2c222a4c3951b09118e1c98a4c84fb0db41c7858f107a118c36487b722fa462c2a4966681e31a2c97040a9878209f405481fb01e2279c588952d17911a1606781f285ab33a45c440a985aa09f407885ef0152204c2b88684815302a413e85a50e861c0c1ca858f230a45f40c9819118f61cd406781450dca1a248d687e7101614bc3ff4703872a09f42d287430b1e02a407885710d0a204c40a881f230a45f48c5875d2c42064c0c88c7b0e6a033c0a286e50d1246b43f393dd0642002c5e891b516211a162c886848bdf0f04532427d815217bc078827d0ae235b40fd87710b1e16b440a877d102645f46b681fb23aa1b94a9587d112e109f607880a90bde35b42c785710e06321c50189d90e1e09f237ccddb241631322f7c0a901e2163c37c895912ea17ba37cc5a50e7625643c38a7d2d3e15c434588150df249543be8a35067e31840c38a7f12cb049c36a893c92b314bc2d78813230a45f4ac48c7b028a256437288ec92b346543b3cd6517411be62c786f90ecd1fd66748a568f0f359452b46f98b1e0ee4b1085ef990e295a13ec17d29b605642f7827d197d10a667489b0878719643c3841e81e354ec07842d58b46069405440f188520b5407887f485ab02a407881fb102a1df41e182d506830d049ea82ab12c90d0664782b1142d0b561e18819105e) (ReplayFast.packedGroup 6 0x36aa40ec089022920162c4867b12b11f9eb489585102514e62d2852f0a7240723d7c6dd0f5700fc49b47098d8a1c2441a88370ff6462c6ee474b914e080c10e8edc8d9b18d4742468f868e1d2a31ac8990f0d14fe035924308c1131e7a28f3702ce3862240ce872c72100473b41cd808e0f720aac07302b9005e00292ec800305541c281cd0cf6472424096a5002e0d4400082e9075500060aa81cd0902005c1208351070a02fc33d91d10b1257c434d96a5239218d49e083b3021a000429f8339278a54ec94c965c800304f402284c70002480c2ab819c8c6b05540e680170482472433d96a50c220e1405f91d12be21a6c07d868f092e1b341d9810d25b603e4230800f000604e40ea822f0f5612f431a90208f57405c7a581631f1d1b360aa81cd0902005c1a8838507551a3e0aa81cd070a02fc33d91d12be21a6c29fc53b17ea405a240c1552d260732218c16d1c5908de05d8d70839b07340aa82f322e608da179c70f00124a4407382c2846f1d0c0e68155046e09e624087ae846f3444405942705760e14125870f03f2070419b8fb9276a0bcc366881d1fe601443c8919f04f20d4466381ef26fe189c11b427983f20e1413382650fde02ec30a81ef24ba14fc7e641cd82aa09e440287e704f20e640aa823f04e20e14387800901ce0b0c2f7868f039a07d4218917f118910c60aa87e704f20e6411f800901ce0b0c14b82b7070a17bc012826503661a3c0e681f522fe2a0c195857b086109e63f3839702aa0e143d5953b075657b4190882117022ac45bc86e90a4218fc13c482182aa1f9c3d5953b070a57b41cb83ab05360e4c1908ae70b9a02123d5c821169e297c1c987aa904320845b88a83233a300a410c57b19d21dec8be8821149e0e4cab748218af633a43bd917d2be2465a3f3c82102aa0e1400480e301ce1d0c16187e70bde009445b801a9193159c39094829117251c2b34821ac321d0c464888b16ba2f3c53683930d1a2f5c34d893b216a033c13983071041222e1c7829f11162dc2464c8c916ba2e445e7919910aa1df4b0f48c98b3a5864af8829f239e0d9c5a7488b85262d3a42dc2e90fa51eae5d288c917591e3e2c387aa8ceb0e3c6b445498a9248c22cdd4a70015108e44595b6868704b479f427d83ae23d20bbc12d02ee09f417a430d96ba29b48ce8bd685b31b8c9de810c803b0cd415d96490c8a4fbc313801c84f3572c8ea42478a560b620aac15504f2166c58c837f048e4a946b68d83040e2cf2123c15504f2166c58c8afb07260dfca9d95ed167a19d4551415582aa45cc13c896301d2166c0aa94db17c22f5c3458743048e1ba4290880b25d65002123cbe10e861484405853522a90556186858904f21e3c1bf817d0e1e0d0c9528d6d01d2360ca4a842302aa053c18595ed060e091c0eb802d29e20c7434a8ded0c4a1c7c29c85cd238e408a33ac3330a9718fc042430d84f21e3c1cd837f02fa0d0c95281a501d2360c2a5830d060e57b4941831d11a253c4b07869486871e3c1a1869b065657c47ed83390ce91e3e2cd8b910f1e0cf41b78ac88f1f166c5c882790f1e03a40f38c5329b60c741a48be1025a06a42908bdd0b0e1d0c97586e90e5645649248f828f1f166c5ae874325cd09f613e877286df06d4194863f2af509e613c8a3d06de166c8b98b1886df2c2c19594f7232e0dc4096885510ae216c3be85050f1e060c98280a7019e043403c93b1164509e61b78279054a28a213cc27906fe57b21b7c27922e609e44b4836f2b6a0a9455e436fab6a0a941b78395025a2b7c34591ef10aa21643be882f0306094c2e686a691a3234456d496984f20dfcaf68675854a19d21a1c295169d09e613c859b12d229b4327834292c7166c4b44663849e060a13cc59b12c629b43a187e712d22f5c345918320624b8406788510f06051462982790dda198a4b4c29516b9258e53694ad17c10e2e290838a91a320f41528ade8b37258c154859b01d2536c6bd8b3c8b37258c154836b147a2344585864f0b3523462ce832311a1258e154829f15f5256e12391f492b30e0ca2b48f588aa115c1eb841b003519d614a8ab0835719d40d548d1a9ee473a462ca4f11a2297a331c39d0cc50a4e2bd82928fd71fac47a47af95920a6c5ae476f8e3e371a1a1c959163102c62ce836b071e002c8e787b70d160d0c058459b85520abc55140b18b3a0dac2bd838f001659f40d888c50f6a02c408c91850082064a28ac59b01b657fa240c2af053e2ac20d4c4810a2a1dba0d3c1a703521eba4acc2a9054a2b224a2c5950dd253ac904947e926747543f594aa916b1a2c6ac482b8b2a1ba4a8a94ea8d27160c39c85c488e31a34415419b8af624ca0abc3e50d2623dc27181450a8e11c40cd4151a536067c0cd835102ae054445a493b882e1bfa499c0b329d923263468417119123d62c9841719c5233e2d1893a9193036ca1e48ab84c208e243fd6172d651c0e38183f090eb4b0ca71483d8af619ac0598c8f28ce53b2402c0e900110be615d82f88feb1ce4a4a47b1805a471c80c86f720451eae1c2872f2b0e568a3c6c3850cee180c3974787a192446c2048e868ee348c417d962c8ecf234419e474d84ca041c004470399fe15222f7c23f073a1eaa2d3d64f0d3221fa2a4c62f244a0a2229fd3e11f250fae31d863d07d513760a281ba877f)) (q (ReplayFast.packedGroup 6 0x71e31e81c6912f26c445b89e2911f08fc1be92012d12227a410c62b0635207eb389418900b0a8415582b1152d1ffe032815c8fef0d1cb4047f1865605da3f6c12d127d0666919944100de06623e9d38924661ab6037810c8a8f151c23345858cf64f5a26fc0bf0cf60e148e844a78e761f4c6ab9474890f03949c8806502250d6e34d835a88bf161c26688d309910106020845f01b2035c3f684a709be1ab4243427d8b0a09f2123c32b048d1f9e1ce95188fc71654a8b46358a2618d22f7c17f0bdd05360be814c8fa300745a7472189aa3652375c70f0e410c1618286ea8f970e043e5479382fe1fda229c34d08a51d3e8df8b968e7f3bd47d64731872e1f4a36bd6bb17691a668738c7a8cf31a344a0466f94aa29eca4c8a748bd757344214591872a1bfa27ac6890bd50fa602784f4826b16442b885ab124a046640991852b1220543be857106ea0fa4b4180af023246141ca81a70269198660e8b8a8b6307ec33c45af855228e22b9c9d72a6a2c0216ac51905a9158e128909c8a731a2c3f844f5914e2bfa224c3290e0d0f46a9d80cc879b1a2c39843418d1646d4b09884285e715942b142bf8cba008422541eb8e9e2cfa0e3cd3d0d4d04d660e958900824c1208bc4ad0895013e02782c50b6219842d282f307721cfc1dc92f91acd02a60fa831e80ab15bc1bc866e809f06bc29786992022013c34c85390b4a198416285b10ffe1224689880b0b0a4074688824504e2042408585af1e2a3b3c40a8097231601540fc8087038e045c15e813507e613f427b8f5120060afc20c84330056307c2688fcd0dae07ac00f40558c96409c02a820504223f341118fb880ab18f41a0404f8d3214e42d28661058a16c43ff901d009e039c02a811503ae054c15e4055858a16c433086990a7240742d280a90ffe013c07380cf1c86344c4058585092e344412280fb08420f440fc81c7057a0fcc27b9003086601547f983ff07990f462d788152316204c8c2864b204e08749828572809f390c2c284971a22344c2248113021a40b421b8443247e13dc2798ff309ea3e4c80180290bee00b41ff804f07a11a662d29484848b0914071841b017202920e3c1d700360f5c09b8089038d19b606792f48357173c2e881aa8ae715cc50b46618b4a45cc3a1888e8b4f593c2d386990cda19823c0c2e12b011dbe48d8e508ec300ec83f416582c2059237cc68b17a50fa61ba8571030d02a61f480a909aa14e22c4c6a5204d0fa62d283e90e851126089844902190fa619a82c50b620decacc40a9a2e602a21a0cad7236a2a720f6d225050102a605481ed07d216941a043e9858a35b42d841ed81520b142d88d6d03d902a616285b1019a16942d183a1033a05f41f485a525f202a42c489590e8640443c084f70a5e40720f6c5a50e86202c0f6466f8ea2061a2f9c7150d1a24aa2d8c013003915ce6268a2a8ad70454088845d80c602421e0c111293e04520fdc29f052a28c200ec1fb003a29042b88c1d169107ee00e81fb035e11742c8852f078111762d2845d0e7625d222ec5710a5e163c2d588150efa117452587cd0daa28b449e8375290111762b88d7d067e250492a43c198ca0e542c88813230a45f42b9873283f700740fd83c10ad60e042d2845d0e8a290c5af8ddb102a0aec63b83370ec22a9a2b5c45d0ad623ec33c456b94862bbc37c8b5e88bb06bc22e87cd017e19ec8e492dd0d7615ac47d82af143115ae2978b59154e163c2b583330c7e1f8a22ec5a51b6614bc2d78813102a207c8c2877d0eba117433c89530b6111765778c6116b10ae606a89c483f7169436481fb05720d063a285388573169429781fb06810076b4f881322fa004c1e082b9003a2d2434587bb2a762d3200ec1af08ba0dec1cd85a51e060e6c2d28821003a0e6c8ba837b2b0e202c15d83350edd007634d839b22ea0dec2d2852f2a7614d40f682bb066a00743b793e288bb15c42d2852f08ba1d145af83790b1e043c2d5865d0cd2204c40a8aef22fa462c34d8b57017e47548d3868b25ba1bc4325915e88bb14bc2b885a5100a36cc2c78aef16b225242d5445b86fa0eb215cc0130572270cb4f881322fa14bc2c7953115da19bc1e342b98572004c0d7837b0a5e116c1e3845d0ae235fc3f3881505760cd419f877d18ee35f44e987cd1399117629785af102a0f1c1bd85a508ba1f3439d8cd105760cd463b82b11565117640a877d102645f437494b9067e35f48ea8b7488b7117422d837b135e09342b88d7f06ea205415d83350efa31dc630818713a625944e6445d88b60dec2d78813102a45f43be85f30ae254d457c82bb066a52e463b833f15fa11740c345f3902620548be877d2a6a2bdc57c85f31af9116e1bd845b0e1e07ec2d1839b02fa14bc3c989af0ae2163c1ba85ab057620542b1877d247e35f44e6479382fa116c38785a307361e4c6f4923e8f2714bc0fd858f0ae254c42d58af710261f4444b917d0dca564a22dc1fb0a5e116c4e989af0b1a272a22dc8d10b5e205440c877d23161f64a9a845b188e085493491a715ee029c093865d0d76560c3c98af091a31e9c57e42b980260f045a189c50b4a163c3a1852f2d3e20541588aa7066e54ec15c953116be47cc57748c58bb656b245bc58d13b5229ea968b8a9133554cb59485b826e4ed2410d1c90cf6216cb5245638ac6) (q (ReplayFast.packedGroup 6 0x1c6c2bc8571047208ec0e2923b011e1a3c3048123035e124c9d286868927133c24d41af8a5e16cc2dc84af09a1023e18592cd011e04f408f857f035e1322047c62d0926023c3774579ac0e15ce31282570c8515c6b0196070cb2079ca16847508ee042411c81c324761c6c2d3852f0b6616e424684af269613422b7cf631ede0ff47b44559981609a2297c13d011e14da28dd14921ba0ff4883449bac1219ba156cf511f26057c72142919c860ab480e425dac06581c148825d03ce104c11c96c124bd104e04c81052bdd0a46b03960303ce08fc1ce829101ce0b0c01282c106c61e0c9bb8d36852302640629601256257bc14881c3038f4ddc3008238830b08fc6c491d082af004c5f281c702ae2f8c2998bdf0a262f1c39e812f030a29bc6c68f5117a2503c24d418580262f940e3815717c614cc5ef84130aee04bc5e3863d0e7a14bc3b9877b0a3633a40c28acb1726029c96e83372c120aec6708b5f2c52469434692d122bd14be2ce841322fa588468d8b5e8827004c5e38be5038e055c5f1863d0e7a14cc2cf8cf708264944813452d87ca43d20abc01317ca14b4537946d16be071c2898bc70b2a1ba49df885710b22f64903875902ad14b65ec8bc707ca071c2898527872a1a2c37484e2838f2f1c0e38be30a3a071c29344e38b261cdc42b8859240e1d642a384e28a4f2f643458be30e7a1ba4292d15525d6456228dc333115914664ae91bc838f004c5f2859f178e146c5ef873d0b86146429381c68a332f1c28d8bdf0a4e004c5f2873d0b8e167c2e18519178d146e0098df917c9071e0098be50b0215fca0b941d2a4a09a40098be50b022f4458d81c701663bea28cc01317ca16f42bf8bdf0b022f441e590dc88db1c44389801e81db004c076446598be09441298ed0885f2daca368a7c885b18943f344298b0210ba209c68317a22f7c0e38bc707963faa1f4c59d1a8d0f361e68a5b0d8629821e6c6c511f90f1e1e383cc877b0ef46c843cd925a32ac85686fb22c10f1e35d880f1956451c38090ae878b1b3431a96590f0d0c361868ae50d8a2ae2186c6c30d8e2afa16acbbf16a610445de421980260c320e3cb1b0cd62f420d7c5b30acd04d6374839529f504ae3348667165104660098218821f004c5eb405580de01cc9c8401d8d1a0072027c3af106a20dc8be87a929de1cca009c04f0026046402a812b031235b409a8d65021e16320c4cd83034a15640be82fe821f04d41bc8d6502320154009812b1ada15c40d7851b021e197433488b7078904ae02a8119002604ac6b685711aca071a095c13506f2015408c80130a3635fc08788130cd245f409595d9059904d608c8055002635b42b88d65026a2ee416a8bae826b004c08c8055026a360c0a28d6d01d215c40d78d6509be0dfc9528321078a0dd41e3916b102a205c3be85050312029c08680790a5e05e21e3cd65040e2eaa1e2cb0505aa2c2209ac5711aca04d42148b92826b015408c80131ada04d20e3c7bf171d04d60098119035e137c09585711aca0aa45c582d5171d04ae2b88d6508ca2bfa02ac119035e359400983c50b1e01540958a610b96197433488b7145d04ae6b28055002604642b881af09be28bc52c868b22d6205440c877d105e071c52a4055878a004c09a94490b1e220c1bc8571023203ec6b2801304e201543a8812b0252311c0208813108616ac626852d160104d629783c70ae2046407d8d65026a25ea1e3c571183a04640d78d650026137c5d743c59aca15c41e2842d14a50f162b88d6511f6198208cc3c702320fa42bc858f0ade0f146b28d2d0b5a172c5818815103219743be918b0fb2085462391a7024e029c35d9583079215cc2968412878f04641e383cc87d30f3408c87151aca225c1e3c3c70a361ca21e6c1190e2a220208ccd65002615c41f4858f0232278ca958b0d078e316c28d8a61175e0f3437282b122f62afa08cc52f07d20dfc08c846d0b1e359400995310562572454c446d87d20dfc2c7857100260f1c0d7867b0a321ba48e885ab18b2029c6a4411987d20f142c3870f0b1e15c46b28013035e14bc2d588a71026046490b898b02fa14942d2848929b6168c2b3846d13b514966b286e9079a276a1f4cd6507d214943d388770c310fa66b2858f0a4a54c40d786192d2a0fa230cc2b315fd14962b88d650e3227521f4c2b317250f166b280130b1e0f1438a856f0c3214941f486d711a22c1a30cc3c50ade163c6b285ab102a1df410a86190e522194a988883160d18661e2856f0b1e16ac40a918b234e186438a88078566201a30cc3c50b1e359430c89d4878b163c6b283c50a4a2774a958b0710ef14641e343e993ba0acc5c643c58ae2163c6b280130b56204c40a917d0efa06bc1f48877114e15c42c785ab102a1df4409917d1aca23d4a988b07078a2c1247ac9b118c2277243bcbb5175e0f161e28d7c8b4b0934a988b08823335940098271023226c21f4c8f5035e15c42c785ab102a1df46b285a510ee2e4cb4983e891eb15c42c785ab102a1df46b2942105662772468cda10b5901068be9185072a4c14ac4919718f6069c02048b7817e480229ac5351e891ca600983c706fa1ca4633446d819e105423648a786fe08fcaf68a888e331c644ed489f8f7a2eba00ec68b16ad004e0098d65003921de43b89ea8b1b013c584858d1755) (ReplayFast.packedGroup 6 0xd366bb8018868324ec5de4189853e071200cc17d0032124c1a0834d03121e9c03880010ab24a44afd849a8683006424980010ab235b440a834109c5006600085590b26138c9638855231646d400c834c8b270a7c3d3442f8fd657b41be953b073645d46cf81c5085e18f42c9442f8fd657b41be953b073645d46cf81c5085e164e1c9829516422c94ae28b00885f07146cf839b0fd645d4af6837d06720254346953b033251b434d8365195a5adc0a780e5019e0e4c217829516662cdcae28b04885f0e4c21792c71276215442c918b105e0a543538b2b0b26197413e47eb9b3e0714a36953b0fd62124346882a909318f431f8ad7072657148b98ab6905751b434d864b20411fae34d864b121a408431e863f15a5164e59f947f167114b60218114885f0f9429685bf0a3e44020e2d53b010a51b434d8d9f2d6e071423984290a2610bc2c98b8316ca243431e917322522d348f186c5226d164e374892523aa2da442a918b237e45cc5a2442f96f62ddc5b1863d085e46fc4b7442f8dd220aa0e2c085073606640e28d9f195a033cb5b946d031a1fac2c9842f16ee2d8c37494a90a4218f4415c8490eae1c14362896e8b27164c5b7890d2952105c2cc94c28b271a6c290859310562d8447f866706f245dc3dd482b87ca1a2c49285bf220107160e280850afe367c1cd946d0b423634a3595eb0b8606643418513084a20ac3f5cb7b16d22e0c37487eb16e520ae34d875f22c6444c48688ff0d460f9457a89091691071649a946d010a32b4067882b123624b40e2868b0b3254ec5b788b928f924b6a36892c926b51b40e2953b16f924b60e2953b16ed246e214885daa7614da415c0851b3e51b40e2953b170507160e280851b3e5adc0a2946d10560714042891b2d6d07160428d9f0b2a32b4067946d16ea2dfc1bc868b038a24d45b641c589aa14dc2144085838a54eca36838f066202143aed59710ba1d7431b408596ee02145b1492b8b7e400a0e2d46d16a654ec5ad86e9038a2d545ab87eb8d161fac8ea41c5a8da2d4ca9d8b5b08e61a6c00e8b570a5a07141c48198924b1a2c34d94410a59246e0a286e90fc6518c8ea482b90562dea0c9c6670325223638880010e251c262ca86e90a421c22042c63d01092116a3187e2907f447c9759122838b1ba40e248378b3a0e546978190825704ac59d43af8a420eba3b2c5cf2ad11d7e334866715e5178e7cc909b02c23dba2e6c7df1c4e05ac79b4553911a28d43348a8485c3369464f88370cd61c4a036c06d069657b2036c17f069605f41cc806d0e36039c0f881b7075600fc02181070396057465c8335060e20fc2f185530ac2132c29985cc8397329c611815f199501b61a583990756008432e835d02fe0d2c1cc875f12025a2413380c105c256842ea8c3b00da246c0e588450ec9246eb4480c1004219741ae834b04ce05fc2b095d7278a04e441f89230bc600843528cbc8ebf008432e83350ebe000c03680632ce2073caae850f2aa2267241fd55d107e000c2ea45cd8c96173468048fd8c961d9241fd55d2baa081641f8c3f040a30aa46dc6c30e2122b629088da88c746742d1421986620cac394821901da21ca10cc33106561ca415d88ad064200040ab82192a76204c47e884322fa4efc23187ba91fb469c8da86bb19c21b5a231c68908c615e210cc3310fb20cac39488ad0c9e086241dc0010e89069e31a82a90cdd01ee1c0836318e601ec05d85e083270de4a5484b9250a210c0159185034e06444a781928cb7400c72183ff1fe51636333858c8097009400d8269093a012a2f0c3471b250d8605f845528265a920fec40303fa4d641b041f78e1e0e0c69f839f0b4205f42c182bb0bc2176432b865b0dde59a4ac385671076125418c831f001e0cdc0fb40a9873a1bb4054427d88e609f2009c0131bf923ee00995f084f3004c13c40018026000247ac01312a10f3e00983ce8b9b004c2e648d18026305a45bc013165922b6009940a912f004c4e8488380262bea440c013149d21de0098b8490e7004c4f748378026280241ac013141920660098a8c902f004c5ee481580262fe2409c01317c1203e0098a789013004c52f47d9802629b23e7c01313311efe0098be48f53004c5e747a780262f123c3c01316151dce00989e08ea3004c5d9473780262eda394c01317211c660098bba8e27004c4df471180262d02380c01314791bee0098b348daf004c58c46cd80262af2347c013156119be0098aa28cc3004c514463580262b2230cc01315d518260098ada8b97004c4d645ad80262b522d5c013182516960098ade8b47004c504458f802628522c6c01316e115e60098b5c8ae7004c5d6457180262a522acc01317f9138e0098bf089bb004c4a644c9802627e224dc0131739124e0098b66869b004c591425d86ea373211dc3950b3a1f3c42a878918f6064437284dc838f58a48d241c58d160f9428e84e2835f038c0e3408f84ba581c2b9960718160974134923b2c0e023c0d7823f2c06071408a9603047e581c12e8185011e06bc134923b038a038c1a381e7073a08b49648317038f202497541c5873a0714a1c808c838b50b44398d4d2c6a27ca0d7d60704ba070c2ac408f84ba581cb0181e708ee042404781c3038e09a2047d6032c0e11dc08480e908ea09740c2834d2d1208fc8de865903ce)))) (q (q (ReplayFast.packedGroup 6 0x5146298c89019e5bb42b841b58c92080c23440e9a2e6000438c811b0dca0e6410b834906fa1c440da82fd0b561664443830901d20a141438571019e1a241ca94d526090bf610b837d03f200048b987190236510ca2693bd0ad20c4c18483270fbd085e0fc800122e61c6408d839907560c241858301025a360c2b8821700be0bf42b48ccd24ce4ef217ec6072675085e0fc871906e21b9493a86272756575c3888dbd0d32060a08dc2fd0002085c08d83390c3245cc1cc89110e220df411f89690ce524461528618916f1ba45dc4845839e2ee238ac1cf167d19ce161845323e247743c192752ba615a2229c23f0ce6114c18146fd8d0e04f41e68f7c85fb046c19c83992a120bf41ac864b22e61bf449687148f4704b40978bb48e2b046c19c864b200d1bf63d89013118a1a1c290853117f609bc37e81ba86b318f4a8542fd8732542408d833922e600b43ad871508e6192c37b90270b7e1ec4809944f05fa24441ac4715a2e6046c19c875b0c96401c37bc63d0c7e2ada1acc6f7203d0bf669b920106fa08fc133810712d20d6417e46e38b06000210bc21702351b0e93091a6842f45cc19c871506861b0c4b241d1a3ba1e0c0e882168d871d6c45b43438e2a57e2074c39d01d24e441838c88863353a42e3428da8da45cc38a8687027a0a348b98319108621348be916d068656e452d4343ab7246545d44319a37e46d452d9449160d0a36361812f1ee5073e1ca854a8337073c371803b022906562d4809082370d0c0cd92a5069251cc067839d068e0c640a2811b06fe4e0c24c9173051a1e8cadd81948f471e8c3d7ca23054a28da3d1c7a30cc20a9438047a38d161e8c50b863f0d8a0ca485595c321651e8e34591b5108a210c8be82a5144211cc36287bb144e4b7c3258a1f0d0e0cac31e90ac851b0dbc1468a2b0bd70a9451f436f966e0dbc570434383364a941a49473019e0e741a38319028a046c1bf9173068629841468bae868745cc0cd92a50692046c9c184990686286c1528a2e868745cc0cd92a5069251cc067839d068e0c640a2938306862c14146c28d23290d0e0cd92a5069251cc067839d068e46d4421918522fa512a13fc5eb24d108463348718833709fc4b4839d22e64a941a3837f06fa0c5c18c81e70506066c10887af0f460d0c45bc2a50f0d0d0e19383428f4718643ad86cc842311cc089949d0221066e8b9839d254a0d1c18b828306fa079c16c837f06ca1a2434187a3033622dc8ee8210916f4a941a3837f06fa0e743d1946d0632154c344814525c1066e1ce831703ce066c44ec8132d422b72409c6690cce2a7a0cdd46d073a0c5c0f3819b154a204c50b419ba8da0e7418b81e7033628ac51088451445066e8cb88550fba462c9348add03362b823d1c39d254a0d1c18b81e706fa0dfc44e9173073a4a941a3831705060df40f3837f0d06192c16c88b704230ccc85482112085086e3d18fb104363e9a4b4c39d297d227630c866f113a182213fc27f26fd259630c866f2b4a1b324b1c2af0f7d256612580ab185d1dae4ac876a8c3b18749b0495990ce011c8c649539dd243fc21590ba929325247b08f6d080e3daa4a4c9491ef20fec7b34949880225224a8c9f717d20b5c5fb494f87b2549467a494d85420acc5ac494987fa3d924a0c5b909ed10c67e184311e7924fe343813d10ca4a2c7af45098a6609bc18785088ea304bc3a848c1815a1822424c337118121162be80b31089064e1bc8849032524f636a88fe81630a7c05840418b3a01020c9c59d0af6199c1bc88b5032524de7d18ea102be3dfa49acfad2cde584472a4481890258e4206840321e124b62df9026924b408471e93471ff9246e2a693d292130cc450e8aa7233a2b0a47fc38105f123a600a841e917312fc9a748b1a5be0f7a445d2f1239121d62c1878c90b73e3471d815f1e9121262ce91da83930e040e4885a898f131c424815f02da3e2a424ce3702c6389a422c66711d252a241cc60f09b120aea09958f0cf9207631a829f0d1d204e2be8d588fd70d74445467da99a0f6c8d180de883b1604ace94dc814b090405b80a5083a19f2384c84529710bd61c7887482ef05dc29e82f48b2735ec12644a7aa7609321a6c52110710c761958708859b1ce44ba4055834e0abc15286d68047008c02a81a59b0603a41cd8001094d0626000873a80ab000439d869b11f6008c00080192bd6025402a9119031251148af418987fa1a9420290eb2276458c6958eaa80ab015491892370eca457c35291628047008c47d834c81df1efc06ec29f10ed008e000874104e20e8407482cd0f062144077823f050a30b4912802308ea44d4352912f011e4772011c24b0032063407d8421017e5a94111924f0b263cc48868efd1d42016c04b802301ba02d2077c0010e820b340c4824500021e0c8fb80e9034a360c1da80ef017a0434458808910350b3600c831d244a0c7416680010e82207488c8d6d03ce1fac0d383e5055e204a40ec68b0fd7043c15486fa884b1cec21247698ed21faa1a6c69b06991fae441829f0dad1da614a82a90af1037606e87688b271a9488986a5080a3a9a1a6c0010e8240c21a0d10f0d4a442a0c4c8b70d0611d489a4019803206241a68019085e07141c9839f029e4a6c5df80cf068200641cf929b081e10bc1da81c508e6075c40e829b1581) (ReplayFast.packedGroup 6 0x469c05381270cba1aec136874e81830e3c31b87b522fa47bc3db877d01d602c41d183850cf652e406681f3000603040e1923d2576536c53941f385ca050c34e867b070a01c453981f317da19f42bb964d08a907ce0be859f23920e1491f872d0d96106c20c801f00ba1bb40dd4191832203ac05881f30566263a0f9c1e7073a02c41c783a31af618dc06687b502b245f434891ef172e0a4c5f34191816247f2075c0b123fa58242ce838f073a193c0f380eb06c61ed48c2917d051e064463d8357274103ae19282a9160102c607d82a901d60d941b481f3163a02c41978325153a193c58041f386d20d941b5838f2c1258843da83a506420abc17181f286d30d9414f80eb01f606c45b0436580320d9414f8a4486cb00640758a71055228cc1c78a7312760abc0679603143d03ae1b580eb0d160cc438e40eb855201c400c8b1f14e602fcb44829f16c6137cb10929101d62fcc3da87d5172d0b9617284c907460462172c2e52a760d92172c0010ab20db4172881486cb00042ac880f09ba0e8c10c802a86c755849f68369160106c619880b0829316741ca918522fa562439994df028a1b940dd80cc828f2da45e3805713f503ae42a8789245500ae1b6838f074a1ed48be91970b3a46146a381b10f6e462c3be821524d2469c62385f50d7a00ac2cd8149028e025c373865101d50d1e919800d001e13020b2c7df02ca17321a1c5570b850ca60968750864f3e647ca83fd1f2d0c164ac8890860309d448f42fda8265a12172c5950dd20cc417a42d98a660a62152c3dd2d920f6a146c275042a2e7a145d46d0045087e07681a483a3163443b41a583a2069410f87730eb6163c145871306fe1dcc1d686170b950a2e0e881a51301087e0e881a512e9074610c887300161ed48be95970b4506963a181d1043e225c8b987cf0e7656d42e581a5054a1c4a10fc1d108c61f3a0e8c21f10e60dac10c81d105ea1ba41e8427f86f6162a10fd1730ee60cac10f85a323aa215c3ab953b049a1484385863f0336172a10fc6e9094d084636a963280f70b0c03d420186da0ddc36b41f586e20dac39441d18b32168a051c0a306c5069639c800103ea069410882b10ee5069639c8001056206949c181d0834b1ce4000865d04020dfc1d381a50f9e0a6c44b845322fd084639c800106fe1cbc2c3813d025a3d3436382b1106907d639c800106fe1c7c15885cb2b4608fc0e8c29b112d069600083852bda172c1cb83ab0ee60caca9d827b0dd2152c01683930602053444b419b867202543e195ec831f1a8480441858ba6589208dc13d02dd02ce462931080af03a41cc950928da046c37281a5016616042398057030a0c2418081f5019e01b41088863031e34541528a2a831f345451f41858166015c0748473034a063c1cc950928da046c372917327060eac1b7836523aa215442b877d0eae061451f8aa5065211243638b3b25be1c520c2c47303360cac09686631f4d02ce1cc80e9030a06940c7950928da046c372917306560e641d5834727061a0c09681d1150a28fc2a980b31eb63b8c152803f14561b7463841d187320eac1b293830d060744ada8fd90af622741528b2e830b06940c7839901d25424a36811b0dca0ce40c28a2b15ba0dc4096857b03a106160d2811b06120ce40c7839901d25424372917306e204b40c28c7b03a2215468a917f0af61df40678683165e060c16c8dbc830b18fc1cc80e92a1251b42f5811b06120ce407483992a1251b48b9837d23e225b40c292eb23ba041c96f86fc83a331ec0d7d5ab10a906960c786c501d20e64a84811b034a16042398057035e0c2418081f500da0844431821f03a2189c3b285e6843f03a40d2847325be0a32108c3990c5a4bac3c1885129ce11b41d48c5083eb0a144ad8288835f0e6407483ab06924e0c02b84732a12046c0d792eb050e07d40e8c6ef0ba61d8c32285e6835f0e6407483ab069225a41a3938308e609140c7946d02361b948b9859f25be5374297801b03ae045408880cf0f0219749368843230a45f4a25821080af046c1cc8056834b0e6408d81a500af079c19c95ed266a0d2462994f5035e1e0c9358056834b046c1cc81d106fa08fc9c1896906120b0c14381a50f060c120e8c18f0d8a03a4a36811b0dca0744194881324da210c8be821e83a303a408d86e528da063c0e8821f98f608468ea87ae83a31b141b9885510ae462c3ab8d3505ca1c1c54f41a587320a1c482936c831f45cc0d280e928da063c1cc811b0672286c180830903a20ea41528a2f23e225b43c188510c5a01b42368c5083a345cc1cc94af07620d240e88286834b046c372917301d20e64a84818f0672069463d8855231645f41ba8321236a087c4228abe834b03a41cc950922e609fc11f8211034909fe08d818f06120e643368284831f45cc074839927065424a36811b0dca063c5308a2f236a210c8be91d514b1063e8b980e907320eac1a48365270654240c7821123ae087e3bd8843191e35f48da8ba7088a2ed2108cb0d04764ff4583418fa2e64e0c0c781a5a95a2c220c7d17301d20e641d583492a12046c372821f034a063c06792eb051506965dc866904fd03a60d2834301d106960d280e90afa0de48b980010eb620243c38573042222d210bc189012903a600080e90c320ce40f3811b0dca0e64af693350692)) (q (ReplayFast.packedGroup 6 0x36694891fa81af017403e87a7013e035c28985331786165437487f1028a052c6bb8a6281af034c35d809f00fa017400c89e50f4e035c5e38bbf0b320aac58783852392136422f8bbd188619742bd84170e91035e36280d380fa01743d3809f01a6035c299815929b617c435592f6809f0cac29086e90b2a013a06bc07d00ba2f0c29086e90b2a035c5c38371025a0cac02740d780fa017406b8bc7013e1b5480c807d00ba035c5e38bc30dd216543d380d30b42027c28980d90b7e0e7c0ce81450fe22e1c36a900c81b3017403e87a7013e144c06b8bc70dd2165406985a110162e1c3f881451065034e02e807d0032034c53140d781ae017403e87a7013e03640758bc281b301f48d3884322fa01c42be837900ba00644f281e3277e298c5a9817d0f361d6c0608b0e81af017403e801913ca310c361409f80fa017406c870f00fa01745e080e91786035c531817d003227940d48b87013e2c3c94891fe813f01f402e80d714c62f0400c87a701d22f0c0d48b870e1e0e0c69f82bb0a2e04bc1cf85a10aee279412595230ef61dfc3fd85050fc6524c0a28ac103420cdc638809f03ee0922074c05d00fa035ca9d8a6281b32f1c03e805d27fa2f0206bc07d00ba0064069c9e50f7a2efa00cc05d00fa03ec00c80d701a62f1a06bc07d00ba006453180d7295a2f0a06bc07d00ba03645de80d7177d036603e805d0f4e036400c8a63072a2efc8f7919d10aa2d4c3be84df161e318496f8bc081af01f402e801901ae298a06cc07d00ba006453187a708e62efc5de80d78956105c2c8883d16a6033c0048b0e81a715f41bc807d00ba298c4948bbf232a460c345885501b2035c9708d590cd21ae203ec0e901a6051c03e80eb05c64b7a03ed17302ee06440d981c913ae34c458089210c962adc37b807c83230724adc817781d2034c2d081df0532144c6cf81912d6e05140f98b9f06561ba40bb41f381d2034c6cf81df003247842d08299028e0e6c0be837b06764f546f48071057659ca0efc0e901a6367c1cd81c903be2fac2bd8ce9173e45d456b83590c96006403e89fa83bf03a40698d9f039256e462380a703660c1403a81df13ae27cc47c94a929c2271a0efc1c901a656e41cd933f172a45d41588acc83670064069414781d2034c2d081c9028e15d40d9853705322fa499f801913ed06cea9d80d2828f051c07480d31b3e0e6c0e48bf718c2228c59280a711f245d45b4829b15ad051e07480d31b3e1a1c13a813d03e5034e0748c95039203a406983712b7233a4adb812d065615ec5fb818317d6029c0a3825d164a0df40ef8b69073208fc900850f04ca06cc47282b705a61eb43bc82d9111e167c917850883bf051c9e4828e828f072406995b919d215ec5f595b717ee0cac096828f01d201740a3839101d654045fd40d383be0a3c0e480e9051a2e7c06989d700ae2d145cb80db0545034e0ef81c9173e0a3414780e9172e034c151cd150dd208ec5cd41df851e077c15181c9072e0cd432991c517ee318459241df81d21fd40ef42a3851e25d419a83970ca603a439c82cd05462faa166c0e90e72072464791c516490a8e0748739295a03ac5fd428f851e29ec0e495b914aa0dec62380a7054629141cc8057131e34b4519957d047e4804b4482db04c90a8e0e4828f14f656e452a8397066a471414a8a32851f07240748739051e29544058a7518c228cc2fc81de851f03a439c81c906e233a4096857b030629c40a18a330156263c02b81de839303a414781c90546367c52a80e9059a0722151c28f0ef64614151805705ca275ca678b9685cb1df42eb42a38392077e074873906b50726147877b22fa07240ef82a305ca295453991ef0772525a172c28f0ef646143be80e9124e08ec2eb8b9a85470724147877d03be4ff453a85d71731077e0e4828f0efa2e7c2eb8a7a839354ec00c877b0ff603a40c896b7028a1f8c0e4857f0b0225420e4c0e90ef60a3c0c886e92d6e051429087fb0b2a139c23f802d06260c2c0c2917d277e053c03881df0b420e6ca088cad02fa1e1442792b30ace2174050801b039237a420c83d7270619fc22a82a31b2e248c13f80b2839316841cd94112d6e053c65680a100360f0c5a28b6903921d7c93441df81d20064a8f80e900321dec14796b7028a1e14427877f0a0a1fec8be82e50a262174a35807511ee25d43748595173e275c01684e70ada0c4c24291a724d21eec9df8fcd0d82194430d81de85cb03a42d0829905c7006423b428f851e03a43bf85052b7a0b643ab825b0d76367c171877b22fa4614493919517dd0b8e1d78a7685b303a45fd8521120e05140a596b714f50a3e3c2884f0ef645f4074828f0e7246fca9d8a7b232a2fca147c2c5060251ac07441f391763d320edc0ad2ac903a60ed84c90032203c000855901d2124c3ad849b06f60cd415d8c770f12496c27141db81f60f3c0ed875b0ab1076e1bf95ed056216b20c8c01900e903ae2cf82d881834a445c3407d812601f471c40b1866e076a02ec2af0162017415989a280bb0e3c0c880eb0c6e1ed43db917d0efa47bc060836b00e202c41c782e5074629cc4fa8b1f18de548c0558bed0a7a060c39981270dca017437480cc80bb16840be923f091214cc0dd841b243e0f5c02e40c181820e3c31b87b522fa47bc3db918b0efa2fcc623821524d2) (q (ReplayFast.packedGroup 6 0x12a136c501076d09262aa802500021b8c0f9c71f0b85009600080e108e61b8c1c2870f0b7e16cc908865d0ce219dc0108077095e499401286df047e0ba43a640778caa107c050810c804b1b8c1c280e1000216fc908865d004211cc6a985b300321c3c01283510482251c3f5809b095e4994949810d033a03e4037865a804b1b8c1c280e1000216fc908865d004219c42398d530b661c3c0f987930492041c32a802512825b2c181807684931b8c1c280e1000216fc908865d004219c42d984730e1e099408682e9091e20342b341f3803207cc13287d3186215020f9c65d0042195413641e3801e48ccb5a40e782160ecc13240e18546000407083850e1e039c0b181e303e608fc3c7865d00421d9c124871f051e37c49ca864c851f039c0f181f3047e1e3c124871f02c61c3c1c2865d00421d9c00092df0546038414780192712192c48e82990eee142a124c16303c607cc11f870f070a039c3c7865d00421d9c40587771fa507ce34d81e30c960b320f1c00101ce4b7c15180e1070a02240ef81e30b8e37c4368871f03e61a6c1248d430bcd09269c48019155207848f5822b26fe099a0f9c00101c2078c48d86e301ce0e14151808903be132c6f886d50bde56ca0f1c0e10112021c0f185ef05a5078e07080e703e6000434d82b7070a0a8c04481df010e1b8c808871f051e078c012824904c90ade070838504ce09260f082cc83e70384043808905461b8c00083850e1e08fc120895d091a1fac2da85a1242203e404d811083631a6c1664163992a0002073c6e30002039c39c831881cf000437183850e1e0adc2e0855b02c6039c0d8823f0ece1b8c166878d0c8a4fbc31387e68363039c0b18001056e1b8c2e0859f25660a8c070807901f60b343c693470c8a189c01681cf070e06c414d82af16b5073e12481f281cf058c16683850002038415186e3056e17042cf8163129e073c959824b0f1a47ac6a1822b063614fc9c480e70031073e16681e1045648f4209828882c7000407082b70dc617042cf878302c6021c984801924d62aa20b1c00101c20a8c3c183e1070a0adc37192b30b82167c0b181cf2b2a02420e7c0010dc64acc2e0859f039d058e01c8162856f0a8c00080e10dc60e1438785370b3e0adc166869b051608fc16a82db017600ec0fa811085b725a404842d9800e003c04842d58112021c16182d30f261244aa542d3804a1c6c08842b78002167c15180e10dc60e14387878d0c9607843218089010e17643c982b6859b23ac80342b7804a245a151c0e10002347c445858485331b8c1c2872f01c20a8c14c803b12790a8e13088fe853304444a5845c851f00042da865d00421c3c258934b0dd61954146c0a1022109d6b44864b03c20224043826512ba251c3c9826d895e14da12ec6eb04d5039e298863d223608ac11880e6849f04f4b3087eb2379084619680091211083eb4486e3070a1c3c00a848d1191073e00086e30b8e246c39c84cb039e083c1578ae3295a28920e7c20f158a2f6c0e78a68841f14ac61e41cf8666073a0f9c01d121a19e4b3a878b0a0a1484198817882c702ec044803b007a16a413280192712192c11f856f064e1a6c0b18249223d065e19583311686294c5c584ab1711059e0b3820f117a3e52070c0e10dc607cc0f6878d186a07cc07080e481cf3eb479490ef20ee5b4486340e5876e0062070c11301c2039c08a85ef004903860f9858500021b8c38782110a6633fc06b878d0c861764072806b0a7e16840708197022a107c8dd802481cb1b8c0f980d70f1a000410886430bb2161438780e50586093c2d080e1033a045420f834f004a4d2ca60424f8a66093a072c001042214cc072824f8d36402c7c482498cf2052c486421183e6084400b8249049e118407c806f027600641768f8902be38d2127c0b70229092600a800f01f1084600080e1022a02ec25041f780021ce404a41f5817607d20f9c1f3022907d691e801683e707cc1c286e3264a1cba0f9c60f022a02fc05d83dc83db0f1400c4137826e08420d8ca2715b206c456341e3891a13420efd2f310720f720eac6e30b06087a08ec55d0922235400d40eb807601a408e80eb0382024208ec5bf128503ae1fa85cf0076075411685db2712167c034934728c25a2407585c103be078c08e85cf0bb61b841e340eb8b7a044407541e38afe12240dd86dd0995077e02f923b282610cc91f411d870a00ec0ea81df0e3e1b7c13581bb11e604744ae41df845a0f1a0e4c019110a3fca0d9c3e5003106a615582b10cdd06463ad8876830f18f400c417781da05dc158819b0d9905de07681f50e5205dc40482192b6215ca0bbc0ed0e5235eca9d8736828f1ba41264135826a3b541288eea826b093c129904e81d748dc0f640838106006206cc4810031035e3fe801881a7169c00c40c18796006204fc4eb0a8613a203ec59702690176298801980ba01f45df80d300fa017406b8b87013e00644f280d9161e030416a87cd0e79036603e805d00320aac4f240c180fa017400c89e50f7a298c0be807101ae0302069c07d00ba035c5c380d30d76027c00c89e510162f1c1bc857d1a5a2c3c06c88550efa462c0c38c4724d2049c053865d04da0ac456040d980fa017404f80d7170e202c5e3801913ca2efc3de8a6302fa34b4587807101b247ba074c4ad1125) (ReplayFast.packedGroup 6 0x1c84418413b8cf61baa09cd3892d3207b209bc29505522d6a090c46f0a8a11aa08fc9630c3104760fd85b11485046e15782a9053e2a5a075c5290031039e90882270e4d038613d80cd2a1a01d204dc9570acd01fe34585a4808b01fc00c403984c21a02012c331095100261c2870f00021b8c070847302c60094085810900124e2403483f50b3e17643c980450b8603ac13485e104ca1c7c12087eb12ba005428080390ec20cf40b4404580020384012800907ea173c2ed938900d2042cb4484730dc60e1438785bf09e614cc39589470dbe50dc8de809080131c3c1c286e3000203842398025001216fc39592110ce2026c23985b3021609d42df81c8802b0224043801a80130384012810900024adc012800101c20e14239809b00320024043864b01cd00260708025001200540228cc10072042c048811b057a146208dc00101c211cc1c280250012005404d804519820064ad9848d08be046c6a180e68237039c81b822b0635039e298882c802b0e14371800101c200542db872b0012009402284730136042c03c8163003204f4177923d0d36073c80b8fed07f63ff200ac025001200e400086e30b8604ec070802502165a2400084730dc60e143878015023e2322022c025001200e4070810b000211cc371870f0b3e0114aca824f0121011600080e1004a1b8c2cf85c3070a11cc04d810b118e219c10788228013058c00c80450a62002434d801d202d011600080e108e600941c2809b0212042c00c80450a6204e2022c1370002038401286e301ce167c022838508e60424085870f0012048408d8089010e08b408e87eb04c9002607080250212002209bc00101c211cc01283850136042408580190a5204dc09cc01925360d4413281e1105904de00080e1004a11cc00c8529070a026c0908d431059048600080e108e6009437180e70b3e042cb4481090e1e05a403281210112047409b8507061e0c4414b4121800203842398025070a026c084816300320844325850a82370abc14f8aae81cf046c00080e108e6009437181650b8616841c2872b008a026c0848019009604e4090884901ce0d440b98233045640dc18b4173929205cc28f851a81cf038401286e3070a1cac00084730136042cb44801904ca039c14b823106220ef4416416580020384012810902364adc0128065000203842db810b2d12042423986e3070a1c3c02585a9002a048c09b825c827301940ca41378fd6048c4ae411b804a00640b48d430c7a14c4809404580020384012838508e6026c084810b0dc60114267826311e61c7c134804b076605a204dc03d03bd012e03292b702b9011690885c31a564eb2012c045004a012c912944129220c6a025c6e3070a00040708473004a012c0b788d301c901de38d828880970114012800101c211cc37183850e1e16fc2d992110e561974338802100ee159c25792652526125408f8164808b009400080e108e61b8c1c2870f0b3e01142df853324221cac32e867100421e4c03b894102ca1e6409d80bb053209941a888c2808b00042cf802501c211cc37183850e1e0114244845f0fd6092436a891d009622840f995a28097006428391eb0b4d0116371800101c20e14239894f0b3e00643878045002a003c3c988690ba217644aa86430b4d0116000859f0dc6170c0128385023605bc09d80bb008a08dc38f8800804b000407084730dc60e1438780250e5e1cac32e86710cee16dc01080770ace012c4a785bf013604e42db801903c604ec09b80bb053209941a8826d0339078e00c826d098d04e6b18828e8137047c09184c68097000407083850dc6009439585b70e5e1974010870f08e619c403b85670b7e1234025891d099e04dc04d8264826f0b9ca19409b817604e419b92cb0c961ec2025c6e3070a0094397800101c21cac2db865d00421c3c239867100ee159c24587ef0cee1dac2df8163047e026c12c810d0fa6012c97988d3026e07d434d801901f60cf40f781e3121a147c43e81c483c710c480b8e3d1ffa07f47da404b8b7e0392012c00101c2006423986e3070a0094025824904861b54135859f0b4216dc90881e3047e026c12c810d0fa607d40ef96b483c716dc2d0859f003211cc48e84cb0532078c09c4299808a07d43d5426b8096092412186d5004a000407084730dc60e1438787eb123a132c135865d0ce200842b3841f000a238a135c04b0dc6009412482430002038423983850e1e1fac48e84cb0daa00643c7826b04ce08bc05b80bb0b4e0a8c14c923285470a8c2ec83ef0f26006a151d2310533003c09c42498002038423986e3070a1c3c33b86112422099c2db87ea84871b8c00080e1070a11cc4a780250486167c147953705d60924072428f8032190c1f885a684871b8c00080e108e6012c012870f0fd6090c2b385c30002038423983850e3e09ac13380b705d2505420f42438002038423986e30e1e1fac1c2894f00320d4c1619689004219741338d5b2b4208bca9b86df1b360fc435782c88097000407084730e1e15542ae85610096130c1dd404b80960094072404b80961ac40128163244a0a3c36f824306790a3e24484b70493510426342438dc61e34408404b81c20004371838504921ac42b08555004a0064239870f0daa0d7c16e82eb05d21b4c13383510482090c66388490c96169c1a383ef0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x108423b80c10c0a180430185cf0202031c64f84d9068a0d243c182870d91031e215842108ee369406380c907fd031e17d9231018e03f2080ce8908025a6417d923110ce3cac06381010e7e26ea05bc3370466181c30286010c0602dc7d681510002049c0a088d1099e061420082bd0cce1c620c2c001265e1cec4874141a2660eec3508551226d049e30186010c0a08cc05b86071f5a054409381410309062e2e78770830b000419084010776109c21586670e320b3c0c5877d0f6e002c19c87be82a3181c05b8fad030a030411986050c02180c433815108020eec333866b05ce04f415e42e7976a002458342bd879e0b441088e2082a302dc0a0c2330b9e0f9205bc185084202dc0a88140853b16f43d94141846611d430086050c06173c433923127fe050442d41518466108405b829d27ee061406086050c02180c333866b08ea219c59d8c0d02a20b9c151429da7ee173c004895f246102de0c280c1084208a430286010c060a7433580b70002002464f84d910ce2c541a283490f060a7c1438af6816f10840c2829d0cd6199c06086070c0a1804301847510ce2cec6068c6304ae02ec05b88cf057a0b9e21084ab011e2dfa14ec2330c0a18042018474834700042df93a8830b08a411986010c06173c0fc818500024ea40d1829d0b7e0fc41b2429d84661dc420041a38b9e174c377800901821084302842b0cd6197c0d1829d05ce3bdcb3f8840853b180c30080012752173c2df83f10f061a848a981fd222d068e301860100024ea430386050b9e1a841b381a31f5a16fc1f8878320b207f482841a38c4200042e785ed034601443c8919f00220a7435483c30b7e0fc43c1915109ae44521e1cf9d243a0eea1b3c5cf07e21e0c1fd41858c0a180419c873d080a03ec33381c50e7a08a419086390d420a7c1e18185116e0d9c37488dd07a9061631c92ef03090f0e2e885cf0d2e0f0c5c1440584665a641be440386ca16fc1be4401a1e6084474443ff9c16084477343fd9c6a08447fa436586ca39f40fe8e9487f7396c108907487cf414c1088e4e87cb0bec0894085810a2c421f0c3130b7e09b21eaca9305162e0a1b7c36f180a19ac59b43d1839a12d41adc5cf06b6003491842f985f20cf21e7cf6905a243da1e5c21122190f1e06090c8878b084487a43c38dd206168af9167030a47aa1dec0d325e60e9a1ddd0f71d1a084486743b784923a221dad0d9218208b473843b38dd252e4a3c8704875f1c7ca2943a7874e0ebc11382371d290ebe73e81f521fd0e9e74e9141045a44221c9ce3b1fd608447fd43919c863fcc1c3c21120050df67539113042243a21b9c3731d2a39bc1218e9c86e70dcc86b81f521bd0dce124801922810dbe3348667164d028e051856686d30da473e8e9503fa39ba1b4c36521ae08b485f43658032084487f43638632437a0cecfad2ae600d4734414f8b4253741cf83b5033a14dc0a7827c86c308dc71a435b8ba20f5420f4359830e409a172c2e51c690d5e88e90f307ee3e6a1a8ce37044e38ca176ce3905da38da054c0a901f10d3e4ba80ef01621da21a3d19d0b55043e00087bf2952210c90b8515021d0d0e0c382410e150cb600081a4864f06cc4a9412d825a05da04fc1b30482027a0bcc04502f10c9602e870c8633090c0fe910886273fd47f2820f200d0b1e748821121f50996239853f022506d648981b484431ef4151406d873208fc1be92bd10c6562c036961723a209941638220861f0d1499c43038c12169436683030bd10c161ce823f287100ae198802a8607519c0ed43019c6207f474142f59d42090c73a42ef9ce2090c74f42ed848638c2175ce3303fa38c2174cee51de6090c77840818102390a173d0d121f2084474742db813a0b6a172d00704923f9216ec2dd1c6238e41078e3285c70aac15986d685c31adc377419183221f4216ec2dd1fd208447fc42dd846e09247f142db886e107a16ac59f247d03ce07a80f300d65ada0c4c18908f50b4e9c48cff0225021604282b3136d0b260a487b4810b0cc41d1800b0f6a45f414f8085146a465459342c38b6612ba15bcca1274637d490a42a3856e29a41518a3912420b0a151c2a305562652161ca2505460ac44ca42a3854628e415b82c314d10a8e00482a314d2015c52582c905362892164c0090546248453442c3852a015c52542bd80122a3c40c865d0cce29fc2398360856f16bc151800905662652151ca8f071e0aa451c829f149608fc15982af132a289404780bf237a4dd452d4299a332198214bc241052d0a3e0d2859f049a27a42d0898d051e144c14bc1b30a4d0a3e0d289e90d16167c12686e904ea06942cf8241049909d62cf85250b6e20fa136c26d1ff2404c0fe8fe884db09b411382431fc509b67fb820f1fcd09ae7858f0703fa3c12131c57f186d09762a7834283c711cc2e394dd0aaa16040f188ef0e3e1334a664259830e404a127c5950dd20bd200cc4090031092620580188487101c00c408181020062120c51d003108de2028018845b100c00c422788020062108c3ff0031083e1fe801883fb0fec00c41fb87ce00620fac40d003107ce320801883df197417041e388e610720efc383105507562cf8508839f0e3c384405980b21872042c085004507160ab89f0832b181493c4173885e008a0b4c1c5004505960ea966882c7) (ReplayFast.packedGroup 6 0x1cf2008c0110c0e18140fc92ef03ba1e7435092391fda21847da40118b9e07640068607046a0fd4302860105563fac7fd96d11f6500360088601001a08a47e340118c061804006902901be07e42f686030c02181c1198033001a4ffc0928229009a02dc063802900220f4c3e0919f19ae18840b340118c0200cc06f800d27fe173c9188497094a0044aca8f388023037c252849703f217b430186010c0e08cc019800d27fe0494114804d0b9e48c405b80c700220504aca8f5480231e448cf801102cf40ac6599014828300a42f68914818f392c7148ea51d2a00d4659902b00221e749079239122a0f4a05bc5ed0032392c72c8ea5006a127c1e987c1233e0772006c04d01be08a4119860703f200347158e2d10c246840ee400d818e003430380b702a23ee205bc0df0052031c0fc88610f221e5c8cf87c7009a037c006822903f207747e685bf016d031e06f80330ba2031c00c86a12546405a063c0df0466181c30185ed03f238ac71b8e3f093e00d443087970f8e068a026c0df00664fdc02680191e1600cc0a093f704523c0435080c682834fdc3008f0e818f00cc02680df27ee181c659814104aa3c6479982510bfd013606f803327ee08a411986070c02180c2e785ed03f2384c7088e151c2e00d443087910f2e467c3e39231024a01341e992ff093e050406340df8066181430085d11fd61a849518fec8067037c30280330466399c300860702ce42fc0fc9047004e21ac3c8919f11124bbc860418983120ad206fc6010c0a08cc01980df1cde1a849778e7081bf08b40de8605001a00cc0f4800d0c02180c0df80df00020dfc1c282e3034906fe39d81bd806608cc3028e75218a1804302803321d200cc303860520961804302803302ce07e4013886b0f22467c669888904e209548754167845241a411486a125de41aa019c2290c0200cc108816720e61a84977907482cf059c0198211001a4bbc495803302ce00a410886070c0207e40df879d1112443c0de87970f8e02da0dfc167006600a490780b6837b2184350905082cf00cc1088019045208cc303860103f20d94837904d10c21e448cf888925de4402019c2330c0e180430185ed03f200cc7238e811cfa00d443087970f8e059c73c849f034704941e941678466181c0198e4703f2180473e88610f2e1f1c01a800d016e16fc74140b7801a17b405b4033801a08a411986070c0217b40fc81fd0066059c72b8e451cb200d443087970f8e02dc1198229001a16fc72f40b78a76125c23d80b707a500ce3e087910066181c30085ed03f204940d18035037a0f4c16284970279068e1198e4b0d424bbc726416783f2181c119806103fa467c66992ff04e2095472680c7806a003411986010bda07e412a8e971d4621843cb87c7024a0f4c24b853b0b7e3aaa019c2290466181c300860303f2059c01980c707ce3a0472e8ea510d64a7c3c8919f19a64bfc13882551d51059e70f8e1d1c36388c030803510d61e448cf8cd325fe09c412a8e24818f059c252800d0466181c3008e471cfa0b4412880c7037d059e2528033045208cc30385ed03f204941e987c10f92467c3a986471c8a018466992ff04e209547264125801a031e21080b708ed00c603083ec801b08a411986070c0a18040fc8fad033a031c15e886b0f22467c0d181f90c0a08cc11486071f5a00c409280c70c060eec0ce8601057a21ac3c8919f02ce1e5c3e382111ed217ec022800c82cf39a483390b91112334c0c490cc818f00c409282330c0a4cbc0638e691ec6057c7ca40c780620f8c09285130c02173c0b380c706ae057c7b840c7845200c49978167024a181c1198605033a3eb430185ed03f221ac12887970f8e011400683d3092e14dc27c82cf094a031a167cf5711ce3dd2006c0b7001a06920b3c031024a181c1198fad0c02180c7448e8d1c42094416884a5037e02dc0068177034900c630382330c0a06747d682290c02180c2f681f9059e059c01882e71d123a14435849f0f2e1f1c1e980b7001a06943508e8b285a1b3a173c167059e006483b911d10d61e448cf8889223e50b40ee8f2882cf0b3c86390cb1cd2419c43582510f22467c44490cd285a3c9466b862101d643441fc8166859f0b3c8638e69045a42e2167c2cf0032084487742cf9cee07f474242bd8802432a092c229024a08cc30086050c0e06747d681f9057a3a2448181a2857b3f9420082110d424bbc87a4287a0ce084483641bb878a43320d1ce691cee39540808cd3031309c412a412583124cbc30382330c0a06747d682290b9e07e409284212d3248c465981a30b9e17b429d849703760aac3b881a4837749cc3cb87c707a639a483388e721a1068e0dd9594824b01c467c85d10b9e04920c4c4bb0a7616ec8084185a752068c23d41518b7e06220a0d3f704524bbc14440df8002037c23e412789fe5242063c15f1f3900c674680192241003605b8421045208cc303860103f211dc7d680c7049634dc48080510f22467c018800d25de0402006c5d10b9e5a64918859f001a107c27985c0824b5a6491896cd09e500c61198229016e031c43a857f084202dc23b86030c0a08cc2e78257018a48c41dd81f90c0e3eb412580510f22467c1148601020209540928381061e4a2c01888068203040473b8e55279e3a2a080c211078a222483640c78c0e)) (q (ReplayFast.packedGroup 6 0x129a0c4d59509a505ae345911880fb01f44d98331137205062cc81358d160dac8e7412585924fb203ec07d13820e5c063c37f2a0e069203ec07d049a54ec4c386530eb626c203ecd7b136601f48b989b080fb0cac29080c7034a04944e08d9f00fa261a092c0c706560d32063c1a50d761b1412d89c0815b02b40558b268147017441b404f86461e1a011c1250046031c0d280a311ea0dfc2c3872f0d7605dc09683712a76013c0704125824a008c09a81a9034904d6092865d0046087c0d29605257e0ac418141258336031e01187d68147008c10f813d065254ec1c58534810b049486e80c71d35018603085bf0109026e051809a8257438c1e58ea08073183401c411d8b024dca079c11d0c95037e06f80f30c4a0476000864281e7192c06fd37b1fd6407c1078ffa810b432c893820f21e50186030831906c6089c85f4061a1ae450410790fe80b343ac88c82111d5500367f581fd1ff500063028601000200341159225057a4bbc350803480a30ff47f2403583763a2a006c60700023eb400686050c02180c2e781f900a24274865913320f600d49fd8791233e01841fa82fb1e561e0c02c4061801a00043008051213a180c89986071f5a07e430290cb006a4fec3c8919f20f643cc0308cd325fe021202cc0591d16427c64c8019227232cc88f40b7850e395204cc6a121e901460fc85ed0c061804302800d0002181c7d6825100a21e448cf85cf046a0fd43c189610d4243d4669907c80a301440dc96af2115021613882552261018e16390d280a300d4028856327f609448994029a116424c1088e6480231a8488c908920be43ac3e28f3480030044014800080671a848aa911903fa43aa014d2ef004f1a8481840118022018c0d28477004e08ac00686070c0a180430185bf016e00cc04286030c021814303800d0022009c115806308ee06942df80b7005200ce0d285810066026497780df0b9206944dc89af130e0a5c79780e101d6219c4dd40b78022018c0d285bf08ee160400080270456003430286010c06092c33480b701e6096c019809925de3cbc4e940f3849608ac042c085034902de0d280eb048203844338a0f0e72021602686c880c7018c000800d010a07dc39d85bf0d424bbc050c05d202d021603180270216095c04381090002173c1fa822b0c0e18143008603107611cc2df80df1bda0214050816509b20c3c977811d072a09acb15893905262bba050c0850b7e028402e81e88143154c21580c10256219c26781eb258a09040a58eb680c7009c08480010b9e0fd4115800d0c0e181404a806304324244079909680c7009c00680950216095c08480010b9e0fd411586070c0a180430185ed03f211cc9d48063014202dc0798135207a3b6c78d86230856094c017879e826b0b2c12881b9010a24643c8842b03f6467c7708cd71d6503ce83290450f8a3c8a05bc135010a10ac77740a188e64ea404a810b218a028412882531da502860428919036607ac433812b01d60892031cdc5010a43b42158edf1d623bb43e28ed88003173c01383f50022003430086030002018c8888ccf03fa45342df916480c71804302800d0022009c11585cf07ea000403180a1012a16fc01992ef0a72452c88781fd21c90286115800d0c0e181430081090216028404a40638c0618043028607001a0044013822b0b9e0fd400080b702ca4ea443a804d0d9211cc084810b01be065c03140b78c0218140068011004e173c1fa8001016e425484681fd214616fc85840b78c02009c115873d016e421c138827704aa458a05bc6010c0a181c013822b0b9e0fd40fc908721d2444c82e819f19a502862df8ded00ba435c82b90ff1e5a5b448404063a0c6425484690431e421194b684001834a000410b8745043242c2013c6050c0202849128393002202dc0d286010c0e11d4b52800d0c0a180c0fc8063004e03cc739904904a222340b59156804f069400090911cc240fc3a2802710d61a8412883a30f2a423c3d2818881e70004303860501e61c44128873b209503ce00686070c0619a4362878704321cec9e54063802202dc0d286010c0e11d4b52842100020284912800d0c0a180c2f681f901e6068c03181bd028239220dec25111b606f20d1c0a102a2068a0ded20510c1068e91281bc816f02dc2df80a1244a18140d181bd870e390a0d1c513044902de05092250c0a02da0a0c2112099026601980988023181400881a3037a03ec23d8fcd244a04940a041bd834600441158fcc8347004407d847b0c0a173c2df81a304560fd47e18fbf03fa3ef20d1c5bf03463f0c71680191f79068e2df9225016d03ce00c851300c607f424f8e472d46398a05bc0b71c6e08941088ff6816f0bac00c822d1fc5018e05b8062814300342e788be8133160407980a1013211620cfc0351901059e2d492708283390c1c38224824b0c041168019218902de05b8e7303fa3a02063c211220d02de11680192185018e86d910304223a62008c1d9001a181c30286010c06004406381d9046a3c5407d847b08ee160403180b70b42170c47884d32b062172063c5cf001a181c11a83f501f611ec30285bf018e09aa06fccad033e136439e40c7801a181c11a80fb113203ec006860108f6180c019804c816f4aac91a8458809b4bbc39e84d9068a472a019c39907564bbc8e5402990ea) (q (ReplayFast.packedGroup 6 0x78e0f181da8237046c54d8295154d0476045877080270474009414f829e004a14ec29d00250b569098012859f4ea4009406180c2004a026c04d00250b2e1f0801285870b0c009427584ea004a164d6a700250ade15b801284c7098c00942c785aa004a132c26500250af627280128097012c00941498292004a0f1c1e300250ad690a8012854b4e8c009425d84ba004a14cc94100250a1e152801283ab0754009427d8ed6004a13cc8b1002509de13e801284e3246c009423b8476004a137d4dd002509ae214801284c31a4c009425f8bf2004a112c225002507a60f4801284b7177c00942578c62004a122c4a1002508d626c8012845309bc009416382c6004a113d18d00250886b5b8012843f096c0094219ad96004a10bd5090025085665680128403327c00941fba8d6004a0edd2d50025074696f80128387167c00941bf8b6a004a0d4c5b30025069e2998012834b15fc00941a18b42004a0c8c7390025060e239801282af171c009414d8b8a004a094c5c30025045e2e08012821f16f400940ff8b76004a077c5b90025038e2db801281bb160c00940d18b02004a057cff503fa3f92052cff5044e401a045cc55001222ba03dc63927c60dcc0fa869f05dd017e35290068083045ca664023a1a23a3c124912c8027004c06881a901a20cb402081910be6008c068832d068e15c202ac62f009f013c9184041808203740a64041866e0102027c0690d590106020917304f10106020838101a20694196804f048a038c052404f809e010406881a5047e0e744b492f900f5013e068804e8083010406881a500ae004e00980d1034a20ec1ac404f8732022a020c055009e008c44080d1065a010443b4055852a013a020c3770cd203448da857d250a12e442180af025204bc020404f91061bec02786d700461c04068832d0e22496c3c4877d231656e48d3821509461e1a027c3a3004601543b482a903ce1c04327804f00bd03761cb80d101170cb42124013802601fe31580f28027192c00980d10466000419686430c4a1cec03f834f0322074404a821880ff004c00082330c86067c216405f834e0372009c64b00260ce402f401380fe1da403f80d1065a03bc02f807f064203fc011810f0cba49a4421917d002615e48cc87d88027008c009808a821f06fc06881a5021e5a94117881c821f043c816829f0341043e01180d1034a15e43ec810f0f5101fe02f80ff01a20694196807f0c9608bc0ab96a5011d055e06881a5065a060c44681c30552055a0e1c0d10353015c0d2418380be060c19080d1034a015c0d3c0230e02080446e86d6830703fc03f8669205a0344196873a80ff008c068832d0cba060c30c866100fe5ab48cb41838c02034419681832c36076c33f4183a496581a02fc0d1034a06a40c1823500be069c0fd826104be070c086871b058222520fdc0d1065a5294ab681db8cae1fa20d3c73103523484068832d0e8206940c18235034e09840e18115021a37bc9fb88fb00b1074685a827720c9069e3988768830706a432e80ff0c72008c06881a5034e37d408681d103064e0c34784710531074606780230cc2034419686190cba18d49348843230a0fa20d3c1a901fe1cc40d380230cc218d41c680d1065a186432e81a50d664a143c480a7021a033c6ba85a48307060c0d4c6b50e6203440d2883b0c0e190c3128027804e40b20d0c0d1065a07420c1c0d1065a55aa07fc0d1065a1cec07f41778c521dc208fc00327250376068832d034a055c06e871906464c6c068832d01ba1c640d2815706460dac01185710b56047c30c919d0e3a13d40c8411f9b5a0376068832d034a055c06e82a911190376068832d034a055c08f83370046034419685710b56069406e9183055e1a120a6c21925a504b607b831282334c2c07bc03d0a5903b6044852c81a30344011811901f6581439d837f2bda0ac433040d1823203ecb0280d10e7604b40bb837f06e257b40d480fb2c0a1cec1bf95ed01da0ac40a688a70d1d03460c680fb04e2034434d88fb01ed053607d96050e861cec1bf839705620aac15095ed11821a3c3378183047e511a050c00913d62f4c11080a103422f2a050c6f9239219ec0fd80a10d360b7c0a640a1902e076c37c900b0b7e02820fdc13d0fda5054a9b86951e95068600489eb102e16845e985990df210442bd8b59074207ec5c68ce906e21dec437917d019e1eec0d0815917b507ee5e9800913d610445ac823f070a1c3c69f41db97a6205c00489eb070a160c0a192111796197437c859903b61f6c3f2917d0f0a308419f873483ef0aac4f541eba256433c121912083bb07d400c90e283b30bd474d41bf90761f5a0dec4f901ad06ee3c185e6837300040d1c19f1042190a0cfc64b000247aa0cdcdb71b7607d461c4197a462043439e80092cfd04960638193032e04944c94197834a5adc0a2953b049a45cc18e89da83270de469a884b105e1f8442192170cce15ec20b868b0b325324353820f08cd04961ca8192818f031c4ec819b032e264406389d9024a0cbc4d2864f053e2722092c19713220dac1d181a52ac21ed43db81490efa35f44ff40c7818e279c092842313fd04960d281971322031c09289e6818f0e5c3ad80c71405065ea9d824d033e27640d2819713ce5adc0a28d9f063a280a0cfc197033745cc4f341979af6) (ReplayFast.packedGroup 6 0x6dc039869b051616a4263885b02a212f40c282e6804f015400b864b016e034a00bd2ef00aa00fc0868183002e0a0c11c923b004e1834004401780aa00fc086818304aa0024013923b07ba043c00b402781a6012c0a88106801b04ec977800d0306022c079813a801b04ec0c0802702a204ec31c818300c20f6403d8079001a24943508ffa801b00343508fed03fa405a006c00d202901ee1b486a100f500ce019911321d207f48a74181807e4d1c9fb810c8277065c0c0813b00aa1d520cbc18300c20f6413681810276060c03083d902a204ac0cb8107820e3a7486f82112211065e0a8818300c20f640c0858901bd060609d81830052409a09dc18300c20f6402580290116002402786a3027500260c1937700124c7a025c1810d4a037c1b9815100aa012a0c0c6a502de054418193e282df1a8c8b1412b82724572030c0610256409c351878300c204ac09c85cf22c61274027813ba1d6083c88c41398d4a1a848af412b8b9e03ca030c7830b9e060c0a88029009e04ac07993e300c21a84352831903fa4382095d251125e0b8a091c03d0f060f7208ec08b2451015601f8054821f068411c96c70479042e0a881c8809f00fc0274101807e069c3e980b782a2012a039c1c3034a122407f403f807e06a405b810b038601ccb4c80e3010901ce01f80e3035201ca04ec2ed069209240fa8fe6807f00fc077810f016e042c04e8085019718a4079409d81de043c039c0b7021607640ee91490492437201fc03f05b61764039815101e602dc08590270202390a039c2db0bb2042c05b807301e6034a039c25d05b617642e881830216027405b895507e201cca9391eb069901ee19483b503fa0cb201fc03f016e042c079862901ca05441c8403f80f600fc2b0855f016e042c065815105ba0fcc27983f12466176c00784952696162442d411b84e605a2083c6a50255032e05b810b01770d34094404ba006012c10782371ce901ee03d8183033501ee0c1808b016e042c03d83f105b901ee0c18029025200fc2b0855f016e042c10c82dc807f03fc010865d01fe0474094834b06a6060405b810b020e060c03d8009042e08d4b3f80cb007e132c0b780bb01e6192c19b95368177175406992250a9208e4aae811a80f706040c180bb01961cf41a5835d04ce02dc085805711b21a6c03d8c3100421a846f040bb804205f40858183017600fc2a984c7028a03c41b7411d81fe0544688410184923fca07fc29d0ace079409440b78306209ca0e923b00864c942e881a505b602dc0d484ad00a607942b3405386960d7402988ca816f060c05b810b068e042c0218183281a02dc1de88271c7203fc3508783228503fe1168ff8816f209c2e882db0b9e4c9491d941d24621e840e181fb09120a741a5835d00a7099cb3f404b9d4208448714039891a14da014c0710cba014c0a880ff037e04740cb92f30052022c0cd802107ee035c09c80358ace13dc091804a8053047402983f3032e0474029927125e6054406b92ef0d7e03cc325862b0496176445781f903221c7c1dd80350f3a48e409d8039045e0704b1a8025005100d605b8035020222247344197823a014c0a8819704c6022c0cd83f70625065e08e805307e6014c0a8819710f6024c189860123d61afc079862b1a8622bc391937f11c1065e7fa8e3507fa08dc7f290072476549425e86bf01e618ac7d6900d049618547e085fd1a75012e025840f0ffd04ee0ce960b1f59047608e805302a23e2409d887b062618048f580f30c5605b66a1831a82770ff471a8fe5281e057c7a141398caa0a34a7c411d80a6054408e80531966054409c827b0f424e24b4c86e9004504e60298151034e549409c806907de03cc172413980a6069ca9284ef037e054491b9231115e315467c82e52ab204ea029c1db00a6064445780f3027205b41fa81ec82db11dc09c8053032222bc07986830ee20fd40f4816c8273014c0c888af01e61a0c0ed82df124205b2029c1db00a603cc1a88629015d014e09c805304e2076c0cb81ed28c207aa0cbc19708ed04e6138819708ee04e2138c19703b611dc16f419783b6022c0cd819707ea0b2a0cbc19b0116076c06982fb032d076e91d945125e6182c992887b06ae131c1ad81db04e205b40cd830712e50d6e0c883a911521a0a138c47703b754940d281db04e20eba1abd45110f605ba1a4c34905d90d460cd847684b3017412c41e985f64894455810c82db05b40f4847682db0d4432581511c72404c0b6834928a23d1a0f4c15106a20d1c325808b05f60434992805d03d20bb21a8c64b02a221ec23b808b069f0fd4136434d85da0d240fa81e9849207a21a4d01300323fa21a3c35103ea08dc7fb426381ee4bca0f5c1eb00ba448c378911a8337022c079411f8336047c91b419b868a1e840388489038606940cd856706b60f740e6800304c50d1692883d9125e0f6c2e7850301b10d0606080eb218d0cfe0e181a511990cbe12081b321dd04e60e887a102710cb61088e96865344041da80191cfd0c8e1d6839722f10c661a086a30d424422181c2430d464392180c69b0bcd030e06180c9013a0a9213cc60504f1098e0d28263033600143fc42f581a206048e642ef838603cc0cf893085d703cc0cf850c85cf49d444e42e3874e4f8c35286a1221608b474f40af815e401216fc2cb02ad)))) (q (q (ReplayFast.packedGroup 6 0x2649b58e34801b02649b5804309f622e4006808300660084022812f135100360068f6e8087008429b400d801a3da2019c09926d6008408a804307be174c949941d022601c403588cb089a06fc992803281330fcc189407f82aa0b0490c407386662682010c021034e01fc039802d008a051a039c0730042024c0d3933719660b72039c18700e6192c0a8900680ff00843258093030e38e2039c073034e008425f864b0126061c49b864b0126510402940738352079403988fd087d01ce010847680a744bc87d82371d2100860038099014a014c03d811100e2008446b807e8043001c0528111022600dc048806700a602fc1a9834b06ba15940108285056e1974228967b097a01cc17c9445060102960298007014a05fc2b2802103e21974b3d827700d6072a052c053000e01c404c864b014a04b404240a580f6001c08288d701ad02660038097834e0b4a029c007034e0b4c0294089800e044c08880692939014e32580070626001c808802901ee021491d8071034a01ec25683dd0ba2014c675856680ff001c325831280e701ec03f83d7097e12b425e8071010a2b4422680bf05ee00843bb8cb11ad6346403982d104a22bfa042c0070ad501fe1eb807b000e12b446c805700e2113417a83c1022a121c048407b800e012a039c3a3067a001c7e94061800e03dc1ef4059800e0c4a027c04f201101560219393261603a4226404781de06a4a0784bf0866011c07f404f9c76013c02a8ffb045a405202ac1512059011e0239660809f00141e480cb06e6013c0a88ea7049205448ae404f819600141db9126800b00140c3806100b2013c03980551a0a005c893405581a234140049141224e10cc02a902b00f6510407084db1f4101ee68281c30ace14047d0815f0de63dec9c5915a80e7013c002818700c23414b4c923700064c2c163843303a1013e0c380cb21bd00160c380611a0a3fac3d081c3009e0a1c0028003246225542e783d9098609f2030cddf1b0e18140d64059830e39bc74e86050c52016428183dc80b318146228d052d3248dc00183df058e10cc744405581a210cc093404f87a2496200bc0ef035210cc00b80ff09de48cc1f8800f2c61012e0df90108067173c0798032801b08dc71040098012013c9c4800d000e0294025403f8afa0de4970919702c206ba017c31f067900360068009272a09ac027803f198200f4017819f02d900fe030800d00124e5402c855701a200f4017800700f6115c08286db001a00240ca939500b215549a48d4300f6001c2ab80d108ae02fc64e91a50bb601540308073009e4e0401f405584021db41d592412b4d00fe0278007007e015203dc009001a06549ca80590aaa4d246a18007089e01ec0ab403f807e04da03dd1a50e3e192c3b28879118901ce0068009272a00f4017800700ae0a2408281e280c318940068009032a4e5402c8555234a4d2202cc00d001209bc9ca4055807e2be2027c009001a070c027826f125d013e00381d0807f0cbc6bd8b56803305fc246844c8013001c00681150032002406c92ef264a00fc025c007200900fe003803f045a3a2c3508e88807f001c04c90f280330694068941c801b003402e800705be0064794911b285a012a00cc03f00ba006400390c7009e01542ec86290c4a189c87791230a46449488e81e11a863eb484c86f52da24484125871f2ae90156079804f800e017401f82df07ea001c88d862f00971a8c88f403f819e00fa01ac79d247250fa00cc0cf006a012c003801920ce090c0fe9079268e41b200cd06700323952025c007007e012c91282de8097001c9cf802e806b001c4148034807f001c0894035800e0b7c03f9076805f019c9cb40279dce07f4772400d800e05dc0574009800e045c0e182d2800f003401f8183000e00249a3804f0fa64dec04581a7005d0026003818300124e5401e8d2b07ba009c019c78300a9009e003818300124e546958151004e00be02e93e2804f00240c18123000d002600482cb00fe4bbc0068007001200bc0a881830052042401f8289004e07841348ded15ea2be4579805d064d00be0a88010804f001c08486da802312241774009800e04240048011004e015401980f30c56046c0068055000e350c038864b010e022407985d9035200840fd81a5030600bc0ae88e9006900be07985cf0345009e0c1808b01e60722008c009000e060c08e80de8013001c084801125de0022008c65d001a125c01f80fb00963bf479890e3012e094c215802f0bee310405a4009800e042409c80f303c218ac0084007807e060c0868009000e01840398151004e1a8402c402783060024003803f021a0184039802701e6022c0a8837c80e70214014807a804f00fc0868061000e009c0694061801a00fc0c1804f0fa61c5c2ec880d00e5009e00381010019001e00480070b9e1814305804f05c6054402a4007801200fc086800d030607341ee80050006001c406895529f21764013815101e60156095813902dd009eb3591a505c5001e0c181cd001a00fc1ee8003036e005c00380730f42009c26391eb001206940ae81a102e605a407f8129096600a4081868d053e0a544568b16804f060c2638009001a06940ae81a1025200a41714017834a06a425680fe801300fc086800d0306196400b864b108e009c91d8783039a00241ee82690006) (q (ReplayFast.packedGroup 6 0x4f429c8f8080c3001c0d38975008e13f409e88651efe00fe079864b0c560182008c01701a204a400b81912a76034408b818700ba45cc01f8011288a404a008c0072142004449f403f800e0cac4c5811d13b61a2c01f406f813e200c1a14069808e051407840638366151c2764039831a00e2030c3390645017e0f282c280b303744a7405783ca0a6202ac1a70591012e1ca8007071e263200bc00700aa070c00b807506fe0e5c13d83b0802f016402b804b00aa0ce40e1801701c606a41484059840e015e02580e3012a0152025c04b0a42401202ac00700aa070ca5680cc80ab001c02a81c3019a1ba40d0802d25d60acc53385210d1609d40df903080ab001c0e180cd1af60a3a029c0071af627aa026c63305c1010600380728073001c06d82b8806b001c4a689cd053e27aa018c00708ee0362017c0070912069c022805d030e03ec1778e928033105c2334015872e1fdc1d54009913600c2003c007002a0024017808726f248dc16640158032001c1728009000e4fdc0894009808203cc004808b25de001c026400980120104079862b25de00bc0fc8019000e04547e089611fca3fd4761823119a600d47d640098012010497780d101e600bc00c8053000e02e405e807100a2021c00a8dbf0072159c21e804d831e402a020c01900b100be32580ef000e00641658089285a0b3200cc02f0032001c07b826303760f72017c009005e014c038800701ee158402080190bce00bc004804d0f064a22017c01900e2014c15f8007005d0136003804d003202fa029c07b001101360048007012e001c0c580608033001c08c80090c964c3c00381a700f612b4026805700e203dc9c982f500a6113400c817d002a09940e54053800e05cc1e0404d8c96001c02680ed2725013600480f300f612b40388053097a069c315800705ea017c1678235009a0d2c02a814f0781017e004807b25de01c425680f300a6001c39e913b0d4244d2029c2bf0115011e1ac804701de024c11981b8808f0a44029805f008e0ab202fc05f204e032c1c8405f8522014c2898e4304920892029c29100be18e402980631d2209248698cb3227e1bc4270913c80c7017c31c8053052201c43198e910492434c6e7913f1216173c2ed84bd2a6e1b6429b83d901ba0b5421c84f280bf0a44897805f261e243a02fc0cb00c5012604992ef016a1b2201dc171202500ce08e80b2800300240498021000208cc0b381a2805f017c80440218626042c136401f84da010c18981512bc9003e986930100610016970898c80074fcc0028003010607cc02e8e928007001400193f3001e02dc06b400fa7e607e4010800501a2003c22081512826007c1098123067a06ac073401f801e1104100804703f200140109413000e4fcc001827f0101003e9f98005000602fa002c1f9000a003c9f981b0802f010c0048092801f506c00b800f007a07e43258085003e2b4410d401f807a0b640048091027e1c6c0109307061e52c4a0982f8802f015ca0d400f83f2000c325800501260b6400480330086070c007822300ce075c15a855d0a220c242ee400f83f2024c325800505b2369c01d809100ee0c140e94005800e024a001d225019607e40018c490ad1000e065922503f20014001800f002e024c392401789de0fcc65981f903864894106833d005e54ec1aa82f501120bec03780a8801f032c002800309de0fcc0fc81c30442003c003877100e202241f782f500ae03e2007c003019648940fc8093126a48940a8820a800707e400480930006032c00281ed0386034405d400583f2010c9c4922500ba07fa001c1f9264607e4034922501a2000c0038009036a04b421d8114800707e4034922500061104093812a8007000c2f381f900d2489410480d1000a504c0248747088e008411380e104824f8a002c00f104e10cc0fc80690792001491281b501a2309c134874b04a6005c3818289038648fc2b383df0a02217cb0b401783f2201414d89ae801f48940fc80690c26309c2f3801700ba40e2001c0030ba24a8a001d3790006003c9c281c3244a07e403481b507be007c102923e825b07e403480210a6e504c61384f2825741e410188a4824f0874452406980d2206a091c73d0edd047e02e8178823b001c4f1811d113e2982059c11b03a202ca08ec221023a00b40ac88b6823b06841cd9411000e278c08d819f00ba061c02290131c7200840a888f108b63b1c0558b0c81672ee445b94ad14c2088401680b3061604740cf864d02a20d6208ec187033e401a08dc13d0f461a1c7a6811d13c60a8408d411d800e04f43d18f4282372d4408d80572515046e5a8813d0f46227c1e6817d044232a417f82ab16190446374810f833e00b2086ce43204e08dc801405180a2032c17240818d0e054404090231ffe08dc7214081a5160204186410981e64bbc3159510820f1cf4094410586620cac5c5402b820a259c5ea8c1100562a1a082c105295a299a082c331295a093c1b68a8a8207001c23b4039892200e2080c92f01f7069c19f40d983da047c06c40ef800e4042013c0271de103a61a7809c81bf15f42bd8c0481a7049450540bf9fea0d848034047a0e2011a05ac22b10fe0a22057c1b302d502960d088328027091412d80128133024c0349381098a0a0200fc4190836007c1f7801a80d70494507400d801a) (ReplayFast.packedGroup 6 0x1b626a818d008a33ec0448e34805b096432592ef033e032c079862b00ba00b40fc90171fee3f0c34686e90011000e01582bd031a00fc8c9938300da2144001944922fe079c570402b82860244015802117b100ae0a1809106f216740c693fd005608ec0238bd3028a187a048c143031a0244436806d10a2000ca24845b15c101260a280488123050c01fc03f16f652b49fe8b7704762dd2047c03316250236022812f01d605d2045cd43012901f603e8b14805f039491b81ec800b00bc0024049823e0012003c007009102260038166810f001c0c44085800e03ea041c007018502060038098802f005c07f407f815a001203ec00703ed01b6003806c80f7001c40f4077800e0522022c045000901d63de800480e7001c44c406f802e0982035c007283101a623c800480c7001cb0b4061800e09ea02dc00701990166003807480ab001c46f4053802e095a027c007018901366cc80048097001cb38404385ae0012020c0fd000900fe9e48004807734b40024039800e023201ac007012500ce05580048063001c064402585560012011c2b10009008615980048037005c0a64019802e04a200ac017022d003600380cd04820032008c007000a03d434d80d51e21003e07280cb013900360028007008a06340a58e3702ce3e2a002c017000a0034007810304c1003e003800f049a00348b98007000a003409280070dd216540068005002a0854067802301a5003e0038011034e1354002800d018e061c00c802902a2008400d80f30c964944977862b03f2003c060806a801f433485c90670d16003a00dc007000a003406391270cce07bc507801b078d0086008801902a2061c00684fb00e5006600881a7008e13f40c3800d007e01dc0064011802e0044094805d0a9a0bbc0c391488023001c006800500520064008804f01f601aa008c007000a031c3338011141d00660038005005200340638497003207bc0c3801b02060d0200dc00524a20d7c00d4019800e001406380c101d6013c08090d6801b001c00280c70af6005c0038005018e00344f4868b0b3200d442c87592956006402d83e310ae1d5c42a87f3006600c40668021038a009438780dd13aa21c401c866b0cca197c4d98385007627ac24481d5045201541858ced0622026a01dc131048e120c1f5863b054d00e60038005018e00344f4868b0b3200d442c8759003220bc42a87dd2992083c3534035800e005c01880cd23de0e24a9c804a8067001c00689e9000a031c0198193038900ce003800d006627ac4f4868b0706001c00280c70206061c060805921924bbc8664033800e00c40668005002100c60038005001a031c2ca86e913d21a2c8ea88590eb206cc00c4023800e0014063868b12650086003800d000a031c0c989e8802b001c2908005018e278c4cd857b06560efa008c10303a100360038015000a0e8c06382a900fa2404008870f0cea00d4948838f001900460038005018e00540088d33109a45b41d182af055201f4a108007000a00d404789a8802b001c00a81a70b2500560038593000e122400280fb05de00c2008c0070021003614989dc800b005c006800507460344083802300660014387817d00420054067801700460e7c8c74015800e0e3c1d180150dfe033420a82c680670084003800500660aa44dc4033800e00141d187cd2392276c42986bb27da1ee43ab81870649008e0028023000e264c14f89cb055226e41579609134d008e3ae80048043008c002838f02820082011c331000900860038d61140900560d995970d1621643ac8120801b0054a9d800c802b001c1268015001a00141d180a5028a073c0294015800e069c1268d7b0009004633a8a0e801b001c008800506620e8c00680cd034e012c00a8d69140900562ce81348023001c00283a3001a03340d3804b1ad20a8a006c0050746012c6b74005800e0034002824d0dd216544f4868b23aa0a5c42b8859131a481c3ac80a5028a018a002d53b000e003400889e9131a00140a88068800b001c00689e90d160014009c2eb04b1004600b80d10022045a002c007028a05640024011802e001c00681a70a2603440a6953b0e7a2634003800d030e27ac4f4868b232a215c42c8757105e091c35389d50cba0aec0b286bb0e1a1c1419080410dca077c45982a5007210542c8400d802e001c1cb800d049a1ba4290801104ae061c8b9801500260294a088199028a00845058033065601ba010c007002e061c06881290a421ba418e8379128a276c4ee81b302c6067c87e4015800e061c1ca8297076620945054013800e093429086e91336262c362803b203100460068043067200440a880948023001c006824d0dd2010c19c80710022004c00a8187033e007c9ab85e280270e5c2628315009a0c6a008c5370022004c01093890196487431980228043043c0104013802e05f41eb84ad0896004a008c00700860ce41cb807f02ce043c05f400d802201c40c3806103220544006807380e60ce40dc81a700ef45cc00d4073800e069c325809300360dec15d833511da0bf40de401b800e219403b400d802e05440d3815302b613f427882f5003601cc325800c80e7001c0c8892100f62194039807680f70ce41cb837b057622ccac682fd05e64bec1524077800e4a2c343813d1ef901ce003819125de071c8b984992516))) (q (ReplayFast.packedGroup 5 0x1c1cd81091a865782001c00300b6148400380030222016a001c0450016000c0818e34800700140058087002204bc002800300420032008c1031e85002e02e8045001600260048e428017002c01a801125de067c6a1951d00d1004602e80068017000c8e4814300ba011400380050012192c0798d43010e1f2ca9b4003800600040098a6f00160174022873d000e011c0ac801080271d6c9fe800b00ba001c3258013000a02c45c64013808a1cf4008c0f30c56067c32580471c8602240328d4304620e7c18b806b0bc1002e001800b002200ec02e8005000e016c06592ef16261cf405740118006009458d400b804a000c58a93fd1635000e198800b0f72141439e8002801f0174008400180ea0002006c0a100f9002671a81511c6d001e0c39027030e404c0a880228007012402340018002000c00294ad00b100060018001043e08040c8806f00a63444081843500bd000e0038003001a003c0048c60802301140bd400fa7fa2cda006cb3100763032004c785109e00241bc947f236a2cc2004c025166d001e0008191008e051400195890f161414046802516610006001800902060004025844311e2003c0a8804707e60e42000c009020601c4001818d000e0004219805d001a3b1467e82c70066023c33a8b3080030024081818d0006001c0009299030e017400682ef2025001e0a8800702a2040c2198011008e344400980570111004e02383f302190046081843302a2034407985db008e3444178801680130004001818d0012004400980d1003600740e8802304f259540ca80630081004e018807f1d850046028807b08aa0042004c0010006002400984550096020c01b802e802700c403f802701960ba2004c01501a206941a240018006002401580150006002400c8029088200043b280f301d100060c68003001200640148441001e004c9c48000802700b40048012805b000c004801900521104007871f006a1c8c03c814500aa179408280a280330064015c0d101ba1a0a004c003031a00240158031002301fc008402b81a2006c2208007830e011c81383f3000e0e42004c151003a1354011864b01964bbc07981f91fea18ac7e089610011008e0c39006803b0544036805a80233b3c761804500ba05447628e37009e23c2001c00300220e8c1c6836b066201346b483a517fe01dc3da401180560634016869b00220644818819108b61a340118aac80230074008402d8056097cb048023158500ae00180df005600fc1cc823f2892475c3bd83b919d22eba015cbc900862f62001c02b000600b40a8809100c2069c022802117a604bc71a80871e850246015802d02a2) (q (ReplayFast.packedGroup 2 0x40c8805d0006022c00340018002017400282a30016021c0068321000e03cc0f0962905ee4ff4530400d8016021c0008005054600d402e8079000604bc678800f06f20dd43ba811b147e1df419d88a3014e21e2005c001010e001415182c5065604cc36386871ebe350c0c38f7c800b000c10a805d00e6) (ReplayFast.packedGroup 1 0x8a0174004800500020214044803500060ce40409335006a000c033822b007200f400f40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35998 : (runProg 6 (evenMask 217) (s35998,get4 s35998 0) p35998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35998 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R (R Z7459 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u24 Z994 24),Z4871,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1826,(R Z5790 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z6704,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z160,Z4023,Z7613,Z160⟩,⟨Z1192,Z5279,Z1192,Z1192⟩,⟨(R u45 Z2084 45),Z6096,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2783 u120 120),Z6853,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4395,Z7778,(R u24 Z359 24)⟩,⟨(R u91 Z1390 91),(R Z5433 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,(R (R Z6326 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u60 Z3068 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4688,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5572,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6546,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,Z7287,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7475 u16 16) u80 80),Z35⟩,⟨Z1017,Z5199,Z1017,Z1017⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R Z6756 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4223 u103 103),Z7712,(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5321,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2151,Z6162,Z2151,Z2151⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6873 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4451,(R Z7800 u40 40),(R u65 Z446 65)⟩,⟨Z1413,(R Z5467 u100 100),Z1413,Z1413⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6374,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3198,Z7123,Z3198,Z3198⟩⟩,⟨⟨Z776,Z4788,Z776,Z776⟩,⟨(R u93 Z1593 93),(R Z5617 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6580,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,Z7383,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7516,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5222,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z6008,Z1962,Z1962⟩,⟨(R u60 Z2648 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z292,(R Z4276 u100 100),Z7737,Z292⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5363 u100 100),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨(R u60 Z2957 60),(R (R Z6937 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4556 u100 100),Z7818,(R Z510 u78 78)⟩,⟨(R u29 Z1473 29),Z5501,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6428,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7192 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z920,Z4811,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5710 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2483 u80 80),(R Z6612 u40 40),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3632,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,Z7582,(R u1 Z104 1)⟩,⟨Z1140,Z5245,Z1140,Z1140⟩,⟨Z1994,Z6046,Z1994,Z1994⟩,⟨Z2742,Z6829,Z2742,Z2742⟩⟩,⟨⟨Z328,Z4342,Z7755,Z328⟩,⟨Z1344,(R Z5395 u103 103),Z1344,Z1344⟩,⟨Z2209,Z6282,Z2209,Z2209⟩,⟨Z2997,(R Z6970 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z568 12),Z4616,Z7840,(R u12 Z568 12)⟩,⟨(R u93 Z1498 93),(R Z5542 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z7248,Z3351,Z3351⟩⟩,⟨⟨Z959,Z4833,Z959,Z959⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3675,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z22 65)⟩,⟨Z998,(R Z4878 u103 103),Z998,Z998⟩,⟨Z1833,Z5805,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6718,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,Z4042,(R Z7629 u64 64),Z179⟩,⟨(R Z1197 u88 88),(R Z5287 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R Z6858 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z386,Z4414,Z7782,Z386⟩,⟨(R u91 Z1395 91),Z5437,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2237,(R (R Z6336 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4770,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6554,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3462,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7480 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨Z1942,Z5976,Z1942,Z1942⟩,⟨(R u113 Z2604 113),Z6774,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4231,Z7718,(R u14 Z256 14)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5330 u100 100),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2158,(R (R Z6176 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z6878,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4513 u100 100),(R Z7804 u40 40),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u60 Z1428 60),Z5474,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u12 Z2257 12),Z6390,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3206,(R Z7145 u40 40),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4792,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,(R Z5625 u103 103),Z1645,Z1645⟩,⟨(R (R Z2457 u16 16) u40 40),Z6588,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3564,(R (R Z7401 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,Z7528,(R u65 Z71 65)⟩,⟨Z1091,(R Z5227 u103 103),Z1091,Z1091⟩,⟨Z1966,Z6016,Z1966,Z1966⟩,⟨(R (R Z2678 u100 100) u124 124),Z6799,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4314,(R Z7742 u40 40),(R Z297 u78 78)⟩,⟨Z1321,Z5368,Z1321,Z1321⟩,⟨Z2183,(R Z6232 u64 64),Z2183,Z2183⟩,⟨Z2965,(R (R Z6941 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z517 12),(R Z4567 u100 100),(R Z7822 u64 64),(R u12 Z517 12)⟩,⟨(R u93 Z1486 93),(R Z5513 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6440,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3318,(R (R Z7197 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z926,Z4817,Z926,Z926⟩,⟨Z1712,(R Z5717 u103 103),Z1712,Z1712⟩,⟨(R Z2487 u80 80),(R Z6620 u40 40),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3641,(R (R Z7419 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,Z7592,(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z5261,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1999 u40 40),Z6066,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 Z2749 56),(R Z6840 u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z334,Z4352,(R Z7762 u64 64),Z334⟩,⟨Z1348,Z5406,Z1348,Z1348⟩,⟨Z2213,(R (R Z6298 u16 16) u80 80),Z2213,Z2213⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7002,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4627 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1502 29),(R Z5549 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6520,Z2329,Z2329⟩,⟨Z3372,(R Z7257 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z968,(R Z4851 u103 103),Z968,Z968⟩,⟨Z1788,(R Z5754 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2519 113),Z6666,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3683,(R (R Z7447 u16 16) u80 80),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u24 Z1002 24),Z4889,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1840 u40 40),(R Z5826 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2557 113),Z6734,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4196,(R Z7696 u64 64),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1203 24),Z5298,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z6130,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2804 63),(R (R Z6862 u40 40) u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4432 u100 100),Z7788,(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1405 91),Z5455,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2241,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4775,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6564,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R (R Z7305 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z1031,Z5211,Z1031,Z1031⟩,⟨(R Z1948 u40 40),Z5990,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2614 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4247,(R Z7726 u64 64),(R u14 Z265 14)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5335,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2166,Z6190,Z2166,Z2166⟩,⟨(R u113 Z2927 113),Z6898,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4523 u103 103),(R Z7808 u40 40),(R u12 Z475 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5481 u103 103),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6410,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7162 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5632,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6596,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3591,(R (R Z7405 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,Z7535,(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z5233,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1971,Z6024,Z1971,Z1971⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z4325,(R Z7746 u40 40),Z308⟩,⟨Z1327,(R Z5375 u100 100),Z1327,Z1327⟩,⟨Z2187,Z6244,Z2187,Z2187⟩,⟨Z2989,Z6948,Z2989,Z2989⟩⟩,⟨⟨Z551,(R Z4572 u100 100),Z7827,Z551⟩,⟨(R u93 Z1490 93),Z5519,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z6448 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z931,Z4821,Z931,Z931⟩,⟨Z1736,Z5723,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6630,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3649,(R (R Z7435 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,Z7599,(R u65 Z128 65)⟩,⟨Z1148,(R Z5268 u100 100),Z1148,Z1148⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨Z2769,Z6844,Z2769,Z2769⟩⟩,⟨⟨(R Z348 u103 103),Z4372,(R Z7770 u40 40),(R Z348 u103 103)⟩,⟨Z1354,(R Z5421 u100 100),Z1354,Z1354⟩,⟨Z2219,(R (R Z6310 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3054 60),(R Z7009 u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4643 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5554,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6530 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3385,(R Z7267 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z972,Z4857,Z972,Z972⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5763 u100 100) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3707,(R (R Z7451 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R (R Z7471 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u24 Z1006 24),Z5194,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1905 109),Z5855,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4211,(R Z7705 u40 40),(R u65 Z221 65)⟩,⟨(R u24 Z1207 24),Z5314,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2144,(R Z6140 u40 40),Z2144,Z2144⟩,⟨(R (R Z2836 u103 103) u120 120),Z6866,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4443,(R Z7793 u64 64),(R u1 Z408 1)⟩,⟨(R u91 Z1409 91),Z5459,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2248 60),Z6358,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7091,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4779,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5610 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6572 u40 40),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3496,(R Z7371 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7494,(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5215,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,(R Z5998 u40 40),Z1956,Z1956⟩,⟨Z2628,(R (R Z6787 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z277,Z4258,(R Z7733 u40 40),Z277⟩,⟨(R Z1278 u27 27),Z5345,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2174,(R Z6202 u40 40),Z2174,Z2174⟩,⟨Z2942,(R (R Z6932 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4536,(R Z7813 u40 40),(R (R Z506 u76 76) u78 78)⟩,⟨(R u91 Z1444 91),Z5488,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6418 u40 40),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3306,Z7183,Z3306,Z3306⟩⟩,⟨⟨Z905,(R Z4805 u103 103),Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5641,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R Z6604 u40 40),Z2472,Z2472⟩,⟨Z3616,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,Z7548,(R u1 Z100 1)⟩,⟨Z1128,(R Z5239 u103 103),Z1128,Z1128⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6813,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z318,Z4334,Z7750,Z318⟩,⟨Z1333,Z5384,Z1333,Z1333⟩,⟨Z2198,(R Z6264 u40 40),Z2198,Z2198⟩,⟨(R Z2993 u124 124),Z6956,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4595,(R Z7832 u64 64),(R u91 Z557 91)⟩,⟨(R u93 Z1494 93),Z5535,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7221,Z3335,Z3335⟩⟩,⟨⟨Z936,Z4829,Z936,Z936⟩,⟨(R Z1759 u100 100),(R Z5730 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2511 113),Z6644,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3656,(R (R Z7439 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u100 100),(R Z7606 u40 40),Z141⟩,⟨(R u24 Z1158 24),(R Z5272 u100 100),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6088,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2779,Z6849,Z2779,Z2779⟩⟩,⟨⟨(R Z352 u103 103),Z4388,(R Z7774 u40 40),(R Z352 u103 103)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨Z2223,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3061 60),(R (R Z7015 u40 40) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4667,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5561 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2337 45),(R Z6538 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,Z7272,Z3437,Z3437⟩⟩,⟨⟨Z989,(R Z4863 u100 100),Z989,Z989⟩,⟨(R Z1817 u103 103),(R Z5774 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z6694,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3715,(R (R Z7455 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u24 Z995 24),Z4874,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1827,(R Z5791 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R Z6708 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z161 12),Z4025,Z7614,(R u12 Z161 12)⟩,⟨Z1193,Z5280,Z1193,Z1193⟩,⟨(R u45 Z2089 45),(R Z6098 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2784 u120 120),(R Z6855 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u24 Z365 24),Z4402,Z7779,(R u24 Z365 24)⟩,⟨(R u91 Z1391 91),Z5434,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2232,(R (R Z6328 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u60 Z3072 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4704,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5575,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6548,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,(R Z7292 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R (R Z7476 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1018,(R Z5200 u103 103),Z1018,Z1018⟩,⟨Z1931,(R (R Z5970 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4224 u103 103),Z7713,(R u65 Z239 65)⟩,⟨(R u24 Z1213 24),Z5322,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2152,Z6170,Z2152,Z2152⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6874,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4452,(R Z7801 u40 40),(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),(R Z5468 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u60 Z2254 60),Z6378,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3199,(R Z7127 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4789 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5619,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6582,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R Z7387 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7517,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5224,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6010,Z1963,Z1963⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4290,Z7738,(R Z294 u78 78)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5365 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2179,Z6222,Z2179,Z2179⟩,⟨(R u60 Z2958 60),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4560 u100 100) u103 103),Z7819,(R (R Z511 u76 76) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5510,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2302 45),Z6430,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z921,Z4813,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5711 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6614 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3633,(R (R Z7416 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,Z7583,(R u65 Z115 65)⟩,⟨Z1141,(R Z5258 u100 100),Z1141,Z1141⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨Z2743,Z6830,Z2743,Z2743⟩⟩,⟨⟨Z329,Z4343,(R Z7758 u64 64),Z329⟩,⟨Z1345,Z5397,Z1345,Z1345⟩,⟨Z2210,Z6284,Z2210,Z2210⟩,⟨(R Z2998 u124 124),Z6987,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4622 u103 103),(R Z7845 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1499 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6512,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R Z7249 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R Z960 u27 27),Z4836,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3677,(R (R Z7444 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z23 65)⟩,⟨Z999,(R Z4881 u103 103),Z999,Z999⟩,⟨Z1834,Z5809,Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z6723 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4043,(R Z7689 u40 40),(R Z188 u76 76)⟩,⟨(R Z1198 u88 88),(R Z5290 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z6859 u40 40),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z392,Z4415,Z7783,Z392⟩,⟨(R u91 Z1396 91),Z5438,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2238,(R (R Z6340 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4771,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1555 29),(R Z5600 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6558,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R (R Z7300 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R (R Z7481 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1025,Z5206,Z1025,Z1025⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4235,Z7719,(R u14 Z261 14)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5331,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2159,Z6178,Z2159,Z2159⟩,⟨(R u49 Z2901 49),(R Z6880 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4514 u100 100),(R Z7805 u40 40),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5475,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6394,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3207,(R Z7147 u40 40),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4793,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5626 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6590,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3566,(R (R Z7402 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3877,(R Z7530 u64 64),Z87⟩,⟨Z1095,Z5228,Z1095,Z1095⟩,⟨Z1967,Z6018,Z1967,Z1967⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6801,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4316,(R Z7743 u40 40),(R Z298 u78 78)⟩,⟨Z1322,Z5371,Z1322,Z1322⟩,⟨Z2184,(R (R Z6234 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2978,(R (R Z6943 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z519 12),(R Z4568 u100 100),Z7823,(R u12 Z519 12)⟩,⟨(R u93 Z1487 93),Z5514,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R (R Z7198 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z927,(R Z4818 u103 103),Z927,Z927⟩,⟨Z1723,Z5718,Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R Z6622 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,(R (R Z7421 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,Z7593,(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z5262,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2000 u40 40),Z6068,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u56 Z2750 56),Z6841,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z340,Z4362,(R Z7765 u64 64),Z340⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨Z2214,(R (R Z6300 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u91 Z3041 91),Z7004,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4631 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5551 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2330 45),Z6522,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,Z7258,Z3373,Z3373⟩⟩,⟨⟨Z969,Z4852,Z969,Z969⟩,⟨Z1789,(R Z5759 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3684,(R (R Z7448 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1003,Z4892,Z1003,Z1003⟩,⟨(R Z1844 u40 40),(R Z5830 u103 103),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4198,(R Z7697 u40 40),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1204 24),Z5301,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2128 109),Z6134,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z2807 63),Z6863,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4436,(R Z7790 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1406 91),(R Z5456 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2242,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4776 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5606,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2393 45),(R Z6566 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3489,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1035,(R Z5212 u100 100),Z1035,Z1035⟩,⟨Z1951,Z5992,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4248,Z7727,(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5338,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2170,Z6194,Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R Z6900 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4530,(R Z7809 u40 40),(R u14 Z478 14)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5482 u103 103),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2269,Z6412,Z2269,Z2269⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7168,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,Z4802,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5633,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2466,(R Z6598 u64 64),Z2466,Z2466⟩,⟨Z3613,(R (R Z7406 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z7536,(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),Z5236,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1972,(R Z6026 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6808,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,Z4326,(R (R Z7747 u40 40) u64 64),Z309⟩,⟨Z1328,(R Z5376 u100 100),Z1328,Z1328⟩,⟨Z2188,Z6254,Z2188,Z2188⟩,⟨Z2990,Z6949,Z2990,Z2990⟩⟩,⟨⟨(R u91 Z554 91),(R Z4583 u100 100),Z7828,(R u91 Z554 91)⟩,⟨(R u93 Z1491 93),(R Z5532 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6494,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z7209,Z3328,Z3328⟩⟩,⟨⟨Z932,Z4824,Z932,Z932⟩,⟨Z1737,(R Z5725 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z6632,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3651,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,Z7600,(R u65 Z129 65)⟩,⟨(R u24 Z1149 24),(R (R Z5269 u100 100) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2071,Z6080,Z2071,Z2071⟩,⟨Z2770,Z6845,Z2770,Z2770⟩⟩,⟨⟨(R Z349 u103 103),Z4378,(R Z7771 u40 40),(R Z349 u103 103)⟩,⟨Z1355,Z5422,Z1355,Z1355⟩,⟨Z2220,(R (R Z6312 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3055 60),(R Z7010 u40 40),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4644 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5557,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),(R Z6532 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,(R Z7269 u40 40),Z3432,Z3432⟩⟩,⟨⟨(R u91 Z979 91),(R Z4859 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5766 u100 100) u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3708,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u24 Z1007 24),Z5195,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6750,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4215 u100 100),(R Z7706 u40 40),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5316,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2145,Z6146,Z2145,Z2145⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6868 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4446,(R Z7797 u40 40),(R u1 Z415 1)⟩,⟨(R u91 Z1410 91),Z5462,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u12 Z2249 12),Z6362,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7094 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4782,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5611 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),Z6574,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3498,(R Z7372 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7495,(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z5216,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1957,(R Z6000 u40 40),Z1957,Z1957⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6788 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z285,Z4260,Z7734,Z285⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5346,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2175,Z6208,Z2175,Z2175⟩,⟨Z2946,(R (R Z6933 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4546,(R (R Z7814 u40 40) u64 64),(R (R Z507 u76 76) u78 78)⟩,⟨Z1450,Z5492,Z1450,Z1450⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6420 u40 40),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7188 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z906,Z4806,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R Z6606 u40 40),Z2473,Z2473⟩,⟨Z3618,(R (R Z7412 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R Z7556 u64 64),(R u1 Z101 1)⟩,⟨Z1131,Z5240,Z1131,Z1131⟩,⟨Z1976,Z6038,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6814,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z320,Z4336,Z7751,Z320⟩,⟨Z1335,Z5385,Z1335,Z1335⟩,⟨Z2199,Z6270,Z2199,Z2199⟩,⟨(R Z2994 u124 124),(R Z6958 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4602,Z7834,(R u91 Z558 91)⟩,⟨(R u93 Z1495 93),Z5536,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z6502 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,Z7243,Z3337,Z3337⟩⟩,⟨⟨Z946,(R Z4830 u103 103),Z946,Z946⟩,⟨(R Z1760 u100 100),Z5732,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2512 113),Z6648,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3671,(R (R Z7440 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4015,(R Z7607 u40 40),(R u12 Z149 12)⟩,⟨Z1167,(R Z5275 u100 100),Z1167,Z1167⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6090,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2780,Z6850,Z2780,Z2780⟩⟩,⟨⟨Z353,(R Z4390 u103 103),(R (R Z7775 u40 40) u64 64),Z353⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨Z2224,(R (R (R Z6320 u16 16) u40 40) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3062 60),Z7017,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4675,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5564 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6540 u40 40),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3451,Z7278,Z3451,Z3451⟩⟩,⟨⟨(R u24 Z990 24),(R Z4866 u100 100),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1820,(R Z5777 u100 100),Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6696,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3716,(R (R Z7456 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R (R Z7461 u16 16) u40 40) u80 80),(R u65 Z20 65)⟩,⟨(R u24 Z996 24),(R Z4876 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1828,(R Z5794 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z6710 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z164,Z4031,(R Z7622 u64 64),Z164⟩,⟨(R Z1195 u88 88),Z5283,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2095 45),Z6102,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2785,(R Z6856 u40 40),Z2785,Z2785⟩⟩,⟨⟨Z380,Z4403,Z7780,Z380⟩,⟨(R u91 Z1393 91),(R Z5435 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2235,(R (R Z6330 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4768,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5579,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6550,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3458,(R (R Z7296 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7477 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1019,Z5201,Z1019,Z1019⟩,⟨Z1934,(R (R Z5972 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u113 Z2602 113),Z6760,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z4226,Z7715,Z244⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5325,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2156,Z6172,Z2156,Z2156⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6875,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z455,Z4462,(R (R Z7802 u40 40) u64 64),Z455⟩,⟨(R u60 Z1426 60),(R Z5471 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u12 Z2255 12),Z6382,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3202,(R Z7129 u40 40),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4790,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5620,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3547,(R (R Z7398 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R Z7521 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z5225 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1964,Z6012,Z1964,Z1964⟩,⟨(R (R Z2676 u120 120) u124 124),Z6793,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4296,(R Z7740 u64 64),(R Z295 u78 78)⟩,⟨Z1307,Z5366,Z1307,Z1307⟩,⟨Z2180,Z6224,Z2180,Z2180⟩,⟨(R u60 Z2959 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,(R Z4563 u100 100),Z7820,Z512⟩,⟨(R u93 Z1484 93),(R Z5511 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6434,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7195 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z922,Z4815,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5712 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2485 u80 80),(R Z6616 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3635,(R (R Z7417 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R Z7587 u64 64),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z5259,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,Z6058,Z1996,Z1996⟩,⟨(R u56 Z2746 56),(R Z6831 u40 40),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z331,Z4346,Z7759,Z331⟩,⟨Z1346,Z5401,Z1346,Z1346⟩,⟨Z2211,(R (R Z6294 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2999,(R Z6993 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z573 12),(R Z4623 u103 103),(R Z7847 u64 64),(R u12 Z573 12)⟩,⟨Z1500,(R Z5545 u100 100),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z7250,Z3353,Z3353⟩⟩,⟨⟨(R Z962 u27 27),(R Z4849 u100 100),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1770,Z5745,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3679,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),Z4884,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1838,(R Z5821 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z6725,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4190,Z7692,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1199 u88 88),Z5293,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6860 u40 40),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4416,(R Z7786 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1400 91),Z5441,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2239,(R (R Z6342 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5601,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z6560,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3464,(R (R Z7302 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1029,Z5208,Z1029,Z1029⟩,⟨(R Z1945 u40 40),Z5980,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2612 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4236,Z7720,(R u14 Z262 14)⟩,⟨(R u24 Z1218 24),(R Z5332 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2164,Z6182,Z2164,Z2164⟩,⟨(R u49 Z2907 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4515 u100 100),(R Z7806 u40 40),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1430 12),Z5476,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2260 12),(R Z6398 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3208,Z7153,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4794,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5627 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6592,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3569,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7532,Z88⟩,⟨(R u24 Z1099 24),Z5229,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6802,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4318,(R Z7744 u40 40),(R Z299 u78 78)⟩,⟨Z1323,(R Z5373 u100 100),Z1323,Z1323⟩,⟨Z2185,Z6238,Z2185,Z2185⟩,⟨Z2979,(R (R Z6944 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z525,(R Z4569 u100 100),Z7824,Z525⟩,⟨(R u93 Z1488 93),Z5515,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,(R (R Z7199 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z928,Z4819,Z928,Z928⟩,⟨Z1734,Z5719,Z1734,Z1734⟩,⟨(R u49 Z2505 49),(R Z6624 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R Z7597 u40 40),(R u65 Z126 65)⟩,⟨Z1146,Z5263,Z1146,Z1146⟩,⟨(R Z2001 u40 40),(R Z6070 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2751,Z6842,Z2751,Z2751⟩⟩,⟨⟨Z343,Z4364,(R Z7767 u64 64),Z343⟩,⟨Z1352,Z5418,Z1352,Z1352⟩,⟨Z2215,(R (R Z6306 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u91 Z3045 91),Z7006,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4632 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),Z5552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6524,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,Z7259,Z3375,Z3375⟩⟩,⟨⟨(R u91 Z970 91),Z4853,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1791,(R (R Z5761 u100 100) u103 103),Z1791,Z1791⟩,⟨Z2522,(R Z6672 u64 64),Z2522,Z2522⟩,⟨Z3703,(R (R Z7449 u16 16) u80 80),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1004,Z4896,Z1004,Z1004⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨Z2575,Z6743,Z2575,Z2575⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4200,Z7700,(R (R Z193 u76 76) u100 100)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5305,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6864,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4440 u103 103),Z7791,(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1407 91),Z5457,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2245 60),Z6350,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z750 u13 13),Z4777,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5608 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6568 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3491,(R Z7354 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),Z5213,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1953,Z5994,Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z4254,(R Z7729 u64 64),Z270⟩,⟨(R u24 Z1222 24),Z5341,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2171,Z6198,Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4531,(R (R Z7811 u40 40) u64 64),Z495⟩,⟨(R u91 Z1440 91),(R Z5483 u103 103),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6414,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7169 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,(R Z4803 u100 100),Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),Z5636,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2467,(R Z6600 u64 64),Z2467,Z2467⟩,⟨Z3614,(R (R Z7407 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,Z7546,(R u1 Z92 1)⟩,⟨Z1114,(R Z5237 u100 100),Z1114,Z1114⟩,⟨Z1973,(R Z6028 u64 64),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z6810 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z310,(R Z4331 u100 100),Z7748,Z310⟩,⟨Z1329,(R Z5377 u100 100),Z1329,Z1329⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨Z2991,Z6950,Z2991,Z2991⟩⟩,⟨⟨(R u91 Z555 91),(R Z4584 u100 100),(R Z7829 u64 64),(R u91 Z555 91)⟩,⟨(R u93 Z1492 93),Z5533,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6496,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z7210,Z3331,Z3331⟩⟩,⟨⟨Z933,Z4827,Z933,Z933⟩,⟨Z1755,(R Z5726 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6636,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3652,(R (R Z7437 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,Z7601,(R u65 Z130 65)⟩,⟨(R u24 Z1154 24),(R Z5270 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6082,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2777,(R Z6847 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z350 u103 103),(R Z4384 u100 100),(R Z7772 u40 40),(R Z350 u103 103)⟩,⟨Z1356,(R Z5423 u103 103),Z1356,Z1356⟩,⟨Z2221,(R (R Z6314 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u60 Z3056 60),(R Z7011 u40 40),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4656,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5559 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2335 45),Z6534,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3433,(R Z7270 u40 40),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4860 u100 100) u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5769 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6690,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3710,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z1008 24),Z5197,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1917 109),Z5958,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),Z6751,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4216 u100 100),(R Z7707 u40 40),(R u65 Z227 65)⟩,⟨(R u24 Z1209 24),(R Z5317 u100 100),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2146,Z6154,Z2146,Z2146⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6869,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4447,(R Z7798 u40 40),(R u65 Z434 65)⟩,⟨(R u91 Z1411 91),(R Z5464 u100 100),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 Z2250 60),Z6366,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3183 u61 61),Z7100,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z773 u80 80),Z4784,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5612 u100 100),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6576,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3500,(R Z7374 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R Z7500 u64 64),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),Z5217,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1960,Z6004,Z1960,Z1960⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6789 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z286,Z4262,Z7735,Z286⟩,⟨(R u93 Z1286 93),Z5347,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u60 Z2947 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4548,(R (R Z7816 u40 40) u64 64),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5494,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2297 45),Z6424,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7189 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z907,Z4807,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5708 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R Z6608 u40 40),Z2475,Z2475⟩,⟨Z3619,(R (R Z7413 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R Z7560 u64 64),(R u1 Z102 1)⟩,⟨Z1138,Z5241,Z1138,Z1138⟩,⟨Z1990,(R (R Z6042 u16 16) u80 80),Z1990,Z1990⟩,⟨Z2734,Z6815,Z2734,Z2734⟩⟩,⟨⟨Z321,(R Z4338 u103 103),(R Z7753 u64 64),Z321⟩,⟨Z1337,Z5388,Z1337,Z1337⟩,⟨Z2203,Z6272,Z2203,Z2203⟩,⟨(R Z2995 u124 124),Z6965,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4604,(R Z7836 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z5537,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R Z6504 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z7244,Z3339,Z3339⟩⟩,⟨⟨(R Z957 u27 27),Z4831,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1761 u100 100),Z5733,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3672,(R (R Z7441 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4019 u103 103),(R Z7608 u40 40),(R u12 Z158 12)⟩,⟨Z1186,(R Z5277 u103 103),Z1186,Z1186⟩,⟨(R (R Z2082 u100 100) u120 120),Z6092,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z2781 u120 120),Z6851,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z354,(R Z4391 u103 103),Z7776,Z354⟩,⟨(R u91 Z1388 91),Z5429,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,(R (R Z6322 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3066 60),(R Z7026 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4686,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5566,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6542,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3452,Z7280,Z3452,Z3452⟩⟩,⟨⟨Z992,(R Z4868 u103 103),Z992,Z992⟩,⟨Z1821,(R Z5781 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z6698 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3718,(R (R Z7457 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z21 65)⟩,⟨Z997,(R Z4877 u103 103),Z997,Z997⟩,⟨Z1832,Z5802,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6712 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z4032,(R Z7626 u64 64),Z173⟩,⟨(R Z1196 u88 88),(R Z5286 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,Z6106,Z2107,Z2107⟩,⟨(R Z2786 u120 120),(R Z6857 u40 40),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z383,Z4404,(R Z7781 u64 64),Z383⟩,⟨(R u91 Z1394 91),Z5436,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2236,(R (R Z6334 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4769,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1552 u78 78),(R Z5598 u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2361 109),Z6552,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,(R (R Z7298 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨Z1941,Z5974,Z1941,Z1941⟩,⟨(R u113 Z2603 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z4227,Z7716,Z247⟩,⟨(R u24 Z1215 24),Z5329,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2157,(R (R Z6174 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6877 u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z459,Z4464,(R Z7803 u40 40),Z459⟩,⟨(R u12 Z1427 12),(R Z5473 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u60 Z2256 60),Z6386,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3205,Z7130,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4791 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,Z5623,Z1639,Z1639⟩,⟨(R (R Z2456 u40 40) u64 64),Z6586,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3561,(R (R Z7400 u16 16) u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7522,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5226,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1965,Z6014,Z1965,Z1965⟩,⟨(R (R Z2677 u100 100) u120 120),Z6797,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z296,Z4306,(R Z7741 u40 40),Z296⟩,⟨Z1311,Z5367,Z1311,Z1311⟩,⟨Z2182,Z6228,Z2182,Z2182⟩,⟨(R u60 Z2962 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4564 u100 100),Z7821,(R u12 Z513 12)⟩,⟨(R u93 Z1485 93),Z5512,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R (R Z7196 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z923,(R Z4816 u100 100),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5715 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2486 u80 80),(R Z6618 u40 40),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3639,(R (R Z7418 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R Z7589 u40 40),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),(R Z5260 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1998 u40 40),Z6062,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2748 56),Z6839,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z332,Z4350,Z7760,Z332⟩,⟨Z1347,Z5403,Z1347,Z1347⟩,⟨Z2212,(R (R Z6296 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7001 u40 40),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4625 u103 103),(R Z7851 u64 64),(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),(R Z5546 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,Z7251,Z3357,Z3357⟩⟩,⟨⟨(R u91 Z967 91),Z4850,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1771,(R (R Z5753 u100 100) u103 103),Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z6664,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,(R (R Z7446 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z25 65)⟩,⟨(R u24 Z1001 24),Z4887,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1839 u40 40),(R Z5823 u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2556 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4194,Z7693,(R Z190 u100 100)⟩,⟨Z1200,Z5296,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2797 56),(R Z6861 u40 40),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4426,Z7787,(R Z402 u88 88)⟩,⟨(R u91 Z1402 91),(R Z5454 u100 100),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2240,(R (R Z6344 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4774 u100 100),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5602,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6562,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3465,(R (R Z7303 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1030,Z5209,Z1030,Z1030⟩,⟨(R Z1946 u40 40),Z5986,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2613 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4246,Z7721,(R u14 Z264 14)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5333,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2165,Z6184,Z2165,Z2165⟩,⟨(R u113 Z2921 113),Z6894,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4516 u100 100),(R (R Z7807 u40 40) u64 64),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u60 Z1431 60),Z5479,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6400 u64 64),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3209,Z7154,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5630 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6594,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3589,(R (R Z7404 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z7534,(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z5230,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨Z2681,Z6803,Z2681,Z2681⟩⟩,⟨⟨Z300,Z4320,(R Z7745 u40 40),Z300⟩,⟨Z1325,(R (R Z5374 u100 100) u103 103),Z1325,Z1325⟩,⟨Z2186,Z6242,Z2186,Z2186⟩,⟨Z2982,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u91 Z550 91),(R Z4571 u100 100),(R Z7826 u64 64),(R u91 Z550 91)⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z6446 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R (R Z7200 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z930,Z4820,Z930,Z930⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R (R Z7434 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,Z7598,(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z5266,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u40 40),Z6074,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2754,Z6843,Z2754,Z2754⟩⟩,⟨⟨Z347,Z4370,(R Z7769 u40 40),Z347⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨Z2217,(R (R Z6308 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7008 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4642 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1505 29),Z5553,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6528,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3382,(R Z7266 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z971 91),Z4854,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1811,(R (R Z5762 u100 100) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z6674,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3706,(R (R Z7450 u16 16) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R (R Z7470 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1005,Z5193,Z1005,Z1005⟩,⟨(R u45 Z1873 45),Z5845,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z6745,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4210,(R Z7704 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1206 24),Z5313,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2136,(R Z6138 u40 40),Z2136,Z2136⟩,⟨(R (R Z2835 u120 120) u127 127),Z6865,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z406,Z4442,Z7792,Z406⟩,⟨(R u91 Z1408 91),Z5458,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u12 Z2246 12),Z6352,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7088,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z767,Z4778,Z767,Z767⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5609 u100 100) u103 103),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u45 Z2395 45),(R Z6570 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,(R Z7362 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7490,(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R Z5214 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1954,Z5996,Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,Z4256,Z7730,Z276⟩,⟨Z1254,(R Z5342 u100 100),Z1254,Z1254⟩,⟨Z2172,Z6200,Z2172,Z2172⟩,⟨(R u113 Z2934 113),Z6925,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4534,(R Z7812 u40 40),Z505⟩,⟨(R u91 Z1441 91),(R Z5486 u103 103),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6416,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z904,Z4804,Z904,Z904⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨Z2469,(R Z6602 u40 40),Z2469,Z2469⟩,⟨Z3615,(R (R Z7409 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,Z7547,(R u1 Z99 1)⟩,⟨Z1127,Z5238,Z1127,Z1127⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z6811,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,(R Z4332 u100 100),Z7749,Z315⟩,⟨Z1330,(R Z5380 u100 100),Z1330,Z1330⟩,⟨Z2197,(R Z6262 u40 40),Z2197,Z2197⟩,⟨Z2992,(R Z6951 u40 40),Z2992,Z2992⟩⟩,⟨⟨Z556,(R Z4591 u103 103),Z7830,Z556⟩,⟨(R u93 Z1493 93),(R Z5534 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6498,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R Z7219 u40 40),Z3333,Z3333⟩⟩,⟨⟨Z934,(R Z4828 u100 100),Z934,Z934⟩,⟨Z1756,(R Z5727 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6640,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3653,(R (R Z7438 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z139,(R Z4010 u100 100),(R Z7605 u40 40),Z139⟩,⟨(R u24 Z1155 24),(R Z5271 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6086,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2778,(R Z6848 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R Z351 u103 103),Z4386,(R Z7773 u40 40),(R Z351 u103 103)⟩,⟨Z1357,Z5424,Z1357,Z1357⟩,⟨Z2222,(R (R Z6316 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u60 Z3060 60),(R Z7014 u40 40),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4666,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1509 29),(R Z5560 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6536,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3434,(R (R Z7271 u40 40) u64 64),Z3434,Z3434⟩⟩,⟨⟨Z985,(R Z4861 u100 100),Z985,Z985⟩,⟨(R Z1815 u100 100),(R Z5772 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2528 49),Z6692,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3712,(R (R Z7454 u16 16) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1009,(R Z5198 u100 100),Z1009,Z1009⟩,⟨(R Z1920 u103 103),Z5960,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6755,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R Z7708 u40 40),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5318,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2150,Z6156,Z2150,Z2150⟩,⟨(R u56 Z2841 56),Z6870,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R Z7799 u40 40),(R u65 Z441 65)⟩,⟨(R u91 Z1412 91),(R (R Z5465 u100 100) u103 103),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u12 Z2251 12),Z6368,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3195,(R Z7106 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z774 u80 80),Z4785,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5615 u100 100),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2409 109),Z6578,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,(R (R Z7376 u40 40) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7512,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5220,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6790 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z289,Z4270,Z7736,Z289⟩,⟨(R u93 Z1287 93),Z5350,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,⟨Z2952,(R (R Z6936 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z509 u76 76),(R Z4555 u100 100),(R (R Z7817 u40 40) u64 64),(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),Z5497,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6426,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7191 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z908,Z4808,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5709 u100 100) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R Z6610 u40 40),Z2478,Z2478⟩,⟨Z3620,(R (R Z7414 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3934 u100 100),(R Z7563 u64 64),(R u1 Z103 1)⟩,⟨Z1139,Z5242,Z1139,Z1139⟩,⟨Z1993,(R (R Z6044 u16 16) u80 80),Z1993,Z1993⟩,⟨(R u56 Z2737 56),(R Z6817 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z323,(R Z4340 u103 103),Z7754,Z323⟩,⟨Z1342,(R Z5392 u103 103),Z1342,Z1342⟩,⟨Z2205,Z6278,Z2205,Z2205⟩,⟨(R Z2996 u124 124),Z6968,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4614,(R Z7839 u64 64),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6508,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,Z7245,Z3341,Z3341⟩⟩,⟨⟨(R Z958 u27 27),Z4832,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1762 u100 100),Z5736,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2514 113),Z6656,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3674,(R (R Z7442 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4020 u103 103),Z7612,(R u12 Z159 12)⟩,⟨Z1187,Z5278,Z1187,Z1187⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R Z2782 u120 120),Z6852,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4392 u103 103),Z7777,(R u24 Z356 24)⟩,⟨(R u91 Z1389 91),Z5432,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2229,(R (R Z6324 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u60 Z3067 60),(R (R Z7038 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4687,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5570,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6544,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R Z7282 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z993,Z4869,Z993,Z993⟩,⟨Z1822,(R Z5789 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z6700 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3719,(R (R Z7458 u16 16) u80 80),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35998 ok35998)
