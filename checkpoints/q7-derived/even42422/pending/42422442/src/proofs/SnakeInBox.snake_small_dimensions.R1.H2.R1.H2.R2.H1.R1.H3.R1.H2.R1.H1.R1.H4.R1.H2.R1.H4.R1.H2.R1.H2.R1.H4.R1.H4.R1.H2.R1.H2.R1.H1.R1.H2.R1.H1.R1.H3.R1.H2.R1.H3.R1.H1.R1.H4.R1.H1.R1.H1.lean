import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26680 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918829992434565166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 7379562416274619760686) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 972885282054144068) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664576181) (lf 108863999754296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490069641) (lf 1135017070347386952) (lf 13490069641) (lf 13490069641)) (node (lf 65424633159703) (lf 12885426230) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 8707691939896383438856) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 9002983986652628320312) (lf 3326211) (lf 3326211))) (node (node (lf 3422740499) (lf 79170072133648) (lf 3422740499) (lf 3422740499)) (node (lf 4228309023) (lf 8855446071655795523656) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 6051198666989325418510) (lf 7315726437) (lf 7315726437)) (node (lf 3490125) (lf 140753461166160) (lf 3490125) (lf 3490125))) (node (node (lf 6510092305) (lf 9298023791147809767454) (lf 6510092305) (lf 6510092305)) (node (lf 57729796874309) (lf 1130534357884059662) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 972859988790345750) (lf 132507057823917) (lf 132507057823917)) (lf 918813493921603600))) (node (node (node (lf 1409359877) (lf 98966985883700) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 112161863598126) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461298454544) (lf 138003205521488) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986913385) (lf 13288210502) (lf 7986913385) (lf 7986913385))) (node (node (lf 95117487743115) (lf 123156241842254) (lf 95117487743115) (lf 95117487743115)) (node (lf 12886417588) (lf 123151745400886) (lf 12886417588) (lf 12886417588)) (node (lf 8389369933) (lf 1044909887320621064) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 1153030369411907652) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283283) (lf 1134986279256702992) (lf 117110136283283) (lf 117110136283283)) (node (lf 140750441922744) (lf 1008922871206674510) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 17181032462) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 1153056760912593012) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 8855392005370522796062) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502109321) (lf 11007123492) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211023) (lf 134151425392676) (lf 7584211023) (lf 7584211023)) (lf 783715955963707422))) (node (node (node (lf 13221666949) (lf 131952334995510) (lf 13221666949) (lf 13221666949)) (node (lf 1089970077883973778) (lf 900818886352879668) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400518164) (lf 1108016360619688046) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056435) (lf 134154915053656) (lf 2056435) (lf 2056435))) (node (node (lf 43433863553039) (lf 16912449603) (lf 43433863553039) (lf 43433863553039)) (node (lf 2056383) (lf 918839882334961728) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 81373255860236) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 1153056757691367492) (lf 3375413) (lf 3375413))) (node (node (lf 14563860617) (lf 783713200205316126) (lf 14563860617) (lf 14563860617)) (node (lf 117111747322053) (lf 9298240000213807661152) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023)) (node (node (lf 7046750217) (lf 11543167020) (lf 7046750217) (lf 7046750217)) (node (lf 59928551661581) (lf 12349300792) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695761) (lf 8560181053094384680996) (lf 62129722695761) (lf 62129722695761)) (lf 954870333990141982))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 11208351879) (lf 11208351879)) (node (lf 134702859493557) (lf 112162266251316) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 7969741112153366380552) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 17181868148) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1140973581) (lf 7379472327789397770256) (lf 1140973581) (lf 1140973581)) (node (lf 499757) (lf 9298167925027583557696) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 1153049061244076102) (lf 3473729) (lf 3473729))) (node (node (lf 1302559) (lf 8264952079822667284510) (lf 1302559) (lf 1302559)) (node (lf 109964519030918) (lf 1130538755527983112) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906726091) (lf 7231862349700968775702) (lf 15906726091) (lf 15906726091)) (lf 3383707)) (node (node (lf 11611234443) (lf 1008900880974069804) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 16375832692) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986913395) (lf 127554489745446) (lf 7986913395) (lf 7986913395)) (lf 864785697394393132)))) (node (node (node (node (lf 1335429) (lf 954858784151855150) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 105564793733166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1130534361507938372) (lf 62127843418185) (lf 62127843418185)) (node (lf 134705544077493) (lf 129754720993336) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11476770955) (lf 954875276826345539) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 954873077803057206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 8707745983091911983112) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1153049060304551992) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 105562780467216) (lf 14161191059) (lf 14161191059)) (node (lf 516127) (lf 1008918473160114252) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 6789140487533087719438) (lf 7852564549) (lf 7852564549)) (node (lf 3539279) (lf 8781695132953935151192) (lf 3539279) (lf 3539279))) (node (node (lf 1351843) (lf 7822338308443889827870) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 16845537300) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 7969741127546529169444) (lf 139104127590605) (lf 139104127590605)) (lf 954842291477438480))) (node (node (node (lf 4630618117) (lf 1008905283517022260) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 954858784151945262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933395) (lf 130852286480464) (lf 5704933395) (lf 5704933395)) (node (lf 7986815033) (lf 130855172161606) (lf 7986815033) (lf 7986815033))) (node (node (lf 112709673787525) (lf 131954482479182) (lf 112709673787525) (lf 112709673787525)) (node (lf 516147) (lf 1008922871206674486) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1107960283043332104) (lf 15101305037) (lf 15101305037)) (node (lf 3375401) (lf 1071964470836330564) (lf 3375401) (lf 3375401))) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 16912449614) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 891790796914212878) (lf 7986798663) (lf 7986798663)) (lf 3473761)) (node (node (lf 6912598055) (lf 138549069316126) (lf 6912598055) (lf 6912598055)) (node (lf 972888033719779464) (lf 1044925283906158628) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 7305739405685070168100) (lf 132507192090799) (lf 132507192090799)) (lf 878300893987373086))) (node (node (node (lf 2617319431) (lf 900827140743299136) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 1008905279020384308) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 8707493781512778776584) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436585663037500) (lf 130857453863016) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 96216999387275) (lf 1135039058432458864) (lf 96216999387275) (lf 96216999387275)) (node (lf 1400987) (lf 954868679756595264) (lf 1400987) (lf 1400987)) (node (lf 6510288977) (lf 7231862344203410636812) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 1071965570347958342) (lf 3522869) (lf 3522869))) (node (node (lf 14564139157) (lf 783713201815928862) (lf 14564139157) (lf 14564139157)) (node (lf 8412670172896167502018) (lf 16845438984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 925801) (lf 101165002326036) (lf 925801) (lf 925801)) (lf 3449251)) (node (node (lf 7046897673) (lf 8265006130714777223212) (lf 7046897673) (lf 7046897673)) (node (lf 130305886871749) (lf 13288824902) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662138960) (lf 1153030367264423972) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1008895937332641822))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 1080962874132250676) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 107761266884616) (lf 14564368585) (lf 14564368585)) (node (lf 141304224686305) (lf 8560172056890246201400) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 44531361882121) (lf 783705505234534416) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559213) (lf 8265060189303468556360) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 8781478918390379118604) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 1062968266563715152) (lf 3195205) (lf 3195205))) (node (node (lf 855771350710796430) (lf 918821190502891550) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 9002749780780306956310) (lf 62129722712141) (lf 62129722712141)) (lf 3506559)) (node (node (lf 8633859947400709554314) (lf 123156845821996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 2097307) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275)) (lf 918841537910636588)))) (node (node (node (node (lf 1335431) (lf 1080971124630487086) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 900815588220796974) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 138001997496390) (lf 62127843418129) (lf 62127843418129)) (node (lf 1103514964915290292) (lf 17181376568) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7453250302387237781643) (lf 1080976068271767619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655861) (lf 1135017065582231606) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 891787498379329544) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 1153055657374416952) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 109960827043856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565935485086) (lf 8265096220299510841420) (lf 105565935485086) (lf 105565935485086)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477)) (node (lf 3391829) (lf 9076897081329353392216) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 9298077834343338311710) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 10403102742) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298240007368016167116) (lf 101166076067876) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 105564055535670) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 116559910174766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089987672217763986) (lf 1130531064315183192) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7852466233) (lf 15838576720) (lf 7852466233) (lf 7852466233))) (node (node (lf 918813498284261508) (lf 14228676692) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564861) (lf 1080987063388209206) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 8707908112678497615880) (lf 16980353229) (lf 16980353229)) (node (lf 3375405) (lf 8560262135479863541828) (lf 3375405) (lf 3375405))) (node (node (lf 1252017190627065862) (lf 774706000950558750) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 972855590743834638) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 126455515504802) (lf 7379481350381815316524) (lf 126455515504802) (lf 126455515504802)) (node (lf 1044953874296242312) (lf 891803996086911014) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080995317913796782) (lf 8781478931584518651940) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864777994370547742))) (node (node (node (lf 2617434119) (lf 105558351306816) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 9298023803242437673012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 8707529810309797806088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224719085) (lf 130857722298476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 96217938911371) (lf 6641539514444890226704) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548349) (lf 1135012667535769664) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 91268860657676) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473719) (lf 8560262136579375169606) (lf 3473719) (lf 3473719))) (node (node (lf 118759605059732) (lf 8855220868584682405918) (lf 118759605059732) (lf 118759605059732)) (node (lf 8412670172895966150788) (lf 1130512367248523272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461640) (lf 1044916484390387732) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375485)) (node (node (lf 1333122668064702472) (lf 109962706092076) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 121509793800333) (lf 14496784472) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363561) (lf 9076843009546522525732) (lf 141303419363561) (lf 141303419363561)) (lf 1080950779504255006))) (node (node (node (lf 4899086345) (lf 954873085252239432) (lf 4899086345) (lf 4899086345)) (node (lf 9002839869819446395028) (lf 131953475846196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154291384394) (lf 127552476479496) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304157569248) (lf 9002902921859335503928) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 79724123619464) (lf 9297942718657935556624) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091053) (lf 1008916274136858696) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1044912086343876620) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 1062977062656868432) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140077751713934) (lf 1008893184392478750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 747682759824424974) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 17181098006) (lf 68727060930637) (lf 68727060930637)) (lf 878296495001272336)) (node (node (lf 11068532865973856059428) (lf 9298167914032467279916) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644899552838074382) (lf 1130522266074546232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 9076689888258703278118) (lf 2007157) (lf 2007157)) (lf 1008900885470511148)))) (node (node (node (node (lf 1597579) (lf 98966985687092) (lf 1597579) (lf 1597579)) (node (lf 11142328842320922066958) (lf 8855337970971087274030) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192721) (lf 1130531063107223622) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577872102) (lf 127556503011396) (lf 16577872102) (lf 16577872102))) (node (node (lf 5167521805) (lf 116553870327875) (lf 5167521805) (lf 5167521805)) (node (lf 4362543157) (lf 1008918473160097846) (lf 4362543157) (lf 4362543157)) (node (lf 794717) (lf 9002902895471056437256) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773))) (node (node (lf 5704687637) (lf 8265060158517142978576) (lf 5704687637) (lf 5704687637)) (node (lf 141300197728441) (lf 138552156323916) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 9530114062) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 9076897090125446414440) (lf 3391835) (lf 3391835))) (node (node (lf 99517413499013) (lf 1080950779504345118) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 972862741730230294) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298226494919463764140) (lf 118758262374436) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1134996725959720976))) (node (node (node (lf 10000375941) (lf 548918) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 131953073193006) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 1130533264412213352) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693418338862694456) (lf 2097232) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 918828891648401540) (lf 1135023667417153620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2056381) (lf 7822320312737077985344) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 9003074032256896827400) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 8707908145663846449220) (lf 3359023) (lf 3359023))) (node (node (lf 10134659209) (lf 94568603549726) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115943860034904130) (lf 9298239993616737894484) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 90169885884436) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 2617548809) (lf 7822230229749414133804) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 1130522264866586662) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7305793448880598712356) (lf 1974385) (lf 1974385)) (lf 89620801503262))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 109963242962996) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 7969732104954111623176) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 134156391448686) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 783713206245908618) (lf 86871082516496) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389140541) (lf 123158187999296) (lf 8389140541) (lf 8389140541)) (node (lf 140752589652184) (lf 9395896332) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522875) (lf 8707908146763358076998) (lf 3522875) (lf 3522875))) (node (node (lf 1269907) (lf 7527082316872943042590) (lf 1269907) (lf 1269907)) (node (lf 12027736546106405347394) (lf 1130531058946473992) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131957033582792) (lf 9076870022348193775636) (lf 131957033582792) (lf 131957033582792)) (lf 3473789)) (node (node (lf 7181017131) (lf 112161729380396) (lf 7181017131) (lf 7181017131)) (node (lf 990904631520952460) (lf 15838961772) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990184) (lf 1153056755543883812) (lf 132507124990184) (lf 132507124990184)) (lf 1135014319085289502))) (node (node (node (lf 13490004103) (lf 1008916274136809539) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508519) (lf 900825483422728246) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 17180983304) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 1071957873766563896) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 9731948680) (lf 98965710602256) (lf 9731948680) (lf 9731948680)) (node (lf 4362592303) (lf 8855392028460266979400) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 8707836057283482812428) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 140753058463824) (lf 3260743) (lf 3260743))) (node (node (lf 6510092319) (lf 864777995108745246) (lf 6510092319) (lf 6510092319)) (node (lf 57730333745223) (lf 1130512367651176462) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792233005) (lf 891795194960723990) (lf 68726792233005) (lf 68726792233005)) (lf 864780748316999696)) (node (node (lf 11068532865973856010252) (lf 95662746550318) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535523155985) (lf 891820488761327684) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 1153052357631524902) (lf 8389566517) (lf 8389566517)) (lf 810743601377476654))))) (node (node (node (node (node (lf 1106053) (lf 95662746656814) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 7527136368864564609070) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 1130522266879852612) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461525) (lf 12348686392) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 900799099506311300) (lf 112161125417036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855654) (lf 1008911876090232886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 882780299124572168) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 9076770962947600744504) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 9664118800) (lf 5570224147) (lf 5570224147)) (node (lf 516151) (lf 9298167929425630068808) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 6051207674188580175886) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 1108019656671526992) (lf 3359055) (lf 3359055))) (node (node (lf 319523) (lf 900806792127774750) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 1107970730014720014) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091597) (lf 1044917583902015510) (lf 139104396091597) (lf 139104396091597)) (lf 918841536031588368))) (node (node (node (lf 4630585349) (lf 954862087988478004) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 8265060175009817395246) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461164236816) (lf 127553751547984) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986913369) (lf 118760544075846) (lf 7986913369) (lf 7986913369))) (node (node (lf 112709673787531) (lf 131948912164899) (lf 112709673787531) (lf 112709673787531)) (node (lf 516157) (lf 131948912164918) (lf 516157) (lf 516157)) (node (lf 761933) (lf 1062924286098538504) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 972885277557784644) (lf 3359007) (lf 3359007))) (node (node (lf 12147925125) (lf 116557896908816) (lf 12147925125) (lf 12147925125)) (node (lf 140750441906360) (lf 1080980466318344270) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 7305793436785970806798) (lf 7047274567) (lf 7047274567)) (lf 3375457)) (node (node (lf 8412526040113556504708) (lf 9298113863140357341214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 16845668388) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 135250937036836) (lf 7584210991) (lf 7584210991)) (lf 783713201077731358))) (node (node (node (lf 13221798021) (lf 138549404860470) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 918833285130797108) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1130538762775740532) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 135254426697816) (lf 2056427) (lf 2056427))) (node (node (lf 43433863667727) (lf 16913031292) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466539) (lf 7822338327135587500096) (lf 1466539) (lf 1466539)) (node (lf 15034212510) (lf 6051207673089068548108) (lf 15034212510) (lf 15034212510)) (node (lf 3391797) (lf 972886377069412422) (lf 3391797) (lf 3391797))) (node (node (lf 14564139159) (lf 7084333437505344225310) (lf 14564139159) (lf 14564139159)) (node (lf 112713432342661) (lf 738675560167014408) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 8781388850795878055956) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 3825508361) (lf 1008900880973873196) (lf 3825508361) (lf 3825508361)) (node (lf 100344827939109294114947140) (lf 16845832248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992464) (lf 8781541981979301953572) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 1135012670153392192) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 8265060178308352278580) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054346960968) (lf 8707610875103090622472) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 210014640521278) (lf 17181884534) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 44531361898509) (lf 94567664025616) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107757) (lf 9298239982621621616704) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 134149814779916) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 9076897071433748742214) (lf 3522881) (lf 3522881))) (node (node (lf 2080563215) (lf 8855247890182446678046) (lf 2080563215) (lf 2080563215)) (node (lf 1035937878814244998) (lf 10403020812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 7305649325995941199894) (lf 15906726059) (lf 15906726059)) (lf 3408255)) (node (node (lf 15772000427) (lf 1080958476085739564) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806791) (lf 16846323828) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 129753513033766) (lf 16577896691) (lf 16577896691)) (lf 900814494413422636)))) (node (node (node (node (lf 1597573) (lf 11677491246) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 8265006131814288850990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388905489) (lf 1130537660042870852) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135041812513980628) (lf 130854232637496) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13624254603) (lf 954875284275494988) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 13422362678) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 9002893888271801679880) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 8781713129760258621496) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 1080976068271784012) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 7231862345302922264590) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 9003056061838852423768) (lf 3178833) (lf 3178833))) (node (node (lf 1368227) (lf 112160789856286) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 1130511268542185492) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590573) (lf 8560036937906308562980) (lf 139104127590573) (lf 139104127590573)) (lf 954870333050617872))) (node (node (node (lf 2483200005) (lf 1080962877555081268) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 11677581358) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 138005084799056) (lf 16309199059) (lf 16309199059)) (node (lf 7986683961) (lf 17181491270) (lf 7986683961) (lf 7986683961))) (node (node (lf 112711552868493) (lf 138546787237955) (lf 112711552868493) (lf 112711552868493)) (node (lf 516139) (lf 15033172022) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 140746615816200) (lf 16980386013) (lf 16980386013)) (node (lf 3408169) (lf 1098986069003206724) (lf 3408169) (lf 3408169))) (node (node (lf 954862087049461892) (lf 131951059927056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 680003) (lf 1080987063388209230) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 7969885230639977381902) (lf 6912794663) (lf 6912794663)) (lf 3490145)) (node (node (lf 3691307015) (lf 8855446048566051340318) (lf 3691307015) (lf 3691307015)) (node (lf 1044945627757707400) (lf 11141341222) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192058031) (lf 7969822192339821985828) (lf 132507192058031) (lf 132507192058031)) (lf 89620801306654))) (node (node (node (lf 4764803079) (lf 918839888039215168) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864357) (lf 7822284277342989189172) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585662906428) (lf 134155988795496) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 87420906365063) (lf 1135039055815114819) (lf 87420906365063) (lf 87420906365063)) (node (lf 2056363) (lf 12885540928) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 7305649320498383061004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 1098987168514834502) (lf 3359031) (lf 3359031))) (node (node (lf 14564139145) (lf 7822203200455068467230) (lf 14564139145) (lf 14564139145)) (node (lf 7822338331541218279556) (lf 882790748243132424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 127553281785876) (lf 7584161865) (lf 7584161865)) (lf 3539321)) (node (node (lf 1333096278577676296) (lf 7527172396562072010796) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 112713566560397) (lf 16845946950) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792527921232) (lf 8560262117887677497380) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1008913529518686238))) (node (node (node (lf 7305658333200028598407) (lf 109962102161480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272265) (lf 108860778528776) (lf 15101272265) (lf 15101272265)) (node (lf 141304224686273) (lf 8781532985775163473976) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5435957261) (lf 95667175669776) (lf 5435957261) (lf 5435957261)) (node (lf 16980123837) (lf 8855355999663247949896) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 7969876222341210996748) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 1071975465952673872) (lf 3227973) (lf 3227973))) (node (node (lf 999886538786652302) (lf 86866653528094) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 140754333827084) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 9076536757075279380502) (lf 68726792478765) (lf 68726792478765)) (lf 3539327)) (node (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 2097403) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 17181229094) (lf 16577880243) (lf 16577880243)) (lf 107213927071788)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 7822320302841473335342) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 972886381565771846) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135041811574325428) (lf 108864805060676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1155085) (lf 1080976073842098252) (lf 1155085) (lf 1155085)) (node (lf 4362543159) (lf 112155421147190) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 7969885227341442498568) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 1153056756886061112) (lf 3277077) (lf 3277077))) (node (node (lf 1220629) (lf 8265042144118633463824) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 8855392030659290234956) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 8781388847497343172622) (lf 15638241445) (lf 15638241445)) (node (lf 3424597) (lf 1153056759033544792) (lf 3424597) (lf 3424597))) (node (node (lf 3557138469) (lf 954849988058923038) (lf 3557138469) (lf 3557138469)) (node (lf 119310502125765) (lf 16845553686) (lf 119310502125765) (lf 119310502125765)) (node (lf 9298240007368016167084) (lf 107763145932836) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1008895936393117712))) (node (node (node (lf 10000343173) (lf 109955995164726) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 8265096203806836424750) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1130533263338471512) (lf 1744981) (lf 1744981)) (node (lf 7047159865) (lf 15972810832) (lf 7047159865) (lf 7047159865))) (node (node (lf 7527046280383705464964) (lf 1080980466318344259) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1548467) (lf 1135030259721961526) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 9003056017858387312648) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8707836088069808390212) (lf 3391789) (lf 3391789))) (node (node (lf 10671546515) (lf 7379472335485979164702) (lf 10671546515) (lf 10671546515)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1044913185855504398) (lf 15638257831) (lf 15638257831)) (lf 3260771)) (node (node (lf 126455045701766) (lf 95669054717996) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302231115) (lf 1130512369261789222) (lf 5302231115) (lf 5302231115)) (node (lf 131957436268718) (lf 9002839860469435924516) (lf 131957436268718) (lf 131957436268718)) (lf 878307491057238046))) (node (node (node (lf 4764917767) (lf 954868685058244672) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 7527172400960118521908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 7305586267904576503816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224653533) (lf 134156257230956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 96217938911367) (lf 711647909585862672) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575925) (lf 116561118134336) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 101164465455116) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 8707836089169320017990) (lf 3359035) (lf 3359035))) (node (node (lf 118759605059720) (lf 9297942726354516951070) (lf 118759605059720) (lf 118759605059720)) (node (lf 1630279) (lf 137997836746760) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 1062930883168305172) (lf 131957033582820) (lf 131957033582820)) (lf 3391869)) (node (node (lf 1400875) (lf 8265042159511796252716) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 16846094424) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419347177) (lf 9076870031144286797860) (lf 141303419347177) (lf 141303419347177)) (lf 1080971123556745246))) (node (node (node (lf 9740205138888510980100) (lf 13422362691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 129751499767816) (lf 1827037) (lf 1827037)) (node (lf 141304157569216) (lf 9076689898154307928120) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 79724123619464) (lf 7379508356586416799760) (lf 79724123619464) (lf 79724123619464)) (node (lf 1135012671898681516) (lf 1080973869248528456) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925315) (lf 1062926485121794060) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 1071984262045827152) (lf 3162439) (lf 3162439))) (node (node (lf 253969) (lf 1080950779504148510) (lf 253969) (lf 253969)) (node (lf 48933703852103) (lf 10403037198) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930605) (lf 7305793441184017317910) (lf 68727060930605) (lf 68727060930605)) (lf 810737552788455440)) (node (node (lf 11068532857727317475340) (lf 98967723868206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523156041) (lf 1130533261190987832) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566579) (lf 1107976775717748774) (lf 8389566579) (lf 8389566579)) (lf 1080971124496269356)))) (node (node (node (node (lf 7158066364012550996100) (lf 864790095440904244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 9298059828740921819182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 101553901350691461298487368) (lf 1071965573368102982) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023666) (lf 130855037943876) (lf 2023666) (lf 2023666))) (node (node (lf 42334217707533) (lf 1335374) (lf 42334217707533) (lf 42334217707533)) (node (lf 466997) (lf 1135019264605519926) (lf 466997) (lf 466997)) (node (lf 6241820749) (lf 9076689871766028861448) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 8707755023276515573828) (lf 3440925) (lf 3440925))) (node (node (lf 10182981059645083369476) (lf 9664315408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115624304824) (lf 8855446073854818779212) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 118756785979406) (lf 16443547845) (lf 16443547845)) (node (lf 3440987) (lf 1153055660595642472) (lf 3440987) (lf 3440987))) (node (node (lf 810742502000967812) (lf 1134993975838097438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119310502125705) (lf 1044920335768289302) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298240007367613317292) (lf 127554355527716) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1135014318145765392))) (node (node (node (lf 11074117765) (lf 1597494) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 138550143057966) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1130534363923857512) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693418338057388088) (lf 127557845188696) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 109964048269376) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 1153051256106614792) (lf 778319) (lf 778319)) (node (lf 3457327) (lf 9003056050843736145988) (lf 3457327) (lf 3457327))) (node (node (lf 12416376981) (lf 8264916051025648255006) (lf 12416376981) (lf 12416376981)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 6789140490831622602772) (lf 16577781959) (lf 16577781959)) (lf 3375473)) (node (node (lf 7046750245) (lf 98967589650476) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162629) (lf 1044926383417786406) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 7969876235535350530084) (lf 62129856946281) (lf 62129856946281)) (lf 86866653634590))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 8265042163909842763828) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287332425) (lf 8707601867903835865096) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513899808129212) (lf 135255903092846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 783713206245908614) (lf 8264852992934283558928) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4094074925) (lf 131954281152576) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 118756651761676) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8781695123058330501190) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 810734799580200990) (lf 1269899) (lf 1269899)) (node (lf 98531217785703672605851654) (lf 1130533257969762312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033566408) (lf 6125057705276382412822) (lf 131957033566408) (lf 131957033566408)) (lf 3506557)) (node (node (lf 3154468875) (lf 8265060173910305767468) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 16846258284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753663541484) (lf 101166210285606) (lf 140753663541484) (lf 140753663541484)) (lf 783720904101576748))) (node (node (node (lf 9731907717) (lf 1080973869248479299) (lf 9731907717) (lf 9731907717)) (node (lf 65424767508503) (lf 918839882200645686) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 7305739390291907379208) (lf 1810587) (lf 1810587)) (node (lf 1157563658807279808) (lf 1098979471933440056) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 9731932296) (lf 8264952072126085890064) (lf 9731932296) (lf 9731932296)) (node (lf 4362592287) (lf 123158724870216) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 9003074034455920082956) (lf 1597603) (lf 1597603)) (node (lf 3342663) (lf 1099008059235991632) (lf 3342663) (lf 3342663))) (node (node (lf 532497) (lf 105563719991326) (lf 532497) (lf 532497)) (node (lf 48933166964745) (lf 85221681266702) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 7969885235038023893014) (lf 132507057873069) (lf 132507057873069)) (lf 864770297789153296)) (node (node (lf 95119232770189) (lf 954858784151748654) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 1130512371275055172) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 9076897053841562697766) (lf 7852564533) (lf 7852564533)) (lf 95668450803758))))) (node (node (node (node (node (lf 1138821) (lf 107214061289518) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 864786791201767470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434513) (lf 1044942876092203076) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664461493) (lf 118759604551736) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1006739467) (lf 112155421147203) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 918844280247222326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 7969876220142187741192) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 9003056044246666379320) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 1008885487811084304) (lf 10134659219) (lf 10134659219)) (node (lf 4228243487) (lf 9298239987019668127816) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 6125057700878335901710) (lf 7852630117) (lf 7852630117)) (node (lf 3408207) (lf 140753863868496) (lf 3408207) (lf 3408207))) (node (node (lf 352291) (lf 109961766567966) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1130494775867523092) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091565) (lf 8560262110191096102934) (lf 139104396091565) (lf 139104396091565)) (lf 79170072240144))) (node (node (node (lf 1409392645) (lf 954870335466537012) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 8855355985369596788782) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 138004279394384) (lf 1728595) (lf 1728595)) (node (lf 7986913337) (lf 127556637229126) (lf 7986913337) (lf 7986913337))) (node (node (lf 112711552835723) (lf 131952334995534) (lf 112711552835723) (lf 112711552835723)) (node (lf 499763) (lf 138546787237942) (lf 499763) (lf 499763)) (node (lf 1024093) (lf 1071931485487497224) (lf 1024093) (lf 1024093)) (node (lf 3408159) (lf 1044942872669454404) (lf 3408159) (lf 3408159))) (node (node (lf 14295408773) (lf 8265096187314162008080) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 15033172046) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 882783597659455502) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 891802896575283236) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856700463) (lf 17181212708) (lf 62129856700463) (lf 62129856700463)) (lf 878297595452440606))) (node (node (node (lf 7231862348606289805445) (lf 138546787147830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 98961281433652) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 76974940848136) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 17181638744) (lf 2072701) (lf 2072701))) (node (node (lf 81605370723245044590043142) (lf 1135030259721961507) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466523) (lf 112163071557696) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 82472767504396) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 1044943972181082182) (lf 3424565) (lf 3424565))) (node (node (lf 12416360585) (lf 7379481342685233922078) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853765) (lf 747682759421771784) (lf 117111478853765) (lf 117111478853765)) (node (lf 860263) (lf 9002749779680795328532) (lf 860263) (lf 860263)) (lf 3408249)) (node (node (lf 7046897701) (lf 7379562415175108132908) (lf 7046897701) (lf 7046897701)) (node (lf 100344237589254090412032012) (lf 13154607172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657386792662171752) (lf 9002902910864219226148) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 1135012667535679552) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 12080234548) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622493385) (lf 9002758780282980319240) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014103650366) (lf 7305793459875714990136) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5435957263) (lf 8264916043329066860560) (lf 5435957263) (lf 5435957263)) (node (lf 1024061) (lf 918844280381472840) (lf 1024061) (lf 1024061)) (node (lf 1876163) (lf 135249326424076) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 1153056757825585222) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777367054) (lf 9297969747952281223198) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1035937878814244998) (lf 16845471756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 7969732112650693017622) (lf 16040943819) (lf 16040943819)) (lf 3441023)) (node (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 16510050422) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 130853024677926) (lf 16443662547) (lf 16443662547)) (lf 900827139401121836)))) (node (node (node (node (lf 1138823) (lf 1008901984982138926) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 8855301942174068244526) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192781) (lf 1130538759554515012) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135041812513980596) (lf 134152767569976) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476787339) (lf 13690830915) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 1008916274136809526) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 9076680864566774104072) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 9076870042139403075640) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 7527172381168909221904) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 1135019264605536332) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 7305649321597894688782) (lf 15906709733) (lf 15906709733)) (node (lf 3211601) (lf 9076843038133824847960) (lf 3211601) (lf 3211601))) (node (node (lf 1400995) (lf 8265060166213724373022) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 1130531059751780372) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307497500845) (lf 8707610890496253411364) (lf 130307497500845) (lf 130307497500845)) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 1135006073083625524) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 1008901980485697582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 138005219033168) (lf 14295916691) (lf 14295916691)) (node (lf 7852597337) (lf 14496235600) (lf 7852597337) (lf 7852597337))) (node (node (lf 112711552835717) (lf 138551552344142) (lf 112711552835717) (lf 112711552835717)) (node (lf 417835) (lf 16107044918) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 8560262102494514708488) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 1107993268392165444) (lf 3424553) (lf 3424553))) (node (node (lf 1237015) (lf 138548129792016) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1135030259721961550) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8560181040999756775438) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 6912663591) (lf 9298167906335885885470) (lf 6912663591) (lf 6912663591)) (node (lf 8560262138234951729288) (lf 16845684774) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957436268774) (lf 8560118002699601379364) (lf 131957436268774) (lf 131957436268774)) (lf 107212987351070))) (node (node (node (lf 2617368583) (lf 918839882200670272) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 81372987424776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585126035516) (lf 135255500439656) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 96216999387271) (lf 1135039060579942512) (lf 96216999387271) (lf 96216999387271)) (node (lf 2056347) (lf 1008911876090347584) (lf 2056347) (lf 2056347)) (node (lf 141302345490649) (lf 8560027917512914272268) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408183) (lf 1107994367903793222) (lf 3408183) (lf 3408183))) (node (node (lf 101165137297544) (lf 95668115193886) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412634141899923931268) (lf 1130511267736879112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 860233) (lf 17181081620) (lf 860233) (lf 860233)) (lf 3187075)) (node (node (lf 1333122668064718884) (lf 900814488709169196) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 130305886871693) (lf 1269840) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 8781695104366632828964) (lf 132507192107241) (lf 132507192107241)) (lf 1080950779503992862))) (node (node (node (lf 1122313) (lf 109956397858883) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 8265096207105371308084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866671304) (lf 9127460872) (lf 123159866671304) (lf 123159866671304)) (node (lf 141304224555201) (lf 891813886658396216) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5435957257) (lf 8264925050528321617936) (lf 5435957257) (lf 5435957257)) (node (lf 12685058221) (lf 9298077857433082495048) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 8707754992490189996044) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 1098997064119550032) (lf 3260741) (lf 3260741))) (node (node (lf 999903581552459926) (lf 954849988058726430) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964805) (lf 698140415144149006) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722662989) (lf 108861718052886) (lf 62129722662989) (lf 62129722662989)) (lf 878288798419763216)) (node (node (lf 59926403915789) (lf 138550008840236) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 1130511270958104632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 7305739406784581795878) (lf 16309182643) (lf 16309182643)) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 1135002771931029550) (lf 1204363) (lf 1204363)) (node (lf 11142112669538808283150) (lf 109962840309806) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 1130522267014070342) (lf 53331750363153) (lf 53331750363153)) (node (lf 974903) (lf 13153992772) (lf 974903) (lf 974903))) (node (node (lf 5167489035) (lf 1135019264605519939) (lf 5167489035) (lf 5167489035)) (node (lf 4362543159) (lf 954875276826345526) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 891820483728162884) (lf 3277079) (lf 3277079))) (node (node (lf 3556941843) (lf 8855337954478412857360) (lf 3556941843) (lf 3556941843)) (node (lf 1441187619047702584) (lf 123158993305676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 9002749776382260445198) (lf 16443613413) (lf 16443613413)) (node (lf 3277145) (lf 9076870068527682142312) (lf 3277145) (lf 3277145))) (node (node (lf 6778363941) (lf 10603839518) (lf 6778363941) (lf 6778363941)) (node (lf 128106595147973) (lf 891797948437413910) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855504637150434525356) (lf 108862657576996) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008913528579162128))) (node (node (node (lf 11074084997) (lf 116559171977270) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 9298113871936450363438) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 1130537661385048152) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693418338862825560) (lf 16375513168) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 918828891648401546) (lf 1135023665269669972) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548459) (lf 7527172407557188288576) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 9076842994153359736840) (lf 6510338127) (lf 6510338127)) (node (lf 3440941) (lf 9002983993249698086980) (lf 3440941) (lf 3440941))) (node (node (lf 10671546503) (lf 7527046288075924013086) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8560262105793049591822) (lf 16577847527) (lf 16577847527)) (lf 3309923)) (node (node (lf 1035923583015338118) (lf 8264925065921484406828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 91269867634726) (lf 13758980235) (lf 13758980235)) (node (lf 131957436235950) (lf 9076626836764408348708) (lf 131957436235950) (lf 131957436235950)) (lf 918821190502998046))) (node (node (node (lf 4765048839) (lf 954868679756505152) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 900818886755680308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 90169080578056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131228) (lf 135255768875116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 711647915559436422) (lf 7084261372214724771856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362575917) (lf 8265096213702441074752) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 107761535320076) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 8781623065464292442182) (lf 3391803) (lf 3391803))) (node (node (lf 118759605043336) (lf 810734797969588254) (lf 118759605043336) (lf 118759605043336)) (node (lf 56630151028807) (lf 1130522262853320712) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992019110461640) (lf 1098959680724140052) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3416479)) (node (node (lf 3154485291) (lf 9298059827641410191404) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 15570526312) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153054011731837160) (lf 9076897052742051069988) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1134996726899245086))) (node (node (node (lf 9731907719) (lf 13423370312) (lf 9731907719) (lf 9731907719)) (node (lf 9002857885867424645268) (lf 8855446060660679245876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 130851011411976) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 972878680488017976) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 79724123619464) (lf 810727102998806544) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564735) (lf 1135017065582280776) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1098955282677628940) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 1099005860212703312) (lf 3211591) (lf 3211591))) (node (node (lf 532511) (lf 1134993975837900830) (lf 532511) (lf 532511)) (node (lf 57729796874311) (lf 16845488142) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 882787995705966614) (lf 62129722466349) (lf 62129722466349)) (lf 878300893047848976)) (node (node (lf 11068532865973856059404) (lf 8264952088618760306734) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750412365) (lf 1130537659237564472) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679221) (lf 8560262118987189125158) (lf 7852679221) (lf 7852679221)) (lf 1135001675037114412)))) (node (node (node (node (lf 1089541) (lf 900818892459933748) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 918829986730311726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 101553310987325458780586000) (lf 1130534361642156102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577872102) (lf 135253084520516) (lf 16577872102) (lf 16577872102))) (node (node (lf 5167489029) (lf 639043) (lf 5167489029) (lf 5167489029)) (node (lf 532537) (lf 116553870327862) (lf 532537) (lf 532537)) (node (lf 8389369941) (lf 1153030365385375752) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 9002902928456405270596) (lf 3473693) (lf 3473693))) (node (node (lf 12147925139) (lf 1008885487811280912) (lf 12147925139) (lf 12147925139)) (node (lf 1153027620231151800) (lf 9298167931624653324364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 130851414065166) (lf 16443547813) (lf 16443547813)) (node (lf 3473755) (lf 1153056760107286632) (lf 3473755) (lf 3473755))) (node (node (lf 1026919682631049378) (lf 116558836432926) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147913) (lf 1071941933532561430) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999)) (lf 774708756708950046))) (node (node (node (lf 13221601413) (lf 123151745204259) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 8855446057362144362542) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 1130537662458789992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693417238545760312) (lf 129756868477016) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564843) (lf 8265042170506912530496) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 6051171644292049518604) (lf 6375989279) (lf 6375989279)) (node (lf 3522863) (lf 9076843027138708570180) (lf 3522863) (lf 3522863))) (node (node (lf 14563860629) (lf 8855211861385427648542) (lf 14563860629) (lf 14563860629)) (node (lf 97926681115941660810297348) (lf 138553498501216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 7231862348601457147924) (lf 16577781927) (lf 16577781927)) (lf 3408241)) (node (node (lf 3825524745) (lf 8264952087519248678956) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 1071947981182058534) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 8560172045895129923620) (lf 62129856946257) (lf 62129856946257)) (lf 107212987547678))) (node (node (node (lf 13355786375) (lf 1008911880586788928) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 8855337974269622157364) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288981) (lf 9002749773083725561864) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 17181818990) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 783713206178758790) (lf 8855148803294062952464) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499765) (lf 138551351017536) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 9003056051943247773766) (lf 3375425) (lf 3375425))) (node (node (lf 172045) (lf 7822230222052832739358) (lf 172045) (lf 172045)) (node (lf 12027736542807803314182) (lf 1130534357481406472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 90170020102166) (lf 7449976939) (lf 7449976939)) (lf 3539325)) (node (node (lf 7181033515) (lf 954857684640317484) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097464460) (lf 15973179502) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663541480) (lf 11140726822) (lf 140753663541480) (lf 140753663541480)) (lf 810742501865848876))) (node (node (node (lf 110510650499205) (lf 1080973874818842696) (lf 110510650499205) (lf 110510650499205)) (node (lf 30239992635415) (lf 105558351282230) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 828737103596027912) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 1107986671322398776) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 9297969740255699828752) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 131954818023496) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 9076897039547911536652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375437) (lf 1099009158747635792) (lf 3375437) (lf 3375437))) (node (node (lf 794641) (lf 8265006123018195828766) (lf 794641) (lf 794641)) (node (lf 57729259986953) (lf 1044920335231418382) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 8560181045397803286550) (lf 139104127639725) (lf 139104127639725)) (lf 878307490117713936)) (node (node (lf 130303739125925) (lf 11677384750) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 107762542051396) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852433461) (lf 1153056755678101542) (lf 7852433461) (lf 7852433461)) (lf 864786796906020910))))) (node (node (node (node (node (lf 1204357) (lf 954858789453594670) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 7822284274044454305838) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1130531062973005892) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664330421) (lf 127555697705016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9597722763) (lf 112163272900684) (lf 9597722763) (lf 9597722763)) (node (lf 93696104703966975552176150) (lf 109956397858870) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 9076843020541638803512) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 864770298527350800) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 13690847308) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 90169483231246) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 140753998102608) (lf 3457359) (lf 3457359))) (node (node (lf 417827) (lf 918821190637289502) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 10403086356) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057627309) (lf 91270471270436) (lf 132507057627309) (lf 132507057627309)) (lf 107212048023568))) (node (node (node (lf 2483134469) (lf 12080930868) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 9298077843139431333934) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718215763) (lf 138004547862608) (lf 7718215763) (lf 7718215763)) (node (lf 7986815065) (lf 129755660517446) (lf 7986815065) (lf 7986815065))) (node (node (lf 95117487743109) (lf 131948912164931) (lf 95117487743109) (lf 95117487743109)) (node (lf 499755) (lf 14227767350) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 1098953083654373384) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 1062957271447371844) (lf 3490079) (lf 3490079))) (node (node (lf 14295670933) (lf 9298113855443775946768) (lf 14295670933) (lf 14295670933)) (node (lf 581699) (lf 16107044942) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 8560172033800502018062) (lf 7449927719) (lf 7449927719)) (lf 3440993)) (node (node (lf 3691372583) (lf 131951999451166) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874296258756) (lf 1130512369127571492) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449731119) (lf 7231952429390097743908) (lf 7449731119) (lf 7449731119)) (lf 810737553727979550))) (node (node (node (lf 1543577607) (lf 900825489529700416) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412517) (lf 12080037940) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 8559919828922833928200) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436585663037532) (lf 129757942218856) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 87420906365067) (lf 1135030262339436640) (lf 87420906365067) (lf 87420906365067)) (node (lf 2056371) (lf 8265060184905422045248) (lf 2056371) (lf 2056371)) (node (lf 6510338129) (lf 90169349013516) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 1062958370958999622) (lf 3473717) (lf 3473717))) (node (node (lf 14563844233) (lf 7527055295275178770462) (lf 14563844233) (lf 14563844233)) (node (lf 117111747289221) (lf 10402988040) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161865) (lf 9076536755975767752724) (lf 7584161865) (lf 7584161865)) (lf 3424633)) (node (node (lf 7046733833) (lf 105564659515436) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939109294114947084) (lf 16845930564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792662171728) (lf 9076689887159191650340) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 1135014321366990912) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 1008905279020580916) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 101164197019656) (lf 15101272277) (lf 15101272277)) (node (lf 1720439936224313406) (lf 882806687403638840) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1140957193) (lf 7379481334988652527632) (lf 1140957193) (lf 1140957193)) (node (lf 12953559221) (lf 7822338331533634011208) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 17181016076) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 1044953867785797712) (lf 3178821) (lf 3178821))) (node (node (lf 105014031999119) (lf 864777994169139230) (lf 105014031999119) (lf 105014031999119)) (node (lf 126457193447558) (lf 1130511268005314572) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 8560027923010472411158) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 15772016811) (lf 8265096202707324796972) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806735) (lf 16846340214) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515)) (lf 918828892922937388)))) (node (node (node (node (lf 1204359) (lf 1080959579020197934) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9298023799943902789678) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 108862053679174) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513849524) (lf 135252279214136) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 1080973869248479286) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1153029265873731592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 9076897063737167347768) (lf 3326217) (lf 3326217))) (node (node (lf 14161436819) (lf 900799095546380304) (lf 14161436819) (lf 14161436819)) (node (lf 12819226783) (lf 116561923440716) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 7969732108252646506510) (lf 16443580645) (lf 16443580645)) (node (lf 3244369) (lf 1153049062452035672) (lf 3244369) (lf 3244369))) (node (node (lf 1466531) (lf 8855355976573503766558) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 747682760361295894) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 9002758795676143108132) (lf 139104127393965) (lf 139104127393965)) (lf 9664225296))) (node (node (node (lf 4630814725) (lf 1135014320561684532) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 1135002771931119662) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1044953871208480856) (lf 16309182611) (lf 16309182611)) (node (lf 7852597305) (lf 15570108496) (lf 7852597305) (lf 7852597305))) (node (node (lf 774698310208405636) (lf 14227767363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1414164371881738282) (lf 16912449590) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353237) (lf 8707836055084459556872) (lf 16980353237) (lf 16980353237)) (node (lf 3457321) (lf 140750642348100) (lf 3457321) (lf 3457321))) (node (node (lf 10256632915856606773254) (lf 6641602572536254922782) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630403) (lf 1135039055815114830) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 8707754993589701623822) (lf 16577798375) (lf 16577798375)) (lf 3539297)) (node (node (lf 95668720124038) (lf 9298239963929923944478) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044953874296258696) (lf 882796796832153638) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080995317913796782) (lf 8707691955289546227748) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864780749256523806))) (node (node (node (lf 4764852231) (lf 105564055650368) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 8265006135112823734324) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 7305577260705321746440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088509751603462204) (lf 17181769832) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 96217938927759) (lf 6346391609265000529936) (lf 96217938927759) (lf 96217938927759)) (node (lf 9224227824150015983770) (lf 1080969471202017344) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 9076536751577721241612) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424567) (lf 140750776565830) (lf 3424567) (lf 3424567))) (node (node (lf 118757323341960) (lf 8264925058224903012382) (lf 118757323341960) (lf 118757323341960)) (node (lf 8412670170696942895236) (lf 891797947497889800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 828743700665794580) (lf 132506789404873) (lf 132506789404873)) (lf 3219847)) (node (node (lf 1333122668064718856) (lf 7822320301741961707564) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306960629957) (lf 2056272) (lf 130306960629957) (lf 130306960629957)) (node (lf 141303419363565) (lf 9003056033251550101540) (lf 141303419363565) (lf 141303419363565)) (lf 1080953531370700830))) (node (node (node (lf 1140924423) (lf 109964249645128) (lf 1140924423) (lf 1140924423)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 118756383326216) (lf 761939) (lf 761939)) (node (lf 141303419248833) (lf 8560181064089500958776) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 79724190736521) (lf 8855220860888101011472) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 13422411848) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 972854491232206860) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 1108004263508508752) (lf 3293509) (lf 3293509))) (node (node (lf 999903581552459918) (lf 10603642910) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 738675560569667598) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722662957) (lf 127553416003606) (lf 62129722662957) (lf 62129722662957)) (lf 774708755769425936)) (node (node (lf 11068316684945203691532) (lf 8855446056262632734764) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929465358) (lf 138001057972280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 8707691956389057855526) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11543273516)))) (node (node (node (node (lf 1335435) (lf 1135014320159031342) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 8265042160611307880494) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 1044943975603830854) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577872102) (lf 118760409858116) (lf 16577872102) (lf 16577872102))) (node (node (lf 3020038157) (lf 1135019269370642508) (lf 3020038157) (lf 3020038157)) (node (lf 466999) (lf 13690830902) (lf 466999) (lf 466999)) (node (lf 8389402717) (lf 8707754990291166740488) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 7969885260326791331908) (lf 3375389) (lf 3375389))) (node (node (lf 3556941829) (lf 112159850332176) (lf 3556941829) (lf 3556941829)) (node (lf 141300197744825) (lf 131955086458956) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 1153052362060709992) (lf 3359067) (lf 3359067))) (node (node (lf 55528894341157) (lf 1008893184392675358) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 85222218137622) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368015970476) (lf 11006509092) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1080943082922860560))) (node (node (node (lf 13221568645) (lf 1335350) (lf 13221568645) (lf 13221568645)) (node (lf 7717953587) (lf 123156980039726) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 1130538760896692312) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862825528) (lf 16509747280) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 918828891447050372) (lf 1135023662652096579) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548443) (lf 900825483825446976) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 1153049057083326472) (lf 794719) (lf 794719)) (node (lf 3457325) (lf 9076770969544670511172) (lf 3457325) (lf 3457325))) (node (node (lf 86871553228934) (lf 774706002561171486) (lf 86871553228934) (lf 86871553228934)) (node (lf 46734412161093) (lf 9298167936022699835476) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 6051207677487115059220) (lf 16040911047) (lf 16040911047)) (lf 3342691)) (node (node (lf 3825524773) (lf 7379508371979579588652) (lf 3825524773) (lf 3825524773)) (node (lf 1053954476615417994) (lf 972868789379727398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 1153022670682914852) (lf 131407344877742) (lf 131407344877742)) (lf 918841536971112478))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593222676) (lf 7822320306140008218676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 7305649318299359805448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513900345131196) (lf 17181802604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 783705509597364358) (lf 711647911196475408) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 532541) (lf 9298113881832055013440) (lf 532541) (lf 532541)) (node (lf 140752589668568) (lf 108861046964236) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473723) (lf 9002983994349209714758) (lf 3473723) (lf 3473723))) (node (node (lf 1302683) (lf 7084360459103108497438) (lf 1302683) (lf 1302683)) (node (lf 43435608825863) (lf 1044920334828765192) (lf 43435608825863) (lf 43435608825863)) (node (lf 128108541542600) (lf 8560262109091584475156) (lf 128108541542600) (lf 128108541542600)) (lf 3441021)) (node (node (lf 3020251147) (lf 7822338316140471222316) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097464516) (lf 16846225512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011731837160) (lf 1153055656032239652) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1134993975838007326))) (node (node (node (lf 110510650499207) (lf 1008916274136809507) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339772698647) (lf 9298167918430513791028) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 134149546344456) (lf 1810635) (lf 1810635)) (node (lf 1157563658807279808) (lf 1044936275599687736) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 9731948684) (lf 7822230214356251344912) (lf 9731948684) (lf 9731948684)) (node (lf 4362592311) (lf 8265096218100487585864) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 8560262104693537964044) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 1108013059601662032) (lf 3227975) (lf 3227975))) (node (node (lf 794655) (lf 7527136360068471586846) (lf 794655) (lf 794655)) (node (lf 44535120453641) (lf 891797947900542990) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429613) (lf 8560172038198548529174) (lf 68726792429613) (lf 68726792429613)) (lf 107212047826960)) (node (node (lf 90673421238057828838834188) (lf 900815587817996334) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 1130538758749208632) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 9003056034351061729318) (lf 8389566549) (lf 8389566549)) (lf 1135014320024813612)))) (node (node (node (node (lf 872488965) (lf 918833290969448500) (lf 872488965) (lf 872488965)) (node (lf 91277957943849737030778894) (lf 7822338317239982850094) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 1107994370387132486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023654) (lf 17181474884) (lf 2023654) (lf 2023654))) (node (node (lf 5167751181) (lf 1597518) (lf 5167751181) (lf 5167751181)) (node (lf 12953526453) (lf 639030) (lf 12953526453) (lf 12953526453)) (node (lf 761941) (lf 972852292208951304) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 9076689904751377694788) (lf 3490077) (lf 3490077))) (node (node (lf 14295408787) (lf 1080943082922950672) (lf 14295408787) (lf 14295408787)) (node (lf 140750441922748) (lf 14227767374) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 135249460641806) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 1153056760509939822) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 8265096195010743402526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 747687708499165220) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211051) (lf 130852890460196) (lf 7584211051) (lf 7584211051)) (lf 774706001822973982))) (node (node (node (lf 11074183301) (lf 123156241842230) (lf 11074183301) (lf 11074183301)) (node (lf 16308920467) (lf 9298167915131978907694) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 1130537662727225452) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072827) (lf 130856380121176) (lf 2072827) (lf 2072827))) (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564827) (lf 8855337980866691924032) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 78074720927756) (lf 778271) (lf 778271)) (node (lf 3277107) (lf 1153049061109858372) (lf 3277107) (lf 3277107))) (node (node (lf 12416376969) (lf 9297933719155262193694) (lf 12416376969) (lf 12416376969)) (node (lf 97926681115943859833552900) (lf 138554572243056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959)) (lf 3457393)) (node (node (lf 7046897703) (lf 9297969755648862617644) (lf 7046897703) (lf 7046897703)) (node (lf 59928820162573) (lf 1130537658029604902) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913489) (lf 7969885242734605287460) (lf 62129856913489) (lf 62129856913489)) (lf 954849988058832926))) (node (node (node (lf 10134610055) (lf 1008913531800387648) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 9298059832039456702516) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385289) (lf 91268592222216) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652382) (lf 135256305746036) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187857) (lf 9297870661063897497616) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 8855446067257749012544) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 9076843028238220197958) (lf 3408193) (lf 3408193))) (node (node (lf 1279072875734794252) (lf 98966650126366) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 126457260597442) (lf 1130537656016338952) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040960235) (lf 6789140491931134230550) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 11745468587) (lf 11543363628) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 16846274670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663525096) (lf 118758396592166) (lf 140753663525096) (lf 140753663525096)) (lf 94568939175980))) (node (node (node (lf 13490004101) (lf 1135017065582231619) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258023) (lf 954868679756480566) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 8560117987306438590472) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 8560262128882793775160) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 900799095143579664) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 138551887888456) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1153055654421626892) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 1108016358136594512) (lf 3457357) (lf 3457357))) (node (node (lf 794689) (lf 8855301933377975222302) (lf 794689) (lf 794689)) (node (lf 48933703852101) (lf 1071941932995690510) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057823949) (lf 8707754997987748134934) (lf 132507057823949) (lf 132507057823949)) (lf 900827137522073616)) (node (node (lf 130303739125901) (lf 1008901980485500974) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 138001863278660) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329169461) (lf 107764488110136) (lf 68727329169461) (lf 68727329169461)) (lf 900827139535339566))))))
set_option maxRecDepth 524288 in
private def p26680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4283ec01501b94146288844920a11b4e3b086d3055d41be297906ea0f7093421d811a9f3f14941f4835a86c70cbc298839d06c5115e0c58f9e88a7114c23a8456a0f30ba410250778a1e17447f9434f865a0d3a83ac50f20e714bc2a95071856a089a837c55709c6185a836c53320c30e8c8305065865a00f4832506b8ab241a628883a8a0cf13b4277801aa0cb0f4c1a643cb87a20f2c247474f809640f2398c74f0e621372831c531072a418628885568dd31ba4039505f8b9a3ef282ec09301f541461969050a08b41142c8505b8bc61944305500783ce0b3a374d0070dd141662988366a0af14c4197839906c541460209050a0ab16e42a950538a663f4a828c39f069d40f6193903ca09f3e8437a504d88fe0f5a825c4f10b5d412627885b6a08f164c822c4f10c153fd619783971fe9410e0348fbaa08310e419e503f8a36111c7fb45b3865a16ca098c32706ba04c434a86f8a07b14a41ae503b8a760d9602e8364816700c407780b2a073143c2ab435f865e0d7a34ac7390d2909d6031836284e309d415982709f3f01a47cf4613831200ec0cd460f894e1194268459b8c26138c30745978b3613842cb5037895640d633484d4a0671d6435bc7410d6d2b5e2fc85fd15ad40c633984d6a05f147c0d1502d810e02ba0dac30f036940ae26f902389c216ba80bc51707a6166a359d0230d6532fe65f90171a3140a604380d68167021c05950278c7e19d230fcf67059e17ac120461b8c3613ac30f50259c6238cc2dd8e2ea0471d543b14f5982ae3d64247502186163eca26cc5a31fb9135e26c847309ad1b663b582af0dca1b6280fc2850eca1b3e3a486cea03b137c2d7501b861616ba80cc4c109a1405e0708cd8a02b021c058501382b602c27fcc08701a93f5e7fc8e2e997f03940758cbe9c87390c7eb5011831a078400d500f86160c6a788c01109f93a3e295835b864e0d6a741ce8f0c5e18b47414e8f9d1e18cc788500d864e01541ae500b8c4a188c73f492784da052413948fd831614e427e410d821a10c247bc92711fa17dc47b49278bf217f4493500988863fda803c74f0d1940167f7870a8de71bcc3a6868a922b05cc48a500397c618845f35001871e0dd45a84fff83be089a7fec3e5121d3fee21e87570e271d243894ff99c6a188471b4ff7865a0e847fac037069d17a627e86410bd2123a7f9c52d0aa53fc617c83148e8f1d5c31c86838d061d1a323c4970c8d0cee192833a86b30c9c1ac4fef8e9a1bca7f6c47b091a0f627f5c0e701da33622d8c2270b61179632085e49fd3071c5a44fe7864a140c1c0833a8bcb17942474fe58c0e196205cc3b3092a0f1205ac0b5000a02e27f1c4ad06820f627f0c2e30af219320b6c15702d93f7e249845b09953f7625085711e59196e258865a9e0310042d08f008647062401a851d04ca0682190c32305620c827edc04106953f6679487229faf38ec703862b1c99390e7eb8e050c52390a7ebc6330c4e383a7eac51106913f4e0c581b29ddf143c2a94e7d895a0f7273aceef1cea39dc3138e7c9ddf3bbc773862b1ded3bbe31986291ddd3f4619681890086006a7e7c1df04092dfe5c08b7f091d3f3628f804306991bbe39086ee9f97178c30e4fc98a623f0a7e3c107059d3f1600d809182b6024238ac7390e290d8619783609f870cbc1b14fc18a6e14fc1144fbb865e3eea7dfc2b504593cf639d85ca8e0f3cf43834fbd8abe16b27ddc53f06c53ee60c581b49f6f047c092801a9f6b13c43064fb383be08b27d8c4ad089d0d9e19783669f5f0cbc29f83669f5b0bac18f47038ec21c0a7d5c6ed0d271ce43494fa98bc6182a7d3cfa71682161c4f84fa78b06163c4f746c989520f62344c6890d913e962e98e2e9f4718fc32d4fa18e9e1ba27cfc53f03651a1634287069f3b1d543594f9b8ea61c927ccc4b107bd3e5e1748f649f2b1b143a4869a9f27055c0ad80d49f2317e416f864a9f1f15240c98d9a9f1b18547c14f8b9eee171a7c4c6c50e921d5a3afc75f0ec21b027c3c1df04513e1629785508ab7137c30c45598ab2137c2ad4f838a923daa7c0c4eb09e216b27bfc4df09c216b27bec4bb1e613dee343875a9ef314d430c4f6b8b423dac2e48f778ebe1d8439d412982520d1c22b473f8d0a1cfa7a9c2e11ea53dd6487817313053dce1818f4985223d227b8c6631edf3ca43a84f6d8ec61d4c7af4f6b8976168432f4f6985d20c6a7afc2dd1ebd3c9e14f8f269ecf06340c782ce9ecb077c1054f638c7e0bc42c7865c9ec315242e44f5f894a17e43254f5d85ee3d2234cc7550d313d6e7a683149eb304340b646c38eaa1b0a7abc3310666123a795cf2b0b953d562b981f49ea712942b9864c9ea3077c17682ce9e9f0a642fc83150c923d363a986de9e970bb41054f49846a0a127a3c4a50c953d1609381548b6b143c2a845b38a360d3a06dc5b309d216d206cc0d9001a036a7a1c76b062a1b8e34486e28d7b1a2435e4f418b4618543304f3f8b4212ec30a865e9e7b1d043b34f3b8cca3ce610d8f378ece1aee3a086ba9e6b168c799c4bf0cc93cc62d086649e5f086c39d86b98ec21ae2082c105003505be0ab816e9e5b171c3268f2b8e7a1d4e3aa87528d471d8435146a78e5a1a9a794c7610ebd3c9e173831a9e4b0bb4103469f8ebe1d8436e46878d0e1a7a791c5a50b91) (q (ReplayFast.packedGroup 6 0x44415982bb063605a44bc817f132d1d060b180e504e224040b482b1061a197430d86750e8636da097cd5f1ad218942ab852f1ad5009639a814b207e09c48498d97214a0394012807521320dd41f290ab1a81009639a903f0272365c849814b04e242940128163025e05a418781af0e811d0e3a183fb07ca241413d8dc68e8723d414c8906825f04bc1ba8f9e8e6b424c000832d006204e46cb8735199a03940b18511069e0d343a18d1119791d0e256873502a21d0c3b0807510d7235c0b48d67061a24740bf89068ec312b439a80310106028c3b0801a8e8713bc3dc90390e8605aa3b0c42d0222114415982bb047e08ec15085590c1a19ac18f47558e823642000cccb028e344c6cb81390002332c0a387610eaa424c6618d8b10d6243c437807b00ea260a664c43b15cd1d86849876106d633240ae8d3c9ac3358c1b58d60999700046cb8737199536ee25483d91b5b11fc2684d659b2a0f945774d3b8e1e1baa39bc73700ba3f2469d8dbb0702372a000c0011997365c3aa80f71221260e66581631305332e0b5847d1995330e6b28cc29b170f943b04d67898205aa6b2c15d1a6d34fe2648afa997b0f9c1f28dc2974f112c2d942799ba236d43138dac8003365c0008279197a1d3468683731a1e051c6df4279806e0004288834f069a12b409c8d97174e01d402e805b1a7e051c0a5903f08ce09c43aa855920c214b42978279120205a40b582f5061a11fc1ee85670ba6160c6e483e511ea248448382dd1e9d34fe5d3805d208134462969060999705a40b582bb057a11fc0888fc49203235c1fd88da84f309c47aa8d5b199609e41f289009997332c69f8dc31b8a038c1f390a6999b35941b98d62800304e46cb8ba700ba016c00090a2974f00dc07b80828d2b3444850814b207e34243178d14825f37046e78d4107ca09344ad4085974a2e9c24740259ace0dd46b140018e6a052c852814721320c9c1ba804f1ace33346c58d4104ee03fc0b18085004a060c0978695000142b60b18d66a157373c853c24d11e9426639a8dc1214a40fc7cfc62f1b89356e0b18d5a9eab058c6af427984ee09e46b54db9877a0cea26dc33b09b60d6a09ccf9f00b236e47e48139006600c47aa8d969f3f01646dc8fc9027200dc6cb81410e6d342e686836b1a1536fe0ae8d009b7336fc6cb8139006e00c46dc80331eab01ec7aa4db980b236e26dfc05906c136e61b08daba13237041c08db89a770e2c1bf8dbc827301646cb8dbf06c204e4041814101be04fc6d58d091b5213241b983e515e2135c84e8db11f3e156437b85b9214d04e602c83611b7e365c041814101be04fc09c87351b5634246d68da91a761324027852307ca0d6c37a86f71f421c3c3728421083a369c2e083b9209636ba854c52306b5429e3878420a14b36b41ba8da8a14734441ba8d0ca143343c1c58d10a13714342a84fe7877a3f9a84cc37506d636f2825c517069937463158dd09b7f0a2c02c8d9706c205048208dbf2136135c84f9099213a412a84fd00b0ab1426e1b0909b1b2a0f94683509d8ba2156284dcaf1099236626dfcd971b7e2bba84cc29d156d412e3a48d0d07ce370a6e8c6331ba141066cb8f5d9b2a0dcc6cc4dbf9eba36fa805c66f06413f96260816e9ebb0f9468786331a2136fe6df86331b813d563aa890f0ec20f94689cd0102ba32f23b0cccb02ba34fa3aac0e501d632f23a4c3e507c6344a39ac7351b7e0dd46e5474388fa11423a0cd9b037e361a39cc5391f711cde39b8dbf06d636ea39bc37f06e636e239ac38b06e63702399c0e51a0d04c60298130836b055c0da472d8a6a412a395c2e31ea91c86310900a8e3f18fc7f240b987ea02e2094c4ad02510ce61928338867f0c9419f471d851a3d72372c38520811a8637286a08dab1cb436a47018e5a1caa36dc72d0e011a0636d86808d1f1b6c347467f8e4219fa37fc7410dfd1abe3a086ae8d8b1d2436246ad8e921ab235fc7550d7d19f63aa867c8daf1d8436b46cb8ec21b2a11cc73904711c3e3a1870e89bb1cdc26e471b8e6a137238cc73309b911c638d84708e2f1c7423846d78e2e11c236ac71f08e11afe38c8470855f1b5c157467d8daa0aba11cc6bf0471000633e80008cff19fc00046818d020002823c6510a2a411a84bc53706bd3e7e0278f9e8e9f0dec3a74275865e09d2817c189205d0436199810c9d1f0154747465b8c7e196a7edc32d1fb542561858f689fab0cb47ea411182b204422f7c6410bdd07a60c681e88363062c0d843b786620eda0d1c189034506860c481a0833b06240ce419f8312067a0d7c18b035d0d2e196834a86a30cb41a846598c7e196232bc63f0cad195631f86548483063c1204431866610c20cdc189033505ae0ab816a82e3055c0b8416982ae05a232ec63f0cb93d1e1728f46869b0cb41a64349865a0d227e6c32d1f993d8e2588f62841b04cc00d420984120ad4106509380ba0d82820c02d2081424602e908f8a6e3f0a81dc39b065e40ea832c51720c9423602d81b3831614e40d9508b80b6420a0dac18b036a05a2844c18b0a7a06c2841c18b21051c463aa8710a0830c94281904086bb0c9c1ae50878a7a3f2a825d04b0c2d0cf6192833ca0b7145482d508580c60d9a841c53d0365420629e8616a0af019c82b507f895a11423a6c53106cb0cbc1b246918e9a) (ReplayFast.packedGroup 6 0x5dc7af8a5a94bb2a4452e8af782ee2c0a548c17715192976174831b057612fc7e287630ea642640bb8af71e8e295e09385f104dd286e0d3828293ef2c144fb8a1a94a708d430a81a705061b3c3b28fc49437286c190829f1483135c233861b0b362bfc52b8a531e41286e17483130c8a12ac7d18585151e42dc30a832109ae0a7c0a4846714ba186c57c904f01b604646ac49f782e62c1425f830905d227dc3b187650ea61b3c341832105160a7c50d84ab0cb217c45208a538c2a2a2a520c63908b2135a50dc2e9148218545298a5f046a0a448208283034e286a529c2e914a529065488f5f148127de33286630b46185482089f6960b12fc184866d0cde433c14f8b0521ba199433185a10c2a2a1a86ec7630ea612fc336866f219e0a7c58282e902e62bfc529c2e5094a3d7c32688f30ace15c452980ab1eca082c07b80fb03c23db603a80dc960b2c145478a5d1eda3f12867c66f0cda12fc17490cf160a0c6c15d8a8f1f8a1d8c3a98f471ebe17c42fb8a5d04de049c57c50cfa12a12fc18490cf218e199286dcf27024e0aec13750cf8cde19b48678a9121b315642a482971c0d435e1d983eea19f1d8c3a990cf05ca129432685670e7143466d683dca19f024c3b187530d320ba418d82bb21aa434405582e502e63d1c7af84a502be17c486788f2a1ab12842b890d385ca1932868c7530d323d1c7af82e5094a057c2f88a53219f044c13750cd8a9218da865c061003543262d18f8aa18f168c2d08a109b7f138c6df4a578bee17e452b50c580ae0372861c5851f4543063ad8701099542fe30a908f1f89191e7e285f70ec61d4c32350bd8b0e42ee055820aa17312747c84af181862bc27c5cf8b0cc90abe11a81a7055e1aec10b50b7960a2afc85ac2eb20813d3e1878f4ea16714ec1af47078e0e0faa858c4bb0766429a857c5a70cc942b63b190ab8ea63e42853c6650e0e0fba852c09302bd428e3318f6f1e8d428624e85f70c9542662fb8f46a11f18e483ec6830ec941b636a8768a0bf1c4c21e504f95e6169c50c504186160c7a804c30b04593f9e3608f291f893f2e25d8fc586063ebe30a86629f3f11f42264f71846a1b4a7aec2db0936027c7aac11902bd3d3e0678fe49d1f12ec18186151ee23e42384c0cf04591af635e87088db71b6c3ad4dd38a3a06726e8c6830c79361669a81631b0937361db848e9b931d6437f83c69b8f08140f185909b8b11442268dc38082412a6e0c5150c1a36fe27885909b7300fc0cd4db78a2606726d8c19d0336137c0018fb89b57019c1b04da98a26369e01a819e820b017c0824107820e09026c5c08701f535ae02f907d026d358e20284111ac535a6031908e8ac701842b14d658076067a6b1c33b1ac3413c7474d3d8a3e34f26afc0030341356e01c812a9a8f01947e94d45807e147413481a09a8700f41a54d418a3e010c1a84d3d80860d3a5d3c041174d34de37f871684c7098c0d04d158a160cea689c50b1b71344629882749a1f14c41cc85569a1b1494025801f07c603a41ad86f38de601ca685c0350105342628e81a09a0b14dc2ec4d0385da3d92680c0ab07b532f6289819e920311f4268486b8a3e068239cc2e906361cce15e820a8e17147c0cf43e1806a066a1b1c05d06c50f6e1ed847707c1158e111873889b71ccc6cb405380a60d72000c0011a0d02260ff85630111107e01483bd083e1c343858fa11fde136a0f3c5bf1b3d01360f384fc8003365c072804d07ca0004040891a8dcb058c4ca41e989d21642044c08903d10136026805b0dc91cd602d8fae8dcb3ebc6ca4691861a0c7a026c04d1a0d03167bf8ff2809b365c0728001010201341ce8d95018a365a13cc52d20bd013600080811a0209e40a58d9904f204fc0268cbd1b2509e66cb80e5000202043aa839d0e6903161f2891a809b365c0008459066a0e9c02e8279010201346ad80c484f30f9c48083670c4e14ec681404d800202041b48d97009a42b4062c0e510d501366cb80e50c5a189c319804d1b2e13242a484210e1a1c2c7d086910dca34140a282791b663d543a480c5042636c2682c04d1a6e35146a381630e9203141098d429a0714dc6e94d019b2e0f94072891a997b00046cb83971b82358c313862d01ca058c6e38dc50e9232f4040886a999b14342a94ccb89fe3fca661c51706a1260e29b8366921f129c227490789520f5a480c3e706ce14dc6e648f5824204423b0c0291fcd1d262f18f788e8700dc3a0c51106991a562978556827305dc52d40018002341a012c30d02d1000684980011aca365a000c0010272365c01286948e6f016c82946958e6e052c0a390930ec2358468581631b5600c43a080750e921a543b08d611a16058c3a1816b1ace11f4239845508d91d2681c84ed09de14b465e874302d6359c23e87488ec336a41b58da68e931d0c0b482bb05620c34088826b0036028c3a4840714ce0a3c5504749853a2b023a1c29712d51d0668580e50e6b246c34ac3e51b29009609c8d97004a340c34a90a31a1a0dcc6878147029640fc8368d011a1234541388d05049a09dc688874914891a5602e8fc90d2904be2978fca804b365c8498025028e3d72012d093000200c409c8d970e6a052c81f80250a220d3c80484670a2204bc018834d069e12b4832832d02c61d0403a80a30aae13bc296801b197a))) (q (q (ReplayFast.packedGroup 6 0x12c074807293af2e1c19a847b0912275c5e84f3986d240e2799ccb715f3147457c4cb7970e0cd423d848917c2115465b4f17866a2d8c5ec87e7003a37245a380451e2e2d1c5d081c317813c5e1e08507029204ec5e88b91070e011c07386e9067537260198d5982ba2e1a4ebc44f0872275a65bc43b13ad1f9e15b82c90416123423d8bd916c632dc1ee8ba103da1f9c1df8bcc996f0adc164820b160b05640ad819f0312139400d47e782b2056c3f387e900352c0e0bb87f084ff199c13f82168e3f12bc177871e95f309940ce4af7896e126435f4ae983ca08b2548c32d06620f5a0fcc1d5018207e2546c4eb09be1842544c3b120b20ea20fcc3070b4e3cea0f9c1f9054e07ca52dc17d148305dc46a4a17861a19e24fbc17d0ef127567528ca106e23b124e8c383070232da48aceaf191e0e3c75f48ff8ac20eda327c4a11b92193a117c3f5156d08ae11782bd045523ce24a90c11fc123862c183d68603198c83e829916090abe06185a7043504e609c8abb02ea261209cc98513ee0c0409c82af05d60b9c57e866f14810abe4fb8985060204e4157829f11c2402c89c8f2691c327dc4c2830102720abc14f88e120162a3a470c20f055e0a7c4ea42af93ee26141808139055e2bf4337904120160c7c26b814902960bd423380fb0126184c4e88a1503aa296417081931a7207bc08c86b11ee22a22157c301130a24544fb8985060204e433790410612285c7ba85a702e6238447988ff03aa0b6c1574a1782e6239a4e9c4ab227d26c62d38f390ccd06962ce81a5061608a209cc9b102720b9c57b41399362274c09c8321063e0a2c14f82f5061605dc5468a1714b612fc529413982720c2c18b8177151a285c4eac615052e069c70790891bb504e618d8f27051604e416d817716062a342fc84bf046a064c7f38252939f125c7c849b193a63564175866b0642410418f829f05ea04e457c8a9105b612fc4d849cd8ac603e24d8c1d5227524461758fa28d5b0bac336831e86032614180817312210c064c289f706021ab44d8431d85ce0a7c18e49b195d227544e689b10b4621dc3b187670ea61cfc2a485c50ae2272c2548f471ebe42642f889b7139e119c87549cd86122ba44ea86a1136e17e47a38751223e2732574c5b905d619b482080db0ab2431c52a487980c206ba356c6ad10f22ba2578c1d50aea027c0fa4ae9a082431c82085b92245297e0ea81a7042d29562a48f1690f30c0443c866d0ec61d4c7a98afe90f312fc7988fc5150d21de1848f328d5b1ab417382eb2226297c7a987511e523cc452a46ad86321ab235ac5491f1e066c309803f19ba05746a546ad8b721ab22cfc46709ad0c062dc83010b3e0c64356c5590a92393a2cfc2eb0b720c1633883208603274c2cf85670ae615d4182828b152205dc1808ae9160612c42a4865d0be24392182d00f02ee285c18281d5097e168c33287670d762bc410d459f8b3e403c1708af903aa0c1425f85a30cca1d8c3b38f9d0d7644b22cfc59f053e04e4548823502ee2ba40c982db0b72156414586ad16063d4c2fc8f888d5b15247238f8f0b1206722cfc0df228a0a2c14f8139152208d416d8177013e21dc43c8549032644dc0fc81170d6a3e7435686c50e7a07440e68253035606b42fd85f500e61a34398859f0b8945168078af905c2027c89086b11e523cd61828f3484af0b6c0c9829b04ad450e2068f8aa28314640cf49d382ee274a35ec21b0d7a0fba350c30b1e4d17fe1708f5d0bfe1a843ae864ea27f19b47d1513d8942193289dc615046a1b6433147478e8e3d1a89cc30b143144de16d8235051e064c128911b03f144d628c819ca267069c10a51319ede4282122c24502bd3e267c482528c9315cc17185f90c921d5c3ac86c50d6e064c0f882ad04a544be11a829104a5444e2dc85490536444a896c73f042e07c40dd85c4a257124c22e84caa253067428e85190cb9449e30c8e4ca24b0a7c19051238ab2152406d8f16a24307540fa464f8af21284327511f9e523df288ec4a11fc1446e36286b4878f0ecc1e351198ed61b8c88bc29d0629445625d8f8a8e971a243a551138ab2381a888c5810af613f2887c07b01f544362f88f4693ef27dc4c2510b85fa198a2e5c5490b95442625b8fc493ef27dc0ba8abaa1870bc4861510789521342881c0a722053cc625e83091e6144162d18664a207028400d51018156163c86850ff88fe0f7287ec6a302c943ee1ec90f98a2e0d3a87bcf5b0c9529762ff8a5ca1eb12fc7e250f3862a3d3432643c38db60f0a878c0ab01f543be1d983c2a1db049c22850eb824e24042284a5d85be2972861c4ab218543a628d834ca1cf14e40d850e5897e438e30a866320fa18da870c42d0221437e0dc8de0a1bb18f418a86e30e95430e33490c2a1b319a426b50cf8ea23e4285bc2051a7f14640d04a5d84aa1b143ab864a93ef34fc4fb8a5d152216e486c4d3f93ee2a4414f828b14ba27dc69f504f85d2410269fc5b90ab212fc1848139046a152430a8a530cc62be43b281df06161b3c34182830c7606941148f811ef234fc77b4a5d93ee12fc18482e914ba0c7c190830b05160a7c548813914a62be60bb8a1694bb27dc82789f714ba0a7c57bca9115f22bda827c66b1ab305dc5804a5d94ba2bda582c5fd0c71297652e8a9115f312fc7e287630ea6) (ReplayFast.packedGroup 6 0x2160428bc101ce01d404282bf1106015c15b831b17222dcc0ab81630dd603945e646eb91aa0a4c46941798a32080c0cf40e7803a00c446b89cb160a0afc04282b706360564241847b02b6055c52d801b03161bac3c980830aaa039c2e985cd09aa3f240bc8bc916f63ccc1f48c288f270e943c94a5b857e021415b831b14b52dbe0ba87bc94b72dbc52d485f82ea217a5b7c17510b5296e0ab87c6910705640ad8059003a00c458288830dd6062c5a5801b065e050452d83a716dd296e0ab814101023002441c059003a00c446b89cb057e021415b831b02821e4c2ab47cb8f6605fc3e5479382b2120c23d815b02ae02042688a5b11061e4c00d86e582e61f2a042c15702961b94042818b1696414c5b88fbb18012dc603f89cb1fa5220e0be8a5a810b02141b186e5010a0cbc44186ea8f27055c3c981730f912dbe0ab8083027200dc5f440858dca02145b6cf9301cf03bc00e40858dca0214073808100fe272c286815b20260072073c50d027e052c16482bf02ae1a545b7807b1396372484d85cd044e2db40738bb1176e41545d74b6f96de020a042c6e5027e052c5b8808102b2056c1d38fd1000202145c781bb17352dc60a586e502b2056c0ab8b7102722fa47e88001174a30bc1b98bb48dcb04fc0a5815700f2017409c86e5172e2e641b98b948dcb052c09f807900ae016c02e86e500ea000c0a2847b09122fa404290f9064611425b8c15717762ec45db837902711b9616482bf02ae143413c869504622db40738b7117622ef41f486e481cf039c5bb8c1f1836084c14089fc81cf120c246847b0912055c0738c4116fe0a040b1896e81cf039c5c1828113fa169c54f4b6d85920afc1188b6d171e2e545ce80e78426039a582c2031609275e4eb8c1696fb000c5b7c0310039235e0ac815b1a2502160428157176a2dbc46b8ba517612dbe5be81bb16e10216241848d08f612240ab8d97010a2dbc46bc3e502c6039446b4c2f985e06ec5db4bb5976a06ec61150138aa6404c2c380ae8dd71bac5ea505586da04e25d2cc1703762e9281ec2c9056e056c05880b50076081a7fec37106b53fb60a5826e910705640ad88829fcf11ac1af4fe1800603727dacd3b06753e8e0bb89769f13018406e4f75894a434a7b8c0fb01b13ce65ea837d17913cce1f383e5183505e63dc884f02f222825bdc48d090611ec2448b7b16fe0f8c5bb4a5b82ae296c0bf817511b5296e0ab8a5a9e2f2d1c6accbab03822f52609c6e916ad039e1f48a2a81c300745b180e701c22d1c02b8b728f4b05dc3d24a5b94b6242a600c13917d330045f4836f070a304a600cbf9180a0de46004be997d2305a689c4e509ce006a5f4c36d185d2f461ba838117f12c1601a8b04978b0dac09c4b878102155a42fc17710bd2d3e2e98552969705640ad832d006e006a4ebc36b1809222e1d285569107062401a801a900314cc2a946f19f6a164a374cb4f06de2d2a278c3ab027103d62788598804f157c47e401d804e2f5400e80f50c662f0207acb6301ea05146ac40f5804e2f5400e80f51002055c09c845902b2056c1d686e900350eb6196832f07591ba601386f117a903d600e802717aa1ba45d5908301e920061c58bcc8dd306ec0e08ba1006a2d1a07ac62717c900760138bd516c62f4407a86e9179200745a38035174207140a58bc0803b00741be81c100962eac8418be501ce1bce379903c8dd303d400e802717aa2d8c40086e9168d200607a8bd1004e2f5401a839b174206ec7dd8baa8dd305640ad81c717423f440248bc507122f343b080e90dd1012602580491792115c5d540f5804e2f540ac815b01ea006c378c18903161bae5d081bb175503d65e6802717aa2d8c246847b02ae0cb45e283d9077a1edc2a487610dd61c3c1de838101d605dc211402796c61bc4246815908f6056c07a802700360cb41978bc517922f341ec83bd06d621a44008bd1074a2d1c07480fb0f0520061968bc509e6143423d848908b22fa42e985910ca22f8422684371115009e0138bd1056e0b240c4820509ea062c378850d16c6123415f847b179a275c5e283d9077a16542e68bdd045220042d3888293af41446ac402781ea272c378850d170e2d1c0138bc9073a275a65bc7c902ea2172013c02706e62f32013cb87168e2d8c0c48ba1004e03d465b86e71b922f146898bcc9b93272c8304cb783162eac295815902ae3fbc029813717212e1e0c48ba1031606e45d549cb82b2056c833490d84262eaa07ac6f101ea1f9e28689cb0aa503d607a8cb70fce14c46e48bc907522e1a07accb7168e1f9c5e28b630de20b2415f8bcd1fda03a41de838301ea0e645e4804b121a14b42998dc917ba2eac1148b7307c6084c50e490d8a1a243413c8bdc921b0f8c82a841e81eb32dc5a387e7178a1bc45e6838316c60ef40748fed0a1a243407a85571b930b2415f815b02ae14b4299822901b932de6e48b628fcf010c01b8ba10fce2d1a5c3cbcd168e0ddc5b180e916e603d47fe49d78aaa272e2e98be88fcf06e44e546f18fce1bc45e28037168e010c5d081c703722f544e5d05317551bc65b18bd90fce1bc40f68ba1007e3562378c47b091a0cd41ef8b6317b20f0428387e7003a0adc164820b1e2e00d401f8b47196e3ccc5e081c9037a2f545d585331e72272c19d86f10d1e275c1cc8bc9179a)) (q (ReplayFast.packedGroup 6 0xbc416751c1828205b28dfc5190b2110ae21582cea377159c8dd51bd8bfa2cda2f3c5e70c1946ee8b98656a32f46ec8cb8a4ea3770a641488a82a37308d412945ef885e17ba8dbc30f09de13d42d69156a36b190411f82cea36713bc27a85aca363005400380b0a35f12ec59251ad8ce2413a8d5caa1235308d48cf4f7b9ef642e2270c4e10b6d0fbe1d983f907dd45d608c9174a08f411c51e91a78b4228b2823c5a3208d469601880b0a3470c348d0c2e9063d467e30a82108cab160c32a519da22a299a2fac5f50bf613728cdc1190bfa09528ccc53109f908762f8821ca32f0a5452451958bc62a3430c5179861a2dc2340c307060627fa2f5c5eb22f110ae216842b0481045608a81170d011bc628a86f0a32714648c5519183be3d948c7c207231b00ec5cb518b806a06828c4cf5f12c1461e3a88f5e843b06441294219843a0aac10c51858a1e154c275860ca307144c10451818a662fe252ec4a5023229728bfc4df0c1945f625290ad21e921ae021886aa2f71a6c3628250a2f3001c12051778a1e18328bacf9504a945ce105820722e300ec684516fa27a19e28b6c615155545ae1858b70a2d30bf47be422d845a08a40308ff8a2cf006400580aea2c727bc8b189c2a2cb0bbc30384af0cb9458e2a48b9e9ed718547b55161a2a600d4135515f89d6154a8aec2e7201d456e2bc8b1aa2b3144c28782709f630d047d85157831a062c11451558e7e17128a9c26b227e067a0fbd03303ed401e3219006a22b16842029114a2a314342a9914f89d2164a8a6d14b00ca089a8a5c22d0366089a8a4c00301ad451e0028bd09acb44fc6b2826aa28b1d44850513f84d6147413746bd860e03042d384bb07f20ecc35e4c1784da146460b49b1897626c289ec4b10b06197289ccf2916f5447e183911e84230bfc79486cb04221b4a5ccc3bb173144de183912d8b46086a891c4ad07ad416682c81eea23f37244f05113861a3c9a882c1c51bc144062438479089d439625d8acc97832f040b650dfa1ca366c86f8c70a1cb43940e081c71b0d429e25d90a6a0b3064482c50ff80ae016c1134f4185fe3d02875cc791bd606e46d250e598aa06ec62f50e386a2350401e8204a1c313b427985aca0270bb40cc9012a1a70c0c88f50cb86de324246bc8d70409431e1838f70a15f2d245e181c917ad419e305826ca0b3044c135502980ae40a282ac431091d414e297861d8c3a138c2a950478b4e2caa822d0450ccd3dc62d384bb1ee23cdc33350458b4e2b32817c6cf050d404e01882049ffb08b484682269f93016c7e94fbb98f22f246f54f93861e3d427b8c5a701820872740ce8115653ce616c864a842308443304f33824e09c2795c58704113c462c1865a9d07161c1034e81834e28fa6e4c4bb215d358e01e844e9ab3015c02f814e9a2f050c0b64c05831e301268ac47321fd083609a820c9a27015c0414d0d8266438260fc15502a201640414211855a084414140d381a6307a36dc1a71bc90f1e88e86db078d085615682149a0f05bc0438bd09897182c1374bbd895a2ef2620c34107b50f1e2508579078d0bee17c82fb129d30be2af820698530ed45e84c23834e0a4c6ed404d85860ad4164804c983f034400d4c1b823a006a60bc26d04de00fc0cf4c0f8ae6276a602c23b00352eee0938bba980308a45fc822c809b3d9c02682ce97fb00ec65e4bf980c23f4a5eec32d065e0e9a2adc4e30ab52ede1768bb697a305b40b7805f01ad2f3601e83509793016c0d74217855a085a5e0c12d05092ef61a083d697770d042348452976f081c12cc259059d0f1e04d83f9078d2ed62b884111e562eba5d8c48507ad2ebe2b8913c9757077c7924ba983be081a2d4c5a90b5613f25d2c4171ac52e7e18190e2883f0dac20f4647896e191a5cec4ab22012436183910481cf24340734b6d80c22db25a1c04b1ff907e625d81f88c930a6c32446e996861ba25cdc3771a1908e60c3823896f712fc5bd4b99805e34525cbc51303412e561868fe497233a0c31086290c4e3a020d1c51903451c2e021870a93a70bac4e9474387461d0a5c7c043205d2e0e260846709a52dfe7e6906504092dee184866296ef0bbc093860704dd2dce15e82b1040d2dc63358fac96c7130433784d496af05bc09c43cf845208b404390ca87930b6485042a98b1e196a0d1c03b0406068a144c3c9079e123a143c28905520a1a5a7c5190402067a5a3cd071a2e06e4625468f82b2056c3474b458a2a41125a1c37d07122fe2582c5a113f1296e02f80dc93af05d4563490d97a2303c1b78bfc91af161c05848d380263c423f3c5d3208d1a3e0c4803b003501ae0018f9280d3140c19d404997b2007e03580491ab202140bc801d00d201ac0248d59010a05e400e806117922dcc00f83e5179902165ea81c7174101260428b46803f01ac79c8bc917aa01240e3852317420d6c0bc86fb01c22d8c347801f00e501ae035808511a605e400e806700be09e45ee8b731792007402f82bf00ca0b2411380e107d2243407888e880d7234c0bc801d010a0b2415f81570fce14c4299852d00d608a47b84179807605e2469c08511a6220a46ac50d169d234e29987e691072eac5d081b9168d1e4e441879316ad220e4418bbb03722ea2441c1c1038e2e7a3c9cb4503762d0a375cc1706e23012073c9d71845) (ReplayFast.packedGroup 6 0x147c2f48c2c96c319045b0925118192d86314862117da458c6054b55831249745a6851f09020cbc23c864309160b342f48b6123322d645a983691a7a0e2c5aa84470c422d7a92ed25707120da41c0909316a5496e0a38feca4b3494c5b0525797ae46660c48513233114fe3218641065e14fa92ac5a71411494e32092518a76185a927cc0b0c5a300a926c6211ca9458e320863f22c548e65f385e117c5458e1329162971b2e340ae8b68a333190c320832f23312fd631f862124722fd422391e0a497168450c524986fa0e245fd524785720b0431f831b0ce549169228c0307023082922c38507162ffa921c46714814906606862917d92906520918911b605d4485523f97ee2fc291ad23506ea0e045fd523598220dbc5ff4bef985a18a45f74bf1a46a2fc291ec375184148ee2689026a47318a43138bf0a46f190c3208189065a147c27e45058a0a10dc1dd833897ef18cc3138bf6a46b18a461b4fb59832301c1b88b588a0f0eec2838fb5084548be175922e9a17016c685523382da04e28b8c4c1201b0c340b64def84ca45c26d7c1b71bd53636295900c9a9f365c73d8c81849e353a631c7630ea63dd262dcd8d18b632040db8c629b1b36bc0e181bd1b1936be6d781b91bdd1bbe377833ea4630bac32b522f8cda1962916c29f06093c46175866b1e2148ae298835e8b131624301865ca4531314154c67905511b660ea86d91219489e1848164a42f485c1c4837d1c25357e0d881af09be357a8f1c19b033a000c26f8fd2a35f12dc8d74d0d823e34326e4c3071b912e0e2538b828bdf143c400423f847e17ba8abc2c90092159c15b820a879f455c1e7513b860644ea180c2fd060146d60ac91b4990b32141c08cac9a37346c8f18ddea44b0b8c32547b3898a1eca7d1c17f1f45116e22d8874a447003400180b688b7116c458522198da06e46ee47b390be05fc3d9521f834e37a290ec4492245486e28d8350a4330c44167453f8a7e13f25e6c3d31799485e70c83711c4948566388c6906de31aa909c2ef0cb948462bc8cf2a40b0624902520f88d20eba906d0df04b22f5c5a48d5183822eb2678cd5102ba33c2905c007047604848a948f5885a23d2904c3891d45481e01e8452a40b063410352039c0a31bc0e18d98a40314642cc51ff9a7a0f6a217c42f18953f6e7e683491fb6146c13851fd8a1e144c13651fb8a220d3a8a4c45d13393fae8a48feb01d631128fccd991bbe06e463751f789620f5a82ac23b20a903d627180f4a0ab0b1c11e9054a3eb113c2288609069947ce1a6800909f947c62308abaa3df02a400d48f5847623d28f6c5191b4d47ae0bb817f12f509a6385844f04d2113289fc2ed04dd3e8e0bb87ae983700e460d4df5816e03ea6e5cec31dce0df464f4d8982fe3e8a630c51706912f3628b8bcc84e70aec158827298bf08ec139425d853a44fa02ec05d1a15096612e825898b3317c62c81bb038e318262ccc590382362262fcdcb195a06e46fa41c9a3d6376c6f081c918bd47ae8f58c71037e319a8f5c1c1037a381a8f4c45d15a510c67e184eb0861479e11d811d022129060be817f1481479602e80f8a3c7084c71f51e189d6137c30550678312063c27c84e720cd336e66d81ed1b3144fe14b89669573118422e8ab894370bfc50d4c4ba27e312a327c57905c6193a8efc00f000604aa359d1210d6624328aad1550ecd47762d18a5ea3b7064c69c4a53851e294a8ecc70b226a475e30983daa39f064c6d250239fe614b481151bd846a456a8b1c51d0c1929b653691bd14ed29b62fc8a6ca2933fac636485d82f6217288dc00522913dc609f816c9eab001400180d499bb05ec52749ef99a231140e08cdc87df12ec06083ee843705ec10d468185ba1a0210dc21b15b11a0624f8f54843727bc10d904f0d023dc482791d523b2168c30a8f410eca1d9c36786bb042f069c14b82171435196e0d78bc900ca053210dd16305d627bc7b8904105d6446c32d91d923aa07542d183030435196e2b385750cb605cc4c6511b82e624ea7b8d16305d61a4210dcf410ece1aec39f821b01ca171a4f7d16315620c0c190828b053e18544f7904f147a069c7b88b2a93df29d417591cd239e27bc16d82eb156208d406f80970c36333c05a84b12236196a8e2c61b1cc5433e8e290ce95c305ec570516382f6458c56c518982f605cc4be4f4d9e9a3fc28b1d163209e0c841459189147e0c1c8d189ad097e0a7c5598a5314ed41f62a4907ca3130c848b1904f1676477414591d523b20a7c2d191d7034e476c8c451dda346458a83ed07d0c75476e05e8877233b3cdc10c516396764674190828b053e458c0b989aca2c7476c49d89bd097e458a8edc64923ad47660b98970a3af05cc4b051d582e6253a8cecb3b061a0c7430d919d13e229dc5598615032615246ec8db71e3946768ce89e8a2c717e48b1519d8ae6192452483032339474e147830714a547460e08deaa31346248e28750a39f064c4f74a6d8bee29b28e6cdd3226a195a88dc6590ace17c40f9911b04a5472e1098dea84ab0b4c12a51c9825a1c728e3c2d90c99471616f91a88bd314ec2f44c2988fe30a2270c4df09c1456e0ea82db0cf90fbe2d383eea09313ac82442479f3a19f412381f0981f303c58e89f10aea2d02607d15b0ae2303a8add15b13dd0aa617882a8a387)))) (q (q (ReplayFast.packedGroup 6 0x2d5424082c10a5a14cc1148b49074602943a1441f87ca0f8c5c0441b890211e491d404f8ace013c20f8029246e106c8cc8d04883700a491b8b55083614b42a78aef0a072f7c1f18bca883700a438582cb0572082c036923716aa120416083af0bb23f342d580a58156029420d441f809e01b42b38029246e107c92b851d0a420ebc28145218a5a2f7c5e583e3164d14762de8bd70a5a2f7a20fc04f00da159c2a1841f0a0700a428f848b08f2121c7e68d3d07ba42bc6f7826320fd107e2a1804f00da00a4435851f03120ebc29f82cc8673098c22842cd80da0b2c16682c1241a42ba027c029246e107c29c8339073e013a280c5c10b7a30ea20fc02906720e7c2b385d90e160b2c15c820b072601b491b852110d62d5416682c117962f7c5eb832700960f8c2ae85bd0a020d6c45190af241a1bd46f7853d24721cc219cc06d0ace00a4435851f0596122c16682b905820b1c0c48fcd1a7a4874223826f0672466429f920c867300a424585671f9a1c2c23c83dd014a02ac91b8b550672107c29985d917962f7c1f185bd15e5107e1658481058208a420dcbd102710ce615c80291a7a111c43582c70916159c7e6921d04de01b491b82cb059a0b042968539241900a619c845700520ce48cc804f9aa22f5a014c029009e46645e5404f809e0ce60148bca80d30f9c5bc404f809e2f5c5a48339065e2d9c320818916c2107c3168627187e310c20d80690a76444220fc32f0c86122c166848108f206246198c350a3218842f48c3686732d5424082c10736038e0a09232809f0cbc0278b6716aa190c3208479090e06240718339083e301c61d83bb0a6e13f428e8c3d0a0630c422684371862120423c84d109922c42281c481058216b220fcb5509020b0420f8c090a0616b61cd8d6916ad140e0c486410c860cbc29b84fd0a3a493a20fc735009e0eec1978b6716aa190c320818917be14dc27e851d083e2efc281862d1771140e5df8479090e0e6c0a38b8508aa332220fc1bf17c62f0c3168bec8673038c19786430c8206245ac8b5d0a6e13f428e8b5f02e3188492c40e396922d540278b6702e214742de859d0ace11e42438bc70bb22f8c1dd8aeb0736038c5e94171806a013c2de859d0ace2d9c16081890a7e067c5e385d91f0e0eec51285a71615038e22684371625020e01a859d16aa0b2c24082c11a16344c0418bb316f208c402c82131422239c0b880bf1289013e0148c1123323094027802918224664612832f0c86122c166848108f2062428e85e922c62fba034c6430c7e4802027cc2b0c42494c6164029979e190c014804f0a5a16b42e88bea809f00a45e3804f07760ef403480e302f2173c5b540e3978e013c1dd8bda80d32d9c20d8c3901c601a2027cbd716ce013c20d802906a62d5416582b900d2038c049820b067200d47bf819e86732f6c1d585c115d501a632182cb058216b406d8539044d013e5eb8029009e2f1c5b38b550c7e140c0718b7507ca302c58686f51f4201a419c802d0bee2e22071c56316ca2eb401d8353038206fc5a48bc300ae03bc606404f80522f1c2dc804f0c822f5c5ba8563175a07040df8b4917860c8c7bc9002809f013c1f280e3083d00a65ef8b67178e0f8c0148c1917b6106e321863f237d00a65b38bc717fe16e461085dd178e05e401483bd16c900a65e383e316ce14645eb850306a62d5457283ab005200d419d81a11f42106a014c17900522d9220dc3e316aa0b0431f870d08361314793867498432d9c5e385d917ff144c1f186430c7e2ffc2c88bdb18330eec2de8b0a97ff144c5aa86430c8206242dc8c1507760ef45ed817917fd30565858ae5110e153c27e4c0d8106052c1d34c0b809e0f948544c03987204bc72a4bff8ba62daa5fdd14b17912fd6320908096c314745b04263807e098a5c4cb891a8a2f8a5b0c6410c7e35145b04b8d8b4e168c5794b61a202182a5aacb6116aa2f2c5a48377179d2d9e245847907b205e41eb4b4da4922d441b78b4c96a740045a9837d18212d865aa803516c22e5c4358b67246a30625b3cb6110d600d45cb8b55246a2d9a5b0cb6100ea2d545fa9235171a0b045b08057090201640b88641057218fc1638bd70296051c289831b04de490c3054bf586d20ae41638d3d024e2fec5e7837317a6052c5fa4bfb96aa2f2a5fad03f04dd2d8601a8b5516c20cb427284ed03420da415c82c7171a48d492d9039171730645b3cc0706d630925b0c2b9058e2d845fa8c0b10d52d861b4803501062d8400a8b5505720b1c0c48b8d028e052c5b391031aca066a5b3cb55171a051c5e78b6706d62f2a5b3cb6702ba2e2a5b0c035058e121c0c4801b16c22fd61b4803501062d5416582b9171a1c2c7e690bd0ab22fd45fd8c1106f230925fdc38b06e630625facc15247a30c25c6cb8d17ea30541b58c2097eb0dfc1b68c10971b2fec5ff837318052d860a0814702212d561b4925d16c22d545c68bf5248a052c81d924097eb0da492e8b6116aa2e348cc832f0c86122c16682b9090211e416384870312147c4358ff50a7e17a40938c0b08a20c8c73a838b17ea2ee2605d03f24b52fd60df8bcf17860e2c5f6c14b17a52e3602e9199180e1c2c28f886b1fea3f3409380ab17192d8692b925d071e2d8491b8bed0c5218845fa916318552fb6240832f031211e4321848b059a) (q (ReplayFast.packedGroup 6 0x3f5a451c2c71c711ea63d490e090cf067c6cb44c7858e438426387a98b9e38e2263c331065a448a163d0e106620cb443884c707ae448c1ed886708e605dc04984c509e613b42db87a9058e1f0606788a28f530c2c35088970fb21f043d48f7b0d01225e067816e90cf05f43c844c7a1c2173c2b388710b3a225c4338f75098e05f43a88f29119a19941818776919b43842e7889702fe13cc27685b7019e0c3c0b480f910b604fc190486789e613b4009817f02fa219c3cd830d063e16dc15a80cf2295225e870856710e2225c0bb87d8912f3dd40bb87511e5244243d6482f96ea04e23fbc7f7105e3c743128e88905f18843178e928fef3a4479086291e351e563ca882e8fd31fa446687f70aea225a375c14908a91ba637486ea8efb05f40bf877c9807185441d4bff8052081a4e8c32f065a3abc767836f1df124564e8891497ef423458546eb8dd6304a5a6cb4d1f692fce01482cb0572081a5f8c4f309ca0cc4196916707b20f6c25885928edb05dc3b64bef85b22eba5f6c331065a0f5c29e445b98b20eb422d49d582ee1f4a3b6c17d0ed91f2e197832d0f9627541b7837d19051f2e197832d1d2a1f2c7624bbf810203e25dcc4cb21561c925d9c32d06662ea625684549737002c00c8081234237d25ccc2f10b0a195a438c4b110e12e2627284f70c1a1844257866b0b0a24425c2c58517512e06338831e96f3069c6f94b7581020eaa5b5c2811ce52da62fb8b6096cf19e410d4b6586620cb42c780ab1f312d8616c90f685bf0b7c7ad90b896bb02040aa48f3865a0ccc257844e8f2b17dc3ca482587ea23ca3cac5f910491b963ca817d0dc91e563ca81770ed923867ec84ca90e30cc419688e0909321c4197832d0752020442484d70cde216c449c17b0f211c36197832d0e1921c64a28b5d128a129c43884ab110217dc17284911092135c337864b112604e43a8886f1e9e3ca46e487fe948312ac31f833106662902424c84916bf1394276855296ab3ca48b44a4182ae2902424c84916aa0cbc19683a7206212ac4a28b5da03204e2424cb55128a135c3348bdd10922204449813920323d3c253886f0ffe21c45accdc91ede0f22449c9450efe05ec42447e98fd2224c2bc87f28fd315c42b987e896ab251427984e5065e13dc19683a709ae19b4337888110fa04e480c84a7095221c430588690b2217dc2b88e5294bb08d452e4b518c7e19ca589ce271b2a07b466b4b0b86163ffa4a2cb1306d2251445c8b0a962725141bf838506da0da427684e5065e155c7624b119c4a0e147094b0b865e0cb45808e9907163a52580c37906e63a92520c4c1091d239e0f688e687d30fa445448d391a6388a4a2c36909da139419789451482155c7684a41865e25141968e9707023b0a4a2c36909da13942ab832d11a5239e1e087e891a7234c751836f1dcd234e1ba836b1d6122e627684e50aad20be45c85fd105d228e187816e911f12a4548485f89da13942a847cb8712432a0c3c185030e19f239acf291b910f0e25283c31ee91cc6187816c8e1b02041d446f389da13dc30b45e9899e13347ab45ad8806221a29fc88f081e02043c8453d8a7a221c20688a88a7b0fd4200889282e30f8c0b8453991a6035a19fc43b067d14d626f84e90b29011e02386f28a43485c90a451f85c615cc24b864c8a3b117c4ce4501889e43a422843e5881a100457243979f9a02ac385433d880e104c1fd8b0a86730ce419e8397071635f40b18d2c872f35ec0b18d2a867b0dcc1ba8d8486730ce40b18d331a620de469443399b0635e41bc8d80859b129c26841c59c5e071470142c790be1f2a0b8c36b1ac22e62052c55f203a1642041c5490a9a2c0202ec02f0679013e255922e80532f3c014886b05720b1c02e8083009e40fc2248fec809f013c0149237014a05c429e81bf975a06fc5e14171809e02945fb804f17e20296041805d0052147c23c848706460ce2041c0290a3e01747fb8bd30052147c02786410c7e182c3168be2809f0174014804f07462f5a027c05d009e00a4435870b1f9a34f4041812705720b1c137903f17ae15642c38c0317e618ac6194083805234f47e6805d0a3e121c1918263029641fa02ec05d014a01745e5802910d6020c0c4851f0a7e150c1664083805221ac041826500ba2d445af919902e22d62041c05d0106029692b8bca8107150c857405d805248dc02e8533215e00a428f886b04ca2d24321832d0c82017447e92370a7a14cc801804f187230ec0bc8b9b16d101760278029246e01745a48bdb17ae05e42968b6517362f7a02ecb490a8600a4166886a809f013c5a480290e16159c16582b9041601745e580290e16159c16582b904160e5c04183e516e9020e0149237010614d429c870b0ace0b2c15c820b16aa0e5c05280ab01023f32052c2c10596089c15c848108f22d5c68383a109a2029409f831b148102965d68be717260a0454f408380521c2c2b382cb0572082c05285010bb2020c1cb841f0a3a247c0728b748a3b2d540408af2872f00a44358043065a0b1c24381890a39020e014870b0ace0b2c15c820b00ba020c60e405d80521c2c1cb805d01563f32041c56700521c2c16582b90416020c1cb8bca8a3b015c07780871ff23f441068c1b0221020e014870b1f9a02ac02e8082814b00a4385856705960ae4105804f246e) (ReplayFast.packedGroup 6 0xfa643a80e7117a02cc788800b06620cb400c80af07b20f6c23984ad0ace0fa43cd87870f1612dc7ba83fb1f363f7a1f4c94501ce22f40098019082a0afc65f80d701aa0c2c8e042bf865e0cb43e585d3180d02ce07388bd0166303405984ed09ca155c27984e5057e13c42ca42bf9c620fa405982250ace103c28182bf0f962514272800b033e14fe5cd8d968a0719ac2ea440f87d213c43f443e9816622e215fc7e510d215d443e40b389ca002c15f88670a060afc71782bf044a38cc29f832f065a140c1d5840f057e16ec3f981ed19b2388405983e91a3114fe27984e5081e165415f8e308a07103c5af44fb83da38c2207c4fb09e2002c00c80b7081e1c3227dc4fb0cd60afc71c44fb8016006405b82bf09f613c46d48d9709e613942cc832d1c6233644738e1489f70afc616800b003202dc7f5440f874a03ea15fc0e7117a0afc2a88787081e221a15fc0e7117a14f415f84f1074a308407d44f1844a13cc27285dd0bb219ac2cc42bf86d2039c45e832f00160cb400c83a709e20bac29e82bf0cd602dc07b80130032410418f830d01b913c627984e50b320cb419783a706d2039c45e8225057e302c71e84f11c7e0f8c71142bf8a7a16e427d84f309ca13dc2a88c15081e1e1a034c0e7117a0cbc1968069128a0afc28183a90a7e2f3a281c4f30c7e13942cc8c0d0fca22044348579184d0afe07388bd057e01a44a282b909020b0423c863f06620cb41eb85670a061f94440886f05c6125c32687511e5237243ff85e9112e04e22f4c0e7117a0afc034894505820ae423c832d06620f5c281886f179e100c3bf450397ba174c18f42bf88f218fc27984e50b262a4415f441f860e169c06090a680d32f3c31f84f309ca11e419683310a060f5c2c982250596120416080e7117a13b400984f7003217a41fd8069083e035429c816d1a8e08a220fc32d066211e43c183d680d3089420f80688f070ae4160832f065a0c6c18f85d3105e12041608d168bd30ae424082c101ce22f418d81771a2e1ef22a8c3f508061e0a281c4f30c7e13942cc8225065e2f6c2788503179d13c645688870af21faa15fc4f30c7e13942cc847917da1fa461340e789e6139442487b70cde19b426784cd01ce164c44787e917b22f6c7ab40e781ce0ba411288490f6e1334267866f09da006415f856700923d5c160924709e245c45e88d471f0d13c64248551029613c22a8c46b109113c627684e5065e0cb42a88b4d02710afe3d4888f207a13c47ab40e785d221243db84cd099e19b433784f309ca1ea4055859109e217a40ab82bf01ce0c6a278c2cb17fd039e3db83170cde19b427984e51092133c26687a901561644112832f065a1fdc5f98f87204217a44008b6d01ce13c23fbc8490026006406e814b01f11ede44f84ed09ee185c6018225065e3c1c78f83e31dc901a6112832f183a01a460847b381560f623c8c5a30b4220123b8d2211b2d089611288bd1092438427684e5066213dc19687710952223c43883d90b0e173c2e691670f66119c235860b0c2e04e44e8891502961fda3bec60d17651dc63be90e1044a22f433784f309da002c00c87710f22224c05b4791a1c2089445e866f064221240a580fa8ee31df43b887830032002c05890e1044a22f433788490642052c7f54771a1c2089445e877d0cde13cc2768893044a22f43c884a70f6e1df427984e50016006405b85991116438411288bd0cde212427284f70642052c3058feb0f361dc43c5809f0af217dc67d488ba1c2089445e866f109213b427280fb1116177a3c8c7b721c2089445e877d0cde212427984ed09ca002c00c8b630b6e413c05b85990bbe1e4444580fa8f23004c00c80d5197e1e42449d04f0b6d1ede8708225117a1df433784f309da0bac451477d90b6224c3be87b3044a22f4424846b027213b4272832f065a155c0738e390bd248d4612477d91261ecc11288bd109211ac3be47b3844a22f427984ed1e9e16da3d4c013003a3d5c15c82cb005208123bec13916de0fcc0ba87b68b5b376c0dd8e06858f17dc14a90be844b08943be82c70b5a089460c87b321c21ea40058019016230b482785cf1f2d30b600c800b01621e6c3c184f309ca1dc42cc809f24213066870916b0f511ece87084ed09ee1ecc30b84e50f520c2c2d68f270c1a17447eb47b38f520c2c11285ad058e139400584f7065a0064190831d016218347f581450296114c3ca8f04844b13b427985b71832033c2d682250f661a84615c139128a13b4272800b0342155c6cb87cb1737052c0e2422589da13cc87085b71832089406782c7065e0cb404083ab0ba22e6c3d94c1989da13cc2db82c701ee3064615830b0f6530ae16384ed09e616dc07b800b003202dc00981df229530860058019016d3066009800b00320c3c8a581df016d16b616384f309da16b460c85b7181a033c5df4c1998320fd40bb87bc98330b1c0bb87b6981b3034443840710dd30361fa83fb10d1302e22c870c8b5b0b1c2d6878307ea1e1a2d6c2c7081e16b2604c2bb1e4d301e7578ecf06e232aa5bace771cce0dbc73648cd9c5e38541b78e20914741042db47a989e613b42db44c78326331a163d0e110e2438445185d1058e1ea4263832d07b60b1c272800b119a365c0cf81a101561db4889877c919b38bc272801309ee06ec6ee90830c16))) (q (q (ReplayFast.packedGroup 6 0x165641685fd116915862fb88228abf14c4842455d8c2a24122aac457016515469078350801b003400180b08a7f0c34356453d861e3f92293c08101f5080618780cf02d1009e0ef82271eca009c10241fd83fa0804167450b8fda064c413407980fe01e400d400b810e00e400544398e1647b41ed405d8a1610e402e450380c60d82071c55f0a6e038a27fc3db171e365a27ec4a909a913de01e8bcd06a2041628d865c8117158404583b68017002c08244f3801647ca278c00b180913b60058c1a841b002c10640d38016034a026c00b00990f3e00583ce8837002c88843e5801616a2160c00b1f6d070e0059102837f002c8084183801623f2071c00b09f9006e005801a80b719c410d402f805e070c0df80e300b6060c20d405b80b62f240e1904316a5016e02d80e38386150c01790ae80b72fac017841b03861204160805b01c5088e7a7813880b7150c82183e5006e491c15c82c10636409c02d82230bb2119c87c44e5806e0d2a243c7350ea1106e20d81c3005e1904840923e88f33dbc5bd441b805e06fc0e1c02f083600a45e18ba303862d2220dcbd717d600bc16082b90636106c160863f17d600bc15c831b0cea11e4288803708ce0d3a23ccbeb058200bc15c831b16a21d34243853308f1121e5f5802f05820ae418d8b510e9a3f2423cc5d10ba611b40b8c17117950cf62e9859280b7016c16582c117f500be017833d08f100be0178bd688f300a41d6cba303762eb219ec02f067a12041608bd7179e0eb42b18b57071e052c5a443ad97a6189c5fa8be6867b00bc19e8bcf17be115c1d68bca87cb48d45c5433da0862f5c5e783751795060e24082c101c500be0058beb005e14cc46a855908f2122c3208643031613f428883d70ba2410c5e78bdf17960cf45ed8bc707c60eec572402f97d6190c16582c107ca00bc2988d690ba216c2017c531091611e4243802f20c6235481c844d07ae2f4c5e78bdb178e2f8c1dd837f086e2b9a017d25320ae14c483188d52072155c27f847909160f5c014863f175a2f3c5ed8ba317be2f9c5e38b9317c6060c293855d077600bc19282810bc22a6c38d85f70ddd0f961f2814b082905c65d68bcf17b62f7c0b88bc688db00a45d1441580522eb45d181b916910f965f583e51795103e20785a70b4228e2207ca2b0b462c9a1f4cb8d249628421f2c5590ba22f4c5e78bdf06e60eb61f18aee867b2f1c1b58bce865f002c05191ee804f002c28c8026858f002c347801c844b0cf41f28aea836b0ee420383f507ca2bca073c0e7036a33bc1dd8cea836b0efc1e08ea281cf3ba467c83bd1d6501a66c489d71319002e03488bd10921164233800b1162227c0ba84bb0f8e290441d82c7118501a60bf800b8016216a00cc30f0e11004e20988e11219002e20a80e7117a12dc07388bd036a002c4ea846d09e20894009801901ba168c68e400b88da01a4174800b07d206d407388bd044a13b4272830d23461bcc18d8c030ce2154c5b2853d081e1c8c2658459065e25144798145075a2e3477f440f836a11b4794840e89e3039c45e817708da02ec0da84f10fa6168c3d6822509da13dc30c86151cb513c603482e900160c34012831b027e03e2236c1b5044a13b427288110f221bcc2a98c030a923c52207c90d1b9222a2199c4b71219002e601800b00d20894276833309da004c7dc400b8de6002a196cd2123963972059c30b1f0d002e07388bd016606d427684e500163c9c0d085531bd2368c0dd8e4c836b01a407388bd09da13dc207832d0c3206d41868f2718062e2472f817d0f3617e43ba445b9bd2084c72d41b5865a06d220ac069044a13b4009830b1fa63e1a196c069044a13b419683338616077c600432d81ce22f427684f700d20ba430c840f09ca004c005832d06663ee420a830d06363c9c60181a11712116c2398e5f0f2a1bac226445b89da1394196816d1ee2345c09d870d08a6155c22d441581ce22f427684f70c3208943d281770f5a1ef430a85a71cb5103e034866b173244945c443e981ce126445e43d991c244221eac755066316b40db9104865f117445842bf860e1b620dac0e70dc902ce186876c80d31394197800b09ee0cb40598069036a02041d48469057e3c44305819f06620b9c6048926866313b427b86171806139427b860b0f2a397a15fc069065a0cbc0da808116be0eaa0dac0b317e2039c45e8225065a02cc8b383db0ace0cc41ec847300d23f8c78884ed00321db41868bd102da06d46008feb056a04fc18d41b58f361e2c323877680d321d403482bf10be06d43e542bf80d2251427684e50016067c2aa81b50a7d07160e28d96836b039c45e83fb082622a2034c22500d222e42ec406987d221d44a280e7117a02cc788806907f60afc0da88ac857f039c45e8331065a0f64239817701f61ef40a0900c836b159c07388bd1eea1d6c343887500d20fec04980e7117a125c43a894501663c4427284f70fd60b8c0af817702261ef41868f270efa11b2034c3e90ace012443a894508b2039c45e80b31e2201a415f840f07aa03bc7ab84b3036a125c8608f74836b116411284ed002622b424c84cb0e463ca46e4881702ee08ac3ec81410369103e1f48875128a116407388bd01663c44198832d07b211cc24884b709961c8c3928f290ea63dd44568dc9102e0c2c35088971855) (ReplayFast.packedGroup 6 0x3daa372c4ab20311a3e8aa88768c8f05d43e143ada40a23541d64643812e1bba00fc01f24091906260816c8ac3063c0c485608b6b0a742da88371f96226a2dac2fd05ae3d0a2ccc4a70b2b119c80c456184d6049c83345399ae20a04731448d859a129c7cf445b91421cd440644158ea6273a109c2131bb90f460c5818d061e190219cc4b70cc905c60b8829f09f213bc30c88370c2a0a5c70742bf831606246d28daf1c21091e2e68d9e82e3139c27c8189048e0afc322860d02e21f7c40c81931b4105c627384f9057e1914306817109de1864123830b03120ce43ed87f9032618546ea433989ce13e4322860d0316069c30a8dfa857f05c4185830d057e1e743d387ab0f42062c0c481a70326361a15fc4bf048e05c418582f5057e1f6c3fc87fb05b608d40c9828f04a61b047948faf0ff50afe15f817105ea209c41b823522b61fb215fc4bf02e20bd43b182bf1032185433385a710410afe15f83390ec612fc0b882f51f5d0ce627384f91086013c336859f0c210afe25f81770fe2122441f42478be205c418582f5057e013c12387dd0fbe1f6c3f884b714a5091e2f882bf009e05c4185830d0562091c32e84af06720f42123c2bf09f205c427786190ace17c4027830b061a0ac41e882470cb212bc19cc4b7067205dc3d3433985b617f440383391069091e186830b0be2013c1e882f509ea13bc3358317203612dc20a884110321fec48682db03aa091c3b144158c2a44243b386bb082a062c3fc882b03aa116c89644158c2a0a4470743d18f9220fc406833d10510afe0b8830b061a16641e882bf0ace0c342468561097e318c7e242bf89f213bc30c830b061a14e432382bf0ae6105215fc82d0faa210c40984bf05b608d415f4539861a0c2c1e8848d0a7205dc32145618bf2206229cc4f509de19bc2db85da89e7110c1e5448d8bf21e9a244c2db0671105672a85f90c2a20621e8c82d0faa210c409833d85b612fc19cc1d5227505c61e8833909de139c2ab85530c7e13d40c58189174610545f59061073a174419e817087a30ce41d6c18b03120eb45eb433987a20bac19c829f06350ce61e88009002e00440c6818f05d60b3c00e80b71e2211ec02485670cba123427784e709f2184419c85b5068247da19cc3d10012005c008818d031e0bac167801d016e01242b389d30d1e055c19c8b030f390ce60c581891106062402482eb063611ec2b3865d09ce13e43088011003a1234241815709de03bc8fb8341207e2d5c7e1813f067200040c987a687af130426a43d18b2a1d541eb82e7028a0c643b685390ace13d427784e709f2052c30684890ac2114c83083d109e6020437584d70bbe142e0be821a8913139c27c860d0ace13bc0048189002e1b9405780810aae177c2858573091220aa285c82d0913064c38443d187ae0b9c3aa83190b2a1db429c84ef20c2139c27c860d0296159c00481890bbe135c24484ad07a20d3c37280810c8605f4375448989ce13e430685670312122437283dd0c8e190c23f857302ee3dc43ea44898012062400b80af01de142c00043d78eaa165429c856709ce00240c6801109f2063c00b82cf091211ec246801d0d1e02dc1eb829f028a18340a5808120fe0d3a3b6c755053e1d54273818d09f2063c3b682cf0c1a16645f0476d8632139c27c860d0b3239823aac4ef09ce0c6c3aa876f0aa60b9c3ee876d0fe91dbe0c5818907a91db680587f11ebe1d4479491090fbd1d562ca831b05ce14e40c584f903120f548bb8755105a064c14d8d908eab06240c583d509de418427385570ace002400b85790eaa207c1ed8081015d1d560c4818b07aa13bc27385570012005c04080af0bf21b923a6c18903160f54386c4ef09ce154a372cce303da36822cac5950dc91bbe0c5818919a231140dc8cc68b2b06340c78595059e06240c588828b2b0c64173818b09f206241ea91770312062c34f83d509de139c2ab855320161dc432184c90dde11a42b0c5610b291bbe0c492028ac317e42b0453980923d9c29c86e5063213d4273818b03120f5419e8c5a8dcb062c0c490ea8d3f36846f381b918ed190606782268a7301247b3853905ce13bc273869f063219045c380491ece0b9c29c869f0632190437786e50fea139c27c860d0bf202043f1854d1e351c260c48da08de706246d246ef85ce0c64040814b103a153426b882908c23c3a320c6410edd1bae3b986e58312473a320c77309ce13e40c4860d032619046eb469f8d3e1dcc14d832109ea139c0c5818907aa0cf4704469f831606241ea84ef09ce2e1a2c9cd9118ce06e46ed45398012005c06f80af0a72337c0758e308a73002400b80df015e13d427385930d3e03ac004801701be02bc65f84f509ce14e42c946d98db2377229cc4f509de139c27c80170a72062c6ee81891b2e063411485cd0db306ec717469f81be13d427784e70316063427c8017197e1a7c11485388d3f173c673468f8012004400b80af003919360c6818f05d2481400f82ce8c8f20ac2fc88c88c8720a42fc88c68c831e642fc87728c2f163c17892048bd33e8c65b45e185d200240c68189002e235c90245d59b921a7c7f840d78982004400b8d6702da0c3c06b45a981be16a40bd87ae8b7712a486845b182e61f3a2d6c861109e46cc2d083fd1de516a60ba81730ef116663ee85f90fe9)) (q (ReplayFast.packedGroup 6 0xf0c26088590c1e1f0429f843c887f205445588951196169c183841b87ee429a1d6c60f075a0cac19486d708361d4421f443d875a0cac19488c109de202444c83d79b9212ec83643ad894a127c45b42c1894a0c9419585f70879062e0c582c111820b941e184c109da13d426b91070cde0f5c25d88bf075a221227ac45909df1294192832b213217dc7fd44ed87861304276445b8cde116a276c60f115d0f0e1e187c489cf19bc8d042c18316219442884bb064a0cac19484a50dae1bf4160884d07f2139a160c4a507861ec426084a909a2183c22c82c110a90eb6192832908220eb2273c0990789062e42c83c30a7e1eec27390c31e221e7c3da818b22d61e8a273c53f07861eec3e884050a7e0f0c3e889d30ace0c9c19484bb0b420fac381873b0b8d0f0e1e1845b0cda05d442c44b18b42101485343e5864e0ca43c2877b0f2e0f94237c46f22d1125e798846f8b421c1a220cd37078910fe1eb8baf1165106e44482e507ad0f961f2841b112210143c0441b87f20fdc3cb43e5910a229c208878487af0cac194849d0dae45121e1c3c311810f468368f7c878705d423584bf06560ca442c889d094a1b543b484d71e6219bc45f43ad8ae20f0a197c325065617dc24e8ffb07910b06192832b065217dc82f8470857310fc237844085030ca419586be841b17247bb8876838712ac32e418f85aa0c520c6c497215a44220c5c1d50d79062663c81bd1bd505c60f28090801702ac68a40098012002a03cc00900f1038e00480e282cf002419740d7801213b2069c009041902be00480d280bb002420d405380120f9200fc0091695006e00482c0802f00240e14011803600262da818b0312059c1ea805309ea139c0048017002205c43bf92050156007c2e985908023004400b818b0312059c1ea805309de139c27c818f04d609b4093860b0aa619ac42b40178012062c0c4816707aa13bc27382b1057216a42ab80810ede0a5c4184011903600240c5818902ce0f5427784e70aae020414d876e8013062c0c4816707aa13bc27380090022005c3bc401182ce00240c5818907aa13bc2738011002f17842a9401182ce0024008801705da158200bc01110c6059c0c5818907aa13e440d91770f220a6c02e8db28013002400b81710fc202bc3bc809701ad059e02984ef09ce00240c68189002e0eb4258828111aa155c7928167015e0f441d183db07ae1dd44258cd519be0eec66c43d782ce1e2a1e8c4b1031206342778053050223547928167075a1e2c0048017015e1f84321877882cf062c0c484ef09ce12c414085570102220c0c6805311aa3c9438683ad0012005c07c80fb016e0f5c32a863f0cd20bbc89e8f6704ce0f440a781670bd10f461d6885709de139c25882810aae116400b8189031a014c46a8f250012020438680fb016e0a2c1d683d70caa0bbc89e85f101be0f442a182d721b90f5e093846907ad1956273818b09f20624305869f0b6a218c2fb8852850306240c590df106e04fc3d084ef09f20a0430c879c850313bc27c81890376357414086190ca91e860c584ef09f237846b788370502449a3cec18b0312437c6f48de10296189c6ef46558312368a258c2a1075b014c277817105d20eb402983170b510f5e5de84851f610afe258865480a70afc029818b03120514875405d8316379c0db8e0c80a735340c5818921d60afc1eb8deb1b4a13bc273855720c20da41d2839d1c3e3914715805d0a561b9c7f78053027e35c23cdc49708c212d41fd8bb88f330c1c79d47958af239523c8c5f910351e3623382cc8f1705ec3c643d185fa1de418483070f5e0f443fe47878bf2397a3c1c4c1206d1dfe0c6818920f205c23bec5730802125c796477783aa44da3bac7e1013e212a3b9c29d16d11dbe0c581890b2500fe385803f08a51db6258865c8eab0bf47a18f7c8e9b0664278473580ce0d9a384c65116891bce1328d0889f721ac1ed422589f633620fec02903f906d60da82248ddf055c7c9433f805a0cfa282c37f0a0916262588588879b12fc913404d857a0132045c3cd01151936289918a842f0bfc10b42c5858a4152323c2ff23b9185e18389b084b300a412c425582fa4622026c2cb009902c6178858f2175007e05882f1003e0952058c2f1016116c60558f2a84ab06340c782550b5916be2438f5e8b5b18fc8e1454b88d6406222dc46b09ad0f5e0c586f31bd606ec72742558e9a1c3422d83d70316062486f808104aa2184423854b0b5909560a583d705160bd432383d10dca0b5c0bf82550629116e27784e70316062422d85530b5e0c5c1ea45af8c7e16a6326817088b7116c85a84f509de16bc273818b09f2062430c85530b5218546ec8dfd03763c722d4c7fb0b46295222dd0b509ea13bc2d7880f1082069c0c58df90b4e22921ebc0110f19095622d86dc83030a3411a8254816316149024011802202c442e80df030227da118c2f11709035e0c58189198e33440db8cd281ab396c7058e590c46052471f40118956004433480b107ae16a2058c0b1031a0624175820502e100468d98011002e037c06b80d5031606342d88231061616a22d8c0d70b52274c2b385b102e61e843dc83072229035e05880df0c7e06340c7815701ae185c1678167197d185e06f84c1002e0ac48db8bd08163037c0048017015e185c05846eb8a8e) (ReplayFast.packedGroup 6 0xa8c51c8aad0c2a21e490f42a383f204a4186861b172a02ec26083432226341c3c6871b0b363d1c3a88f290b520264151870719f916a62d48a208e3b069c86344d982e6269a1f7c2e502e6253426c898a82530d0c0bd812882df119c1a38452825307e41f783430e3a1cac260830f02de05b454080d101a62b2c7e587630ea63d1c7af90990be22934569846702511c761a1871d15891cae0b9897a8e3b186c5408acb0c2a0fe471b43c793d62c5c1e38b2687df0d0c0bd81f9068628240b9897b09820fbc883846715a642643a88f291b922b2a1f7c34307de28221e2c337078907e632a831303f20c2c20c8b251e4e29bc7af87511e523f2c555471b8bf217dc53546558caa1c660bd83428e2f1b7479483f19b922c92108c2f907e107e61a18655083228dc0b989a5042207e2389cf5320661caa108c30d05ca129451b82e906363c9c555828b14de185411a8f9104221d4232ac34302fa2b6231ac6350ca91c360c689fc8ac315844a680c113291c1e30a89fc8e0b185454b46ef8132025c4ec46e58ae215cc4ec46bda2d2265233fc111002117d620b840515dd062e0c585f4822b062c08a465583161c6a26ec18b09b9190e0c587188c6b062c33f45e98c2a2a7a2f0c34508a516d605d812d1acd16a67a08a968b2b40848c080b28547168c2b884111fba171c15382a31e5d158605e80bf14550fbe56283ef15950fc617b89fc87df0fc41f741f993d207e459244f985c61df220cc17d0685100e201841889eb27ac51c81f9164d13be1858b8088331064593449f8c2a25ba212c879035e01940124343893e13d4484834311f20b4c212892b09f22364260890305fa0a3430a84ef0eca1dac36786e30e3a3fc4096873111d513e627a817512110d0e1a1863f09ea242424f817505ae2364260890305fa0a5430a8425125613bc3b2876b0d9e1b8c0c78ff111c623ac377830f04662f02212c49f09ea24240ba88d90f060d0e49684a512060d0c47c8e8f12350d0e49684f51212127c0ba88d90982240c14a8615068613e448b8425094e248c84c87511e523f2c48d4425893e13d44848903052a18541a184a5123612ec7e583b30ec61da436a8753084a3ce484c85f121da248a1a1c45908ce0d0c3a344f9a20e127a27ac49f09ea19b429f86ad0642236418584bf120623ac14f91d311f113d649684a505ca13d447c82e71e4e0a7c48182bb061a236487a87630ea642643258a57124513d624f8f5f0ea21b2c27a88d922e204b44818303088113d68be890289df3df448d449f925213bc24f88eb12520c2c79388f909ea24b40c6890289eb246c8b5892b120618542008f82893f24a424f84ef82fe2422276c5a707ea42c224fc49f1251134e8508f6f2211127e25b817711b20c3479388f923a6240a24bc4a916c50d0e2fb8922807f066c6e9803e8657151c1fe8f2286530d0c544418b83160cac1948af70ec6442441c4471861e11be10080cf03be04d48a544418c2a3d220c5c18b117510fe0408341076110f6043814f1ab200c400843f18d0a1d9c6e443c3896a20921d6cf4d22390c9e20084ca864b343416080d302d10b0606580c7002102be18780af02d10a060d382868317062c160843f064a0c9c194849f087a0a04382889d07da0fac05d859d0b4e202c1858fbf20810b06192849f0582062e21f866d064a062c1d688728583062c43983c309aa12cc26b8459087e0c941958329113a0ff41f988bf111a11c47888713058223021e1c32509560eb61d688c0865f151c31a4325864a223445784a9065e16543e2432f865e21640c5887308ce22741f883d1117d0c9621f83250fde110445784a707864062220c18b10e6128c195832706521f1425f86bf113a1c141f983ed07d602ec061859d2042202a21fc32f10b10c961e1832509820b344574325813e128c0c5832506560ca443987c5097e1c5c37f889d07e60f121f8c4bf064e0ca41fe849687a319bc26b43ad88be13ba197c3ad09520f441f888bf02ea1f143c1901907860cbc46043ad875a22321e8c3f107a2227215cc5fd05710cbe22f832e87e3062c43943e5803600441a3844e87a30ff41e843d7807a16ca1e8c4bb064e0ca423743c986be0d8426f800306990eb61d681750f890eb626083ad07a20b321d6c3e509820f441d683c911660fc445b84a102f61e247a7880911320cac19483d687e312ac1f843c987ca0f4437283c9065e23021e4c3e5115e0eb40c5845f10f61e0c43f83c910661d447948fcb10d90f961f288af0316117c09c43e5875a0f940ba87d087cb0f940ba87be87cb0cbc1e883e487e319a426943e5a1b205d43eb43d188b20eb40c5832506560ca445f88730786126c19788c1218622743f784bb07e6027c22043c388ce22ba1d6c17509460f440bd85b907720c4c1f284a31e9e0f0c17c83ad11390f4617e87bb075b0cac19483ac87870cac194880305fa0eb625d83d083170f0c1d683c3031622721d6c4ab0a95062e1d684c10f82062c193832905fa12ec21f88151b92169c3b287670ed61b3c34286e307e202ec6b3812d108a185414a8285054a0c5221fc3ad0982183c3e0818b10162d6445743e58f0a12ec1f243ad8f1e05ec0c5c18b0f1e0eb421ec4bb11390eb642c83c30a7e2e5405d84c10f8210f422c910709ae19bc21f82e5075910fe194843e887b))))) (q (q (q (ReplayFast.packedGroup 6 0x26623eac0f701f200c405b44f98b4a13e2327c09f07660fd42fc864e8fa70bfc52f47d18cd60bac5cc8585041637bc10347cf87ea03823e5c46109951f261fa87a88cbf12dc470865e8f8f05f446f47c5860e46f23e1c2bd16e11efe4c78401130d1ef60708940842738cc1098d188f7716844a445c787ee171a3b7c0410edd194e001865289db0c1c276441f8606107a3c8c02d20f514261fa879089b30bc426c40ad8c8a02b219fc509067d1dfe84a81df0616455c174877e8f730c1c86447b797e62eda3dac2f10b0a1972117c22f15820fec55a422f880e08ba3d8c571238d1ebe0f081e3076d171e2d285750b8d1eb616a8ff0875b0b641d647ab802e03da3d4c3070b4e238433247a7923e168c47447a58b462b3a3c4c1df0f1230023c2c0490f0a455a3c5c78b0b6d1e8e5c88f0a8313062470847a1838e369236cc6d91b2d1e7e01b83508f3b3f345bf82068f2f115c29983aa8baf06c487385330bad1e4625a90d68f1f06fc102478b83c630ba125c24b19011e260d085cf040d1e1e4cd818d12d5194e00385608afb194c2be8dcc8f0b159c81e47818bfa268a3bfc25904091df628691828ef711cc82644e189c206823bcc2c3022206fa3bbc3af075214447f94775853e46323b7d04b174e1972019c0370066113a3a3cd991bbe06ec71d4705817a1c12398d18f04151cbe01b921a8e57077c17490b71f2d07a626f81e88aab35a42aa4705817e28ba377c1591f8d060e6e3820882df0c2c1749021161605bc7c08f7f200e060a0b7c30b03be452c810800f02dd1bae1c8838519051a26344872e8dcb29fc53d833714f1195623a8bb087db12d41d983f507d918f62d389428bc300dc825459f875e0ea428883508b1b02f405f8a288acb159404783b68adf2b5c52885f71495158612084eb1fa514f64358d09089914668848a7c89eb442455244d98b0a3d9210bc615042d12c614b8a1a84cb2dc42c2866b17320af4103832104ca45ca24bc727053615246e84441a2121854148908e885712d41fa912a882f069c20b441f8c2a407c88444178b4e46746e4432f81a204a41a1866d0cd610645558b3b065e3e3459244038c2a3d041f7c7650ece1b3c35d821687b312fc8e9432f88060cbc59d4129868604a406886550956130481a834302f60d0c32a84c107b216a456d8a8115962aec2fa86ea87b305ec5658adb080a2a0456283b3060612c420f80bb0a7a28221e3c34108ca0ea20f9c45f0bfa18f20cbc56f032e07ca197c40516490a8e30a8a8082df3e04120413b8c2a2ab2094c17302f625ea070c4b707b103461a180ad02de034415180e10cde02b40948343061a45c424b8b83063a02d43778b3514e60464805813b19810a8e06880ad025227b41a18b3f02de13045578b29060610147b591150a8e15d457f85a9163107e61818f8a825302b41a180d101c204a4337904f234628ec4d48aaf0c3602f430a80d91a3d04a605680e105d22cfc09486a1209e186c55786150a9239348c888d504f214cc0594129815a2cfc1a180d101c228ec094816f82e626a2094d171025a2abc7a08615034e0a5c817876481c302b41a1817b15b903460568419167902b61a181f902520a8c18580d1015a19bc793861b0b3e05ba056c0d102520a8c1858343015a3c9c26c8173127219244af40ad878e034409482a3061607e41a182e903be1a8430d80e1015a05bc233822d1f023dfc30681a1040e0f4c246416f8b360cba070c2e9212a186c18586a103be3e5c10280e10b1a07f469f82630bce05bc19743c781a20d0c1e380b50b2e110426c43c781a204a4151830b03f20d0c17481df0d42425427a861b065e119c1e3800d2296021c80a801b240d0f1e0ef82e91f2e081428c826310d6114a197c71b082e397a068c12903f2034424b83ee81a304a40fc917105462e5406880d305ca12941a1832f078e10ac5568b2713d63f2c04b87630d321d4c0af9099244a044c59985f102dd10ae0fc832f098210ac1a181f9054604a4260832f0b5217d41858f270e36166c71a43c789820c2c84a8d17220d0cbe1a1832f016a165c1e384418dde1b9466f432f82520a8c30d82e903be1a8427a832f155a29c430a8786865f07e409482a305d2077c35084f522e2425409d830b0982345c30d8b9501a2034c1728343065e178422044f59b8245ca220c71b0b36397c382854917690cbe1a185f50ab238dc71686271c5d0a8e0fc812906860a8c197849701b21584220432f865e0d0c06c80db0ac2103c68e44418c36347c20bc173093d0cbe0fc82a302520d0c2608b950176105c27a85a9065e10ae2339106865f10ac3a887571e521ae4341844114621c1c50a85f708be0cba220cf410eee2702215d0991ea6279220bc1f902520a8c26085a9005e45c40968b95061a0d0c174872b08561c6c7a387510d96105c51c8aad14e20c1c220442b8982055c2548bd1011e0234215848e882f1c6c7a387510eb23ca4365873f082e27f44f987071ee5105e2d18f411ec2105c545472b898216a42548b95061a0a7c39584671e8a451c689472b85d20c340ab8bd1011e023416282ce8b5311ac88342a383f204a4151866f07de0d0c30d8173093e398a1f7c1f9025219bc1a1830d23462e0c18e80b50dde1c6c2cd8cfe85470d0c15184d907de10440b9898a854704a40fc8b950c36) (q (ReplayFast.packedGroup 6 0x27a40de80691e222b640de806900320bbc89e86050c0207d4029821f146d014e067830f0402014c07c8ae900f6034a10fc253155507d603481bd1e2207d20c5c30903aa169c061867d04fa087a034c06913b600640de823303162722034c1bd003201a4119c66b224901a656c806902c2062c333829504fe08cc511427f85fa0b540ea87ad0dba09fc584406980d22b62157d1610299060679b87d2803327a45378181037a006433582eb16e2410417a82af146e185411a82db03aa1cf2157c66b095e24442b3917905b625c44ff81d5032607c435886b9055e2a8200cd19703ea1c5c541823505b60c0c87286150f62282c100812d00320a123d8c61521ca0c0c3d84717a32e06f43fc858305421c5c30d916d032636d23fcc18b162907d60fa8ad88f631f143b190448e2f2e3c8eb4621a44602dc00d8d628baf032457442158c42368a0fac175134906060de818122f219ac17583211e222dc4820828b05ea1c5c524896114c627d430a81a703ea159c91885d7232a37a20fac1d5013e0b840fa82150d611cf633e86cd09611cee6f590891cc51c5e38b8a2313fe28cc04f8235102d1c5e38b82350f8a18543668a1a8e2f2a6438b8aa8830329bc56c82fd15562cc416d81810d861b7c88b47178bfa3d7408c871680d3062c03446679506062c54c44e182ce138210ac6b90d960852157c307055d06f60de8b3a8b8f06b405241bd93d2199c0de82eb216a1a842e385a114ce2a840c986150e761cf46db90531b451cf653385491f1e391c6e985750eda2c2239dc193226a3e3c6d185ef8a5e23522e3c667037a0bac35085c70e7615646db80c5010220ac6cf8e5118ea15d40dc8a631bca17bc3b6473b8a9239247bf8f81033a3de47c78e4d0c2a29222e3c5490ace171c2e28a4914ce434c39d45c7a26a20ac13c8f8e837b199c17585c7053e0c6c15d87fb037a27fc2a482970c2a381c70791fd20e506f633385c7053e168c175832106360aec41185490e7a1db430280db1c1639242ac8801010237940de8c748e7b15243ea87f90e7a1ec22e3c7fb0b8e27fc30a82a781b61b0415345c78b8e209c52445c78cce0bac06d86c11056374c89a876d0b8d1fee4da882713851fe63ea8575136a100c4e147d59446100c54c46b38a6a33322e3c6b31e821d8c3b387c50e7e298c2e38a668d67292454c8aa105b6027c2ba86b28e7b3e7439e85c48ccf199c56c46b389761aca3d8c2e115e11c5e7ca82568d83168c8d346678cce2cea13fc4bb0b4e3ca435c827f0da5199e16b82fd223245a459243df971e44d41ef465788d20d0454444e187b60f741a383b5002112f625e8b2480e70da4039421d8d86087433e44dd89c21762250c6c103010a4e7a1910a843b074c10e428d9eba04648bd418b831605d4119c9a5061e033c3ea87e883f3465c150861b22da383a00cc6cd0d9e19f43b281d30cce167400c418b831626d44ff82d505fa185451684bb2232442a0c5c1f913860b5c14a818a83f307e41198253852a1c5c3d6423394920bbc04f81d505ae128c17c825305162a846e487630d323e74119867c84a71eb436e8f291b922a82119c233102107e60fc89c3051a08d4169919f0dba3fc211bc01b029d07e616982990f5a1b747948dc92355062e7f886dd1e52447a013c0271629029608a84dd031608dc129402795b2009c33b8175014a2cec0fc8471135a12843d8881d0ea107e62cb8c0f1cad029601380a5168228f416c8293103d0296013867703f212842b887b10ea23ca48b48a2d0ff2029472b41f98ff628fa013c82503f220a4013897d097e077c1788adf0cf215245418615052e2dec5cf87650be21a0c32c86570c7612bc2c58ad521c610dc75f90731d8120a650590e515be168c2a4890d0ece1cfc41485c883f32b7c4e4857521ca2b3454183f70b4207e2415c1931b3d20a61fb8acc903f207c7f848278b46100a149c2931561209616b829d05fa0c5436e8f29235e45b488548238ca2305a410c0bb0835207e36e8f291b922caa40ecf2922d2265a40dc01701e1086610c86b90e763d8240cc2dd2335205e16e86810bfa45d240ac0750021009e100830f019e04cc09a8026843b0bc410e418182320602407c11d024600420c0c5fd03010efe2a483be8b6b0a44867449b81f6488c04380dc890f121c88e42a78c36396a152c2951e821dac37187670d761d9436786151fe20a9c15291370b6a0a1220dc3b30b42106a1e2c49b07660fcc1e243cd8b460ecc1fb880e84fb09f41e64215852e069c14084b102c60852409c1132149204682c815e901f030c853480d8e7e3d8210bc7670d761d943678216855b0ab410f480b802e0822404c54d00e2311a3ffc7ff06bd201e16e913a877f17141df8f60900b0bc432e916522e5200e178858b0a1e19721c3cea51dce0e1c65042759f8609d48f247ff8a0614dc821822a8ffb0ec429883a88ff7036c3fcc5a31cb91fde5fb90208feb280c6e48ac08fe7079400847f1a2f22c623eac1e50fa90876103821d0cb91fb61fa87ec8fdf13a460047ed881a2c9a3f5c2c3056a09ba3ecc2ad04a11ca63ec872888df0c3423747e9819e453410047e5832607c2013cfb3002e0bc47c080268fc70cd41d447e1832636723efc5170a3648c23ebc3f50fad1f7607089748fb7032406680108fb31cfc2e547d7881a) (ReplayFast.packedGroup 6 0x2adc79f8a788fe7059c07947d184861f4414087f3102b033c32580f89027101c1fd8986902305fc4bc4805810203e407d80cd01921f0c05b803b0ff747e426487708ff3259c3e789788fa31f448f5412382fe25fa03fc12300fe05523f9c7d102511f5688487650d06152430a863a8fa3090c35084f88f3305f44674181935e168c0c089748c0b07542d180130f32181409c47cb81221e940668167221e0042394c575081a1ca4265426b901e09aa144c44305111f0e22b8fd30a660eba3dcd0850755192e10081350266033c187807b0c951e4619f8fab0f210a9e78882a68123079406483b50146024203bc07701f203ec06681668f633f0484247a186ee3b4232fce4f0f4231e2113cc7923a2393a026c22b044e14b4026464b8fe6452a29bc4570456089c7c08f7f0a6e013227cc2810cbe0b9c27c829f04663c9c15d8177135225bc17284d32212192c4ce44f98cbe121c1408177134e13e44c58495081a0a7c79382bb096e0ccc3b187690ea61c0486a84cb13522ddc8a444f9934e106414f84f901561ce42938567130a104c25b87b889f324e427c89390832075424c87b1096e168c19987990ed202ec38084cb08262efc4c244f9935213e44ca47b1a29211843038bbb13091e9607c80f700ea059a0c0c30703020ce23a5c17d11b91cee03d8814801300240a9471793321bae25a83fb0f51190e2d385a3133108e6145814c8203190c08082388d4f0754899418b9b921d8c3b387690d761a9c0c546c1818602f449046b18156149c1df45b78b6e14b42ef468f81ee431407d46678ec6372232fc28123d5192e3b181270ea644341374487850205dc4a6428182fe0a044f991131411100e201840113f2442414b907c88070384582865e85c313ac8bf428185c20a0420185a71b9229c43b384011019100e5348a450b46085c19942e188320a040bf82e1048a2934212861b14ca298452383f50c2a2de2170c2810cce0b848bc89bb14ca29cc2438a6085c3199c8bc8281093229946e487630ed21a643a9870105c226fc1728f750c9642841f785670be226e420189b685c30a048bc8a651b921da438087630ea61a64170849914e60fbc7ba864b14b2159c2f884030e3519fe03a80cb01f1199e140817f149917b62f682408c8f40a401244fb834e1cea140c17f09f6444c1404637886e2ab2300cb230c8e2772140c4c5050219e406d861b05463c7c27fc5a70f490a06151861b1596169c6e487650ece1b3c35d84ff024e18041fa83fb0c6e08bc53d808108d22d740a7828b025a0a0231bc4c9098a0a9c06b86751e2611a44e287d314f1180630d8acb09fe0a8c2628601093237243b48701158a0fbc2768abb0c0b02ec5df4601854e19d478344ffa3d2126427f83f5158a37243b386bb0b4e035c54087d3138d13fe25b87a901c229f227dd113025110de2008f60880712b45de834118821214409845487df12d41fd87ca87cb036c78043cd896e168c2ba9142877f02ac2c391ff0b610c8e1fa84ca81af02ac176858701ad0aa6018902c854f0bbc303916f0e3d0916055858709f616c20fbc4a505b6027c0fb911d0ea21d6c3698687048909fe25683e483ef15e404f81f7223909b603d81450cfd07066cb913509fd06ee0dd8c5d1b9e07046c741f984a607e2133c3ab241e330a132c4df033906ee13281bb038e3192132cdf7037232ca129c2530dd60e1a129c37f07160e34643420d9942372c1bc8c9083f3321464f41f39276064c4b04005800a3f8203bc07d00ee0042013d19301f5006600c802705e2099456c8019004e07e42c282f102ea0a744d280d70142029c02980d30f6a45b48d7910b0eca1a0c2f886370c7211640f981f582a6099c0a741f38102153457d40d78412082c0cc82bd03c2034c0b6816908fa032c4078778804f009c06b80190b1e02ac1048f630e720c8c07d40d78032009c17880d72346413c18f8321057a0a7c8dd82a881af006401380d70d420a7c79382bb057a0bd41868b7701b607cc7928d4103ea08344d58b2b147a2c6c1d985a701860a5c8538e8b077639aa106c6150d8219843b286830c2a0a5c2a483ef219a39ac31d8437146507ce17885670b161944871826d0406036c0fa81f313562cac51e8b1b0766169c0618297214e33a41de8e6a83e707cc13f894e83eb2ac454c897113fe168c2a4820d0d1e0eec70c90231c35035e00c82f1004e035c053825303ea077c18582070342087e26f8f7f180107d61298019014e028404982f103ea285c06991af02da11cc32e917303a6087a0fac1f5079a0a9c18186c10c2a19843b18699097e152414b8b9f0be2197425783bf13ea1a0451943bf897e0c0c8e983be879b2a644b889ff15420c241e643bf94c60f3453342538032028431f856703fe01241298471061616b40b780cd002e043c261857c855307d413f8971054f265c4b0894f0976474a13fc6c10a921a3a032c06502a509f6257880481af0064013915701ae094a10fc21f1562201c53a41f38d8207ca129d1af043e28f455891d314e9087e8b682a683eb26ac51e8ab107b229d20f9c1f30d823cd43b3873f0faa0efc67041f3880625c2013c0190552009a0dec66b02d70c843e187d081af077c185872b0b5a001c32982411f0202ca034c74b03e5014e069847508e605b40b582bb01960b0406b81108033))) (q (q (ReplayFast.packedGroup 6 0x95e2e68594844b12e425e41d9890e27d20ebc24309f1043e08785ec833b18fc2be418582ee05fc0c2898115c62b440228471098a19dc1f24185a45201120c0c18500a311c41404045808a01440eb8181091201440ce8469100a126a0cec19d00a204e402281770869075e0bb8798833b05dc20c818100a201143e8892f09321e6449a893707ea0ecc25a81d70272067449e85a103b21d943b387690d9e1a141f58931046a0a4409e861506060a0c295813102061b520eccf3f1261075e028804503ad0606022805102ee12243cc81811266075e24c893707de1c8c7949109126106768b5849a83032efc062c08108d20d041d4855f076101de1128d96808b05dc022807701a101163e88489018a11a40408bbf008a17fc3fd40c580a204e402884990fa20314028807709321e1c08ac4610f360fec3ee40c5822a11841fd80e112a901de20c8077091201443e882eb0cd612bc190865915f2473c12b40458336184c6dc804480ef122420c832700a201dc33186490df60bac3e884af22523e3c2ac8469032606042648d9680ef01440628077064e26bc0c68972818b031403b87d1098a19c40eb8db707c236c411340c5818a0ad415880770fa2131433881d7033a478c7bf822883af473c193418183263662062c077064e106402884c509de19240c0895280ef0c9c0288077018a254425b81d5100e25ca0d5c4b70826004c3de40c580ee1224257841905d60c9c02887d12252031417583cd0356126425b841501c21034302894683570204234843e80ef1064175832700a2403c14581ab093201da0d5c4b705b61f344b98193046a442430a8807060609fc3b1876503ae07642fd86c30d9e094414181ab0b8d01de0288489064e106417584af0fa244a48078077018b11642308139010210fc0288f8f018a1acc41587e10b4215d44c3443f8b120d043fe8553076101de25b828b00ee1f5420ac72912d101de04883cd010211a41a08077001e2a221e6c5591f1d0c9e3e8805112c61064244832712ca147c3ac873f0ae612642e586370a3d0c9e25784990c9e258c3dd8487082a168c1838767079a1cfc4ac832708b2132423085c90272150c21f4327882a1da4380832712c51eee25b82eb201e0a2c4aa8549221218545cf87650ece17c4341873f0cba18ec2b385cb8992172a3d3c2b520111d7e32187ba8e973c4433587df06911bee0bb87c68cc705dc3a5465799b638f2327c17702fa2342004c00902a9192e040800916b9126e040849b177d12260bb848900a2452231bc75b0e020c9e193895a8bff01843e144fb8c2a13ea249c94b23a625b2244c177091201444ce80510bfa11044b7448980a21f4412bc17712bd01a62fe829b0a9a01a412b426784ce176221ac7d1125e24fc3cd893683df1f640f7441f88d2053a20cc05123d510564b18333090d1006276881087bf11843fc434588c21f22193c4b5064d0c8e25a832284ff44243af91b8830b05fc0bb8956822b05dc4ad4045868a114c6e9804480a30454028830d065e3eb4068411580a204a2079c42d20fd01463e880f3022a014454b8a471382193c54f411581e601440bf8815155e2a5c54089c113fa45e418383cd155901460798499096e0c0c0bf8815050208d413f83df052218548848807027a1d8c3b287670ed204b434c86cf0d0a1c0401282830176014408a89b309da277a08ac18505ba027c0eb81d502be045451586fb07de36341f643df93b21224510427f938e1224504413d852208d420f40f381e61f4409e828104fe1c340c68401153d09fe3e880f3027a0a0413f8a3b096e1f121a3c0810cad09fe3e880f3027a0a0413f834722f212dc0bf8a810912271a1a3c7d101e604f414084b7060e103c19c87630ece1cfc41191d30c6d09fe3e880f3027a09fc8bc817f141109fe3e880f3027a0a0406d817f14120bac20789b30b120674415413d895a1f04100864b012209fc23f81350266034c09e8167068e0f7c022427f8f820804048847d026a04cc13f44019b9210543b143c38f4e169c2d088ee83ef124c1408ac508ba1002079c41901e612643e8843502fe2b4c5878a6b13ca0f0c22c85ff14620c1c0ea83cd03ee2ccc8bc8b348bff29ac3258201019e04b40998aa701e208d46ad81550516107a1e1cb1f07ea12dc1e184cb166a1c8c8bc8f2916663cfc553443581e612640bf8435096e198c22e85fe8daf434c3a845ff902a100436b83f50fda277c8bc85ff16511b5e26587250d323d744ef87a9136510065108b071b921ea43b184010ea62c5c85c87f08cc71f445308a65148e11743e74601944e45e45124435896e1f445268ac5138e2b2c04f8f5d07ea0ecc34b869d0d321b5c37f8725017210d426540f3893210643f9881f01e60a043008663166a06345534663896e0c1c3e290b90ea23ca46e485e90cc51f16557848913d9180625b881f01e60a0478887c5166624342d186010ece13244064601921a1d9c3b486bb0e02132c200860115391f1622e84b7060e103c33287630ed21c04265882308022ab43e289ea9047277c3e28a9e903f03cc140881f104628d40c689fa9047207c079828105ba28ec26989fc903f03cc7888a3108ba100e383840314711fce079817f050228244e38acb1b921d8c3e28a8081e7192c10080cf026a04cc3f9407d815201f4079481d957e) (ReplayFast.packedGroup 6 0x2ab451c8b3303561282191c00f0b320062183c2fd153e0a94515421d8a8e0a6417e82d31efa1d8c3b3873f0656170c4fe8567046a087215fc2fd15160a9450a42b98c3604ec1508e8c851b003c1538019051a3d3c17e89eb13820a944d942a7801e0064861878305190a3e2c182bf0ef60f5c68a428d82ea24e213fc27f12ba17dc4b2427f8bf21e02129c2530f462e44742862b1e31094e2f8872117223c343188e86831f3df43b586e3031d07e60fc825304fe0e1c1c18eb084ff0e3c9044267801e27240c98a4e83e7003c0f94239801e465a11bc4e309d61e22117d0b70e71086e2e9873083ef003c51f8b2d1d02431a0ebc00f14162a0c38e8acc836b18342c09172835b240483f417d8cf605f20d5c291235106060078b66817f003c0c040bd801e02fc05e8a2c830b003c8b641818326270a0bfc107243105f6007821b121505de566800f82fa003c1a1416f89fe28342d08a0482d3237c0b48952827b1c1409e4169818202f44cd413d8d8223c2098ca8d2071048e16d8193046a0a3c1464115834e361a081c3611b56018c0b440b9a1260d8403180f080b3163c68040518196009402c80f8808b1d4c34c82e51eea057c2b380930e71004e321875f12a1003e0bb80450026020400781150d42099c23880b9212a0a2c05882e920820da4262867102de01444aa896312ba11740d54051896e1264091823500a244244d0898913261d8c3b287670c2a04f418185a107661afc367868502060a0c1f581ad0261048e4b6896b12d225cc2fe845d092e10aa08ac045001e11c48f540b18156149a028d12b0d122062007c1770162003c0098487060e011402880810c860ce43b3873f0172075c7b0896281731f5c07d80ab0f7d02c600780b1060e12dc20783390ece1cfc05c843723a62a7a05cd1d3155902c606d861b081e1c1c72d400f82ee011400780510162004c04080f9017603ec05080ab01720d0406e8f8905ca018c08a81d712aa134c4ae4115810203e407d8469241e192c3ba87fa801f0b740228013010203e405d80fb0142029c055809302fe02e424c80e1022a0d0425b80dd1ebe003c3ad86870d02057c249811308d210f208ac0bb0026020424c80cb096e08dc08a81230bfa11740fb84410f922a7a091cb0f09da2c7a08ac70d147502c602280b103ae0602058c0450026020407d80ab016203e205cc013008a020426281bd01f20a9c05d80b900a2121c2008d8881730114009808101f6131415380f9037a02c605d80450142029c049817f0026020407080b10d2e1a7434c8f290e061bfc39287f501721462070c0d314b502e619183ed017211641a987e281630b7424c868102be0f34089841e8027004c0228239002604e409184b7008a03840098115098a01448d180db07d219c42ac81850162074c4038a8a830b06d42a48ef28247004c08a8a190272011454784b723a60142070c1150026038409c804500a2004c08a817f14020ccc3b187531ebe061411740e182fe2afa009c04500260454262812305d2038427741ab808a425414587d481c301140ef80b10d4212dc2388499098a11840bb81ab08260384265896912aa1c9438882b902de25b20d5c97304fe263a091c045002611c408a849908c2048c20980e102fe05dc4b34123808a11c40bb8122831b12bc228876f0899004e08a801302ee118424c81ab0e2e2542009c461096e011424c8051031a1bac00991d3154506362308402822b0454022818d047311c409c418d822a04e40228239037a045402883ef01ae02ec50a8345031a2a142768a86868b2bb42768af4847308e408a8138847304540228051048609140bf822f893212dc1178a01156e47c43d44115808a12640bf817707be045406b8471068a1a844aa827f12b1045602283df08e208e40bb811487bf01141ef83e501ae05dc230848710260fd44c3827f12d50fd625b84990f510f961ef823902ee011408ac499048609144098115096e0fd21efc04500a2090c122823902fe16e424c83df07de02ec1f283fb161a063454943fb88c21e6c375860087cb12dc20383e507eb126423084cb0e461c9479487531ebe13d21f7c2e9061a0c6c0128135026604fc40d43e58f3613b451d43df896e126411791f109961c943a98f5f15961ea45074239898a0114153817702fe126411c847122d60d161ef8976854f1ac41538244847301140de8345047201421a2c4b702ee05fc24c897912860d144bb423982fe12648bc84b7045e08e455c84cb0e461c9479487110fea2b4c15cc119057108e60bf9179045e12dc16e8243008a161424c84af23e21ed426585f10c061c8c39287271e521c0c34c86830fea2b2c1f280bb07de024c05380a102be034c08981690576343400b83f500ea08e21fac2a30c710fbe078820900f606821f2d2550a110f365038ac909da2b0a15cc33705710d064a9899109da266a133cbbf010203ec05381df01560ba482082670b5617442e7820710d61ee2133c30b03be02cc60084570a9e099a11bc469046d09fe203849508c2038206bc5870b6209fc35880ab068239f406b80f701f60ed47b643418b0e16c413f80ab1a0505be0ef80b10616413c350827d0ace01242d6816f021e0324261819c864f12b4270426984d200fa191c49506450a0617f86a684a71164129427f848a47620ccc1990ca5)) (q (ReplayFast.packedGroup 6 0x19ec0418ef9087a0b26164813887670c3c00c83578ce20c72152c6771cb9032e2dc80cb003219c415242c987fa102427f42a58106186c0c285591e39085e8b08154819716e416440959516128406582a50129032e25080cb14f202542d185b9042e20721aac6d71ea50be62ac867b1c9d0a9617c82a4819716e406582c99e9e036c04a85a30b7215642a48e4881972e5406380cb22e204cc069873b08d6061e544809d807a03ea04acf4f0b72036c26080950b5228ac2d0861b142a1c1c1fe8efe812b02547a78a20812b3d3c4fe8f4f14560c0c04a818710422e5204ac30322d21d8c3a98bef013a3d3c51d84ab0a96025450a41879e9e282204ec09d030e3d3c30d89fd0b72036c51585470b7218542d085591e29061e04e8f4f09821e34509409d9e9e13042dc85a90c1e152c2358a1f13f612ac26b83030ce62e5405d841b1451025616b8409066e0ecc2518b550dfa0f14877809d012a15a42b68f7d0b4212ec3b187670d7e061c342842708520fac1aa83570c690b1e209801908310ade077800880cb3f240328fd284cb05cc24441f382e6121a0f7c173081902160b981f280f305cc248406b82e60d12030c69d0d361adc36281ee80af2ef423f860e803f137c8a7401d9106190c00182c6802301e403582c902ae0c2c00882291802018422b89cb0a66007401e805702710046008806b003e15640418bd4803f055c035807906160adc18f85631ad204e414f85d100ae007c23d401182ae01ac008813880af2fa40a586e8802301ac15b86490ab205640ad805700c2115c008801d058e2df401e80851825015e03c806b056e19242ac829f00ae052c3c9847b0aaa018c1328fc28c9319bc820447b8f2621ac3744057890611ec268401f80ae007a03cc30b056e0c6a035c2b706160c6c0ac815b00f201ac3ed80cd003a0b1c01e88830f2e3f4a035c29f02b2056c03c806b00220184321c883172e3c5a2c7c61b0b8e166c72f445d85d23a0a02dc1df05d2016c00c90bd2359016e321845d0d42163c02d464383be0ba42c38f11040e0ce40c886430d42121a321c2e50bf23d7c3ab86c5225e12222c7cf630b1e0ba40ef91728c7f006419c8243094a063a061c341090e030c0ec4639853a0a5c2694637803219ea230c5110a2e177a149c50905ae12ec149443d88c205d421e463183d2426a302c5ab00321814249917d0599181619c854f090e12942da4601a3c240e21efc387034e134a109c213204a0f7a136c13f04d910be21791e68bdb3b9c7688bc51d61003e00785d585b243ca2e5c0751f71141e1d18037069d0bee1c18506801f003c17d45c9801e411a00cc00f0031016e007805a8abb003c2ae4083801e020a283c00f0a0d171e0078a6c8b87003c60745b1801e3a022d6c00f1f4d16ae0078aaa8b33003c41e4595801e23122c4c00f120915f600788ec8aeb003c4da454f801e253a28fc00f147d1076007841c8a33003c58e4509801e242a27fc00f161113e6007891888c7003c2314423801e108a210c00f084113d60078b3089df003c4ff44ed801e2922270c00f1531134e0078a828997003c55944c9801e2492262c00f133d130e0078aa8897b003c56a44b9801e28ca25bc00f166d12d600789e8895b003c59244a1801e2bea24dc00f134912660078b14892f003c56c4495801e2cea249c00f16791246007898c8913003c4b84487801e2582230c00f1355117600788da8883003c563443f801e2af221ec00f15bd10de00789bc886b003c531442b801e23ea20fc00f14ed106600788e4882b003c4e14413801e27c2206c00f1275101e00789e08807003c4ed4401801e27221fdc00f13cd0fd60078b2c87e3003c59043ef801e2a821f6c00f12390fa60078a2287cb003c51b43df801e28f21e6c00f14590e1e0078a0a868b003c4cb4341801e299a19cc00f13590cae0078912835b129c233801b03590c1e093860708a10b7e7f48bd685a7021c07791a485733a8c6a18cee854f0ac43994295801e337210ec00f15c1084600791d4831f003c4a7897112c216d44d64069801e0874034801914de2cf414c8f5f0ea21d7436586e302ea1eb44d28a3704022aac0c291c880d301a410e82950f063d3c15382990422036c20782b9031e0c1a153c21106550a567a782950b320a6410882d505a61eb436e81ab155e0b7c55342959e9e08442608a4714e60a542528b610f1a1c6a034c21d05fa0ce414c82a702ea0d04233846b133a261408c8068868343644ca818f134d0a9e15383388667018c4c1430181021562146c4a90f65002e00584fc843b087414682cd001e2cf44f48f5f02ea1d444d28f2908e20fc451b42cd801e29ba146c21d051a0b5c539817512be13047a7878d13e6299453591311b910a3610e828d053227b42528175127213047a789c10f1a433c169428d851a0a9e0ba89a9132a3d7c3a88f291f9625ba146c47109820a9c80c82cd09220a64169828d1652433c54f42d3946228ec52e89fc854f11642338299054e2ca45158a9f094a433a153c4bb051a28c43838300851b0a6416985d4843b0a9c146821d001e0064199833982ea257a199c2fd08e20cae5238a71054a27ca10ec21d057e05d414c82d30eaa2652191c01701f50afe0ba89a6843b003c00c84ab08e2152c191832b057e0cac255840f060e0ff410e432b85a6) (ReplayFast.packedGroup 6 0x9e17481070416009c1024107848a1ebc0f082cb0586030c18b810701f603dc03a873b024a037423e8f58820f07841618475024a03ea061c10706860ba400c91a320820c8414f80c303b2153c277917d0a3d030e190829f0032030c09184ca81870ba418f82f506420a7c82091a30032030c19c83d9083d030e0958487094a030a095d17d0c7d030e30a85b521ea0d0406187650ece069c2d386cf0d760ab4258412389da16bc1f7410785d2468c820821109f60992069c32f001a16e428540c18c2a0c0c14882351e521b2c0d586d30cc20a0c2a781d3034902be187816d015e11f48f3409f8682064c203406f869229c201fc61509a500ee0c291c4801b01bc04f849502d600fc0de8495013e01bc0b581230472037c01f8585001a082426c80c110d6357c1508e091bfe0f04069400d84721614178800d236200ec1188207035e07848d282a10b2500ee11c858510d600ec0fd8d09034209f427184df025618641508d491c1e37fc706843b020d03061508cd2807f048c06f8191007e02d405280c1098e0f846db91e313dd064609180a501be02d433582eb239a331c3488084807f10d401f8436817f02fc27641238466048a0b5c49500de027c788812381be04a2083c615098503060bd8400817b02f42a780c10689029606f81f080df132c04f821d00de0a7c8ae861503ed01be24a809f043a132c14b80df083e08d430a812303d60ba403781df032a205c25b80a503be0c2c174846d02d6041c8ab8f970e5633942f581fc820f21ac0d1803b22e60684271855b17ca0b3c087810704822ea48d8416b88da077c18582e91f9e2e8422e8da32362187a052c1df06160ba40c882071f9e117412b91b1001a1e148a582d305be0b3c2b090de80df107c06f812305ba087417484cb0c2a0c0c11a85950a3e16c4258873d0d9a1b440e981db03ba1b0c357806f03221174102800d035e186c6f4406f85ba08d414b91b904a207340e585fb0a8a01bc0524123883e104c0c984cb0c2a186c6d180970c26339204fc493092a087c335816b0466006420c8f1109f20bac335858908560b6c04f81930246132425789110cb2159c2f8912f0d8e1adc890916b0af9087e00c85090b12157431c82f705260fb20f8c099013e100a0cac4130126026410585ad0a3104de189806881c70b8c0ca857703e102c609b830b03be0464337821f05d2015c350846b0a4e020405880a701f2438c3ed81a10bfe0ea48da820701c608a209bc1df06161a8409b81e5863a3ff209bc119005e1a8418581df0cde087c84a82e900ae3d3c07c8011019a0b3c08781e50446053c085813684471bbc1318d5b0409079606481df099a133c07d848f015615943f783b680af119c08c805703be19bc18581e5023219bc111836900ae156435080f10fee0c7603d80ef0e55088e02b81df023219bc1858467043e07941118081241e1ddc106c801016507963d8853682430484693836b1a5904861c083751a45015e1858057056a0c6c0f282c3094e04643378f4f08ce1554090812580ea09b2090c1e501f203ec0668621068e1ffc2ac813901e308342b685690b46324a02bc057094e0464337830b0d5a1a84233855508a2113c170851b0c1a3e046004057861603c4048805721fe006a02bc0f101f6046402b80f908ca00bc066816706161bbc18c84490f623d3c84f83548213395472d85bd1c6d015e07880f9019a03ec0b3810902420c2c25381190cde1ab488384810dde0c6402b90170de2113202bc61b0ef6015c225855904a503c6185831d024a033487f80f0824b0c2c08f81250fb6452a18ec30b0072488c05b80c922950466190830b09ae052c07c831d209e00d408c8bf90a66197a08cc30b063a04621abc49d07020dd46b943558a4204e21a4c5f90bfa2ce2155c46b0a4e020415b80f8854b10dc88e843480fb01f421b42958ba219c2113ce470b7a3922100c4ab003104661138db721d500d60cd8613006a03ea04dc2e1207101f620f857314e1018603e8338807f0a540bd83b903d6037c05a86390136099c2518061023212f4100803f07c236dc2348809087d080606f809b03d6099c1dc80b5198d018616d806102bd027e04b809f09f106061de87611a76108a082c34918c204120bbc17703023bdc1b58ebc83030dd41b78eac82ef3b3474f83811dbd034e22083e918461382067c5b9030101f615580190b7201f42e480db054901f61ab835502ee032c238840722d21d8c3a98bef08060244067820100fa034a1aac2ab02ee11c4200417785560ecc0bb84d306aa0d5a1d9c3571ea61d44794916909590d5e00c84928557006415584cb060616e41868357083e08d416e83f51e7e1d8c33e81d30b421fa406d851f084a1b6a155c6430b720ecc23784ad1ea60aac3a890d309d90aae2b982e31ea61d443ac8f290d6e3df415587e488df190c23784b48c8716e432286710b72036c2e48e5c8c6b154c3fe85588b4715b41ba8cac8adb08342b4838b06e632522b4c38f071a1e82106c20d1b960e441bd8ec4885310a458b41c388a2330c0e1455588ea240228ed0f90b7513fe81f8f62893b360c6be836b1aed019e8318067151111ee24e877288ef0ff42048986887b146c0e144298b46168450e442780d215ba20dc4a909fa345423f90fa87d711dc6d643c58a9a097428e8e7e8107)))) (q (q (ReplayFast.packedGroup 6 0x3c61cf80f083030e040c0405b80b609520c8c02305f5063e2578306831b03bc154417ba06e00620bbd0d9003105be28885068217042c909416980060ca209ed0932456049208ec13d02d1043e1bf8094820b3c9c1738127053e0aec10b40e18cf219d42dc80e081e3119c7ea40339f9a3f6c79984450c120d340198f448197409411390250b7e170472840bd818235a42ee40998c36094a02cc17515a5002605e80090032430c04085590402424c08782f100b2041404a80990a8e036c4668e49081210a205ec0090032430c04085590402424c08782f100b2041404a807500f6026406580b102d6005430d8177054601a408e84f102de052c0a0826f23ce02f40bd80f108fa194426a40f19a060b4c0b180f082f711dc12e8b7482df02042ac809500ea15541368175078905ae00b87db01ed057e2a380948133002402c810f01321cbc00c90c301020254849855902d5026600c820102be043c004805905e219742c5879f2186020404a90930ab202620afc01908d6057c00c82f10402043c00480590cba162c3cf90c3012a424c0b5c61b027605da0afc0190012430c089411f802e1e3a087c0590012080400c82f10f1a0204233807b00ea11f426b810f031a0c1c22786030ca2068408f880a80b3002400c8b9d09fe016209cc08f01ed048e1d1855881ab18d4092400981aa080400481251006006486181230a62154a091c00901aa006486183a90245035607c80090032430c23585030ab20302004c0090272111c06a4009801203e2095c0190cda0c8206ac0fb04020bc405584f68013035400480fa81ab03ec100812b1ec60bc427b80a70272006407c85550386035408f87da81ab03e409582f102723d8c0538201003215540e1865d0b1613dc0509019009e430c06e8063019e049c034816f01b60a2c83980d482730804178865d0ace012432c8f630032133407d80a109ee110c0ce412b84020bc4095844721e213dc07d412b84020bc407d80ab09ee181c15080190cda135a092c1f907620252091c0950ab207e2090c4090129044e1d28558821f412c21e834c804f0064013410b840212ac013406b80d6147a083c5b9001a205405640f182423494694836f1a65033e1d780f101290336230834e81830eac2908094804f19140068027019e0d0a05cc337012b02540608aba812b04e405c84a10a7e025205cc1390942402c06680b881c3191400640cd819a19b425040cd819a19bc25040cd82720256068809515f9030638c80cd0272130404a80c1206e2bf2066c0cd00320302066c17b0655030e29c8dea81832bfc16c84a1062604a417e829d02723d3c50a83150dba3ca46e48aee817b0d5c6c18d7506de35e204cc0991622234a05cc4d709820c3468b40b38bb2125204cc35311a60db45804079803219d2035cf5f0ea23ca42778fcb0799016e00e81ee808b0ba48c882790a1a083200ec0c3003a0cba015c01d068600ac0f980c305ba05cc02284950cd60ce413280478182461a022c01d068605cc01581f305ba0a6c2a480450422077c02d826500f208d42088bb50132205c19c84c504fa159c0608f3c808b00741a18265041e00741a181a7017a01ac20285a5043100ae00e80278d420d0c889821104ca02f420b806a803b0ba400e829f1e4e0aec17a802700ea011c2dc800d00560a9c050880f04de06142f891af214500ae0138075003a3c9c15d829f05d200ac050820304d500ae06180470ba6007479382bd004e020417490bd0f3a444c30d8185017200a60bb8138804f00640618671003a0a7c3509113004e00ac0e44027803a3c9c2dc800d094a444c350829f0186150c2e982a701f202840048a5b08b20534089802709de00a41f74027894a0a5c0134029808a199a013c6150c7601143a2401d81860ba400e8f69201e0af40138029008e086c6af81c8808f006433880c2805703ec07c80a11f1100a600c80c30ce200747b482bd05d2081c013900f0186174c07c88790391009e00e8f69061a0af4174900f0032030c03a807b010206bc11780ab05a6009c103802904360f52014c63107a9009e32691930342041c81584950592084a00ec019018619c4061831705d2091401381df043600a400e8205040e029c2c087891f8200ac0178551075500ae0618317004e077c1748029003a081405382070b021e247e08019046e06d42e78f872102159c02483cf043611c42dc800d094a0a2c06f86ef059e042c0a7845901c212fc087802b008e31b46268c7718d6315412783e30681011e0e38d971b2a368c6ae8d39071e0084023402b9ade3e947268c711a96366c712802b06ee011a014c1df03c90076014802701860c5c00e89cd0052077c17490091802004426f82cf0332068200ec02703be11c42dc800d094a030c18b828b05d22c2c059801d019a1674167832302161bbc0a7845901c212fc087c3090cca1d8c3a98f91059903861a28487091212ec2fc90be804f009c12280e1027e0b4c012860481c3009c05080a7012616e40068245094a030c00c82e5062e0ba407c887901c2041c09185670b0207fc0248f750ea21d6c794868702be044c0a7812508d20614017879d059e043c2f3845508e62dec0b6818e8247009c05381070142030c18b82e9040e0b0c07c88790032048c092c59b0b8e1a7a091c3250c09041e1018b9709b9) (q (ReplayFast.packedGroup 6 0x12c0118d9b0a46365c23480b3029234e40768021068601cc07c868b1fde080c1f18d9f0ac6437a059cd971b363644314862f1b4a368c6d0874920b6079c05940918122008c6cd8c55033a365a048c0231b36365c0f781cd1b26365481f903b042a3682011c15b1b2a008c62a83a50122365c0d58d9308ce05ba048c02318aa05ac048811282d7008c62a83a502b636546cb81ab1b2640fc6d090511a723644138824d0599008e6cb815b1b2a074c235816b02b636540e9839f1b26008c025806d092a03b41a180f902da01cc346868b1f423fbc10183f707c608346658d9e82d7056c6ca81d3073e364c076816a82db14942958d9f0ac6361a0b5c5b9032205ac6ce8525048d05ae2dc81d3032236742e68d9f07c6083c8028b4282b70e641b18c551b2e07c48318d928007000c1a74033855600ca0a2c14b028210ba09fd0930a0603e208bccb31dea074c76e41078e16241c0bc86c882033b1c0da8ea680c30064030800c81e700a4040800f02960402014c1950052052c007861b212602442ac829f028a04fc8b8810101e6135c336810714e2269c556917d167d041e71781cb03f217a476f4083810638ba080c32f09ad03ce7868d57093e05746c280ef19ed0246014800f02960f4201fc03701260d2a014c1290122003c0a58145010201ec0148137007e15548498093084e13942cd80e381c603cc75581b51dd903ce0e581ab1d69038e76b8e9d021e3b2a049c4a70a01016e0e681bd1d5500fe0bb800907c215645268adb1f1e271a014c081029604fc007909300b601d403d8091007e051426b855523ce03cc27280290ab2174c0bb809301c605d430d82a315ba1e5456240e382ea271a03bc0770cae072c5894093802e1de47a5402982ea186c151802880b7003c0a5855500f60204048803f001e04fc0a5814523ce1cec26b80f3018e186c02d8559032a127c786405b81e6031c272909307d6016c39b909d0ba6024c073898a812703bc1158d1b1299016e06384e50bda016c04980e31d2e07bc76140e3837a073415c405b81c6016a079c4a723e9038e3ed817080b713940ad8bc9062203dc046825900b5031e0f9899c812300fc094800f0296441c241848108fa01d403d8081095204fc0a280c70e76059c04880d708a203dc04680e281d71d447948acb1b922822071c2a10622096c13082ce81af14746dd40c7a3ce0a82057c4d7220e11f42548dbb0b76194422890f8814b386471281b51c75025e70b81db1c2502160758180807f04fc0078145029604a4260816d0576359c03d82c10aaa0442007c14b007e0d0c0408019001e0a7c042859b0b8e39040f984f4810b00fc1a1800f053e007403d8081029605140428453014a02bc04b874320fe10b43d282c10f9616ac25a82cd09360cf41f240af8102424a052c1450296114c03a807b010206bc0d98fc90616137c2eb834d01e61cea04bc3e10e8e06541f08e2503961b62042c03f0686003c14f801d07c2006403a808102960b8404d8fc91f861d1c36c81990107072c712405b8e8e1b640cc810f1c31003e150803f0686016c00c807500f6020409f814b028a0bb4007811f11ea317c84985b30105003e0a5813f007e0d0c0408019001e23d469e9093010719d430d81851dca3c4c0da8ec0801f00fc1a18081032a00fc1a1801900b6020400780d705f1003e01f834300f601d400c805b05da1cec0b581bf002e082c040849701ee031c00785590105003e2b385b9001a1294145800e80b700fc1a1805b102a006409f828b0542125c17e8085081a0ce416a847b062a131436f88f50ea61cec88e8091092102160ba849680b700fc1a18081051601b45e4805b09a610041c383df032a073c35486b905021f4c05d859d003219d4196405b827e00fc1a1808100ea0a84145806d05fa025c042805a812f00642ba851f08f6129425c85d511ea159c2bc832707d1021600c81a705fa3eec33d85b9001a0b6418a86e10d5e06540e7405b848600642cc84cb082a13bc16c847b03aa065418a83ad09861b7436f86e109c223d47ce87530d5e059c0718f471eea07440e785f303da15ac0d486d30202331201fc06d01be1c6408b8085007e016c5e4838707be025c13383e10229025e01386751f75016e04280df0e32016c04b810704a9025e013817c80b70214150403f810a037c38c805b007e075a02dc1eb010a0a840ef813f202602bc02d4085853e00741f080df010a025c018902d09b5025e00e83e1198e03ac0e080a4810b037c14f801d0686065c04b8085003a04fc012861b030a06320cbc01d0969045e38c8343028a0a2c03684d3003a0a7c20a80bf07c213b410b84950a923e3c0e887370ab2476c3558d8707460e746cb81171f3a364c6ca8097032e2e9210bc343003a105409f8265012e041c323861b030a333a0c6c18d19c9084e1b4841c84230da4231420f86d21082106c3690675081e1b4835c84070da41ad420186d20d6204ac389012907fe1c2809480e301c404a41fd881602520fdc3ff012907e61fe809483ef0fcc04a41f388be02520f8c383012907be1c0809483cb0e3404a41e186fa02520eec37b0129076e1bc809483a70ddc04a41cd86ea02520e5c3730129070e1b88094837b0dbc04a41b586da02520d5c36b012906961c88094833b0e3c04a4199871602520cac54d0129) (ReplayFast.packedGroup 6 0x74012800d092a006401a84ed083e01f47a987590e7e152414b85c51c8e381c2ce801f226a003c07c8c010442437a01ac03b003a009400686b50929009e01d80910032009c00e8025001a125401a8415086e069c2a4820d1bc2392c17081b0806b024400c8027003a003424a8025006a003c02386b5083d00960488343004a1cdc8c080f8804b0094006809106020d0a023c00d092a02441a1905d014900d6006809100320c12012c00d092a02441a18019006a43ac010802501f61dc40558079008e06e46f185bd052a3792023c079008e31ca03cc00d012200648a84047812200348758495003216f414a8c74804b011c0068091068600d48758637004201e40dc80251bc501e6023800d01220d0c31b802518e5011e0068091003200ae0f48ccc804b00340128091003200ac2e14035801a02441a180190a26154c297803501f62ff402386710311011e04883430286007403c80c30b5500d60488019001a144c2a983430ab2011c0f480351b6e32f42e1807f1cae0a7c31b4035801a144c2a9809100320d0c02381e9092a007431b8499006a15c472b4035803a00d2023c0fb01562ff2006c115061200ec02385b9001a0b940488343030a089400e86a1020a44e43a8909907f612e4261818b07e1041679382bb053e0b9c093810504de0abc2f8812d02823d1c07c8751017643f208ac03b008e0b9c2dc800d004a04547a385f102c2081a08ac025091204543a840478b720034172803b004a07542448047090d07562dc800d059a3d7c3a88f2921ea16aa0b0c29f21b504567948fcb068903862db85da817f177c2ee80f901f60ccc10080cf179a11a4832409f83963802030cd8b177d01467018e050332381a01ac0910032009419c817515b9009610e8185004a159c048834302c2018410a8f74804b02440708019004a00d42c74025804a02fc0ec80e101220d0c40a801905fe009a01ac21f01c200ec1868091068601440b08061102a0064145831b0566009c68683270421009601d812d004a02ec048834301c2087c01a8217017e087425a811503aa185c04f40bf81220d0c070821f006a02fa0ecc0910686038410f803503b202fe05f802083b3084c0ec421f803a00ea109c21d0d9e1d94109421d81c202441a188150032009a0ecc0e101220d0c40a8287050a069c0ec40e1a22600ee070803a81bf47ec04ec0370139024606f809083fb07f41a1421b9b2e06640878dbc81cf195c07389d8817b05b468880bc843323dc13f85f70b1905b60e0816c83b313bc11a81d8842f205421242158ea23ca41094211894a084c3b187530421084e6e484ac84233e4415242078bee2672101c203040d04061088101021e072c74d42119dd23acc0d58ed2841f083c1088ed903563bc2108c1ef037a3b1a107ceb91d36073475341fd8bea07f458b41ed83da32920e1c1c31c2905b60b68eae841b17e41634207840e3a9a0f6c1ed1d51070e63681c31c41081e76381c31945080e10181ab03a63222101ce9b03e2325a100c5dd066603020ffc46b0abe0ea20fcc2b505623ff20f6c1c303e23b220f5ccaf03a63b4a0f3c1751eea2b720ebc6bd134d07465408acb12f6271c0c58a08839f15bc2cd81ba838307040d581d3191d070664e81f11d4101ae0358ecb194e070c75541bf9de207c465841a983de025465141978ca237120cacb17165e15e44f14191a2b209c48f08556807f139400d803e80d701ac74e81d3191501ae0f8806a824307e40908ac0831b14c413a41819a86139407d417d9ede3ce200cc019068505c673b8e67037a39b20b6ccab03863b3a005c5870cde002a052c1d50e25025e0528097037a07fc711416b856241c20adc2491aa903b627991fa81a7012c76640b38166034c69981cb1a59034e0cc81db1a5102ce6988d2b039a34d2009c173002502b68f08252810b3dfc1a74073991a06ac64d406d9d5a3b340e18ca880d732640d58ca680ab425c060404b8096076c0da8ebc80973c340de8eb6804f01ac0ec4023804607940ee8e20804731ac0e58c6c804300846cd8da50046009c6ca8531065e421407c40278046009c62a4021804600846cc85430095008e04280230746366c01080731b31008e0108d99010a008c1ce80731b35008e6c98d97010a00846cc8d95074e02cc02a8d9f07c6080437a8fa10046368431185051b4636942f78d9c804736540108085074e02cc6cb80551b3e0f8c10086f90e2a01b428780850042366431582111b46369421985e320ea182c334802280ab36540108085074e02cc6c98d971b3209e46ce80ad1b42188c2828da30dce422c7f78d8700aa081a056c021010a02b41d340b38a5214ac6d1908b1b0d02b683b8da481230d0c05680d2810b00846cc80851b2a072c6cb408586ca00846cc85310a76366c3138da280e718cc036c0f31b21012e313862d1b46368484390de804f00846cc81dd0c36009a011c5e300463ea2013c0271b26368c0108d990c4e366c6cb874f0df21c5410884330c46368428786f70e1e369419780df0a4e00f41a890770772367c1f18212804f0d4c03680210fc5008e0138610804302442358091004236541cd80230063115c86f40218042364c6cb802306a60304000804b198e00c4077814b1b2218e400e902c8097008c6cd8085004615246cd402181220e8462a83931b2a))) (q (q (ReplayFast.packedGroup 6 0x1cec3d58137011e0b1489f40498362159c024818903aa030c28a860b00ca179202dc05b010607bc0d58edc81073a740e68eba80ff385470c81cd1c2501de09f80c080af015c019405b9dea016c765405783623182028ce15037a3882025cecd1dee06f47564047865e00cc0238051009603040a3805680cb022c09c88fe80af011c02880330096030402b859702a2194403d814b228209c409b807f0389015e0048673008e014402580c100f202c42e582e9001236fc0238033009603040d8814b1ed20aec625919307a90146117832e8067015c2ac803300a1015e01985d300a304f404b40339f9a145c83285e100a200cc02b81510632060c2cb40578bc200cc63081a7042609040cb40338ba600ca028cdc30bc20552019c033019d012e04e904a808f174c2ac403f8ba63e12019c3c90279009e7a291e0804b05cc4cc401b8496056a00ac1fb0685003603a808106c2003400a859d00360094023840e804b009404080f3001a0adc03a8361003602cc00a859d004e00cc01f80478bb2419404b403f809607141f38ace80671e9c8074027802a1674079800d056e08ac013807b0342137c0324027804a0204006807501220d8400d80150b3a11cc04b80f3010201ec03a90650066176406580ab014613c4407916105ce2b6a012c051003700542ce80f3001a0adc0488185010201ec03a820d00361d0c8fd8511072e02ac0518167035a000439b812f045615642ab817705c2482c168802503a2009c7024025804a009c15181b71bd1009e0c2817504b900961b0809f1c05006e040807506c2095400d81cb021e384a00dce21036a385200ac121002a020484e807506c238fc0238e32802b01d40408361003603cc0908075002a06240048f7f1b4e009200ac0f3001a0adc0908075002a036c01f8672802b0244040801500f6061403a836102420584041834f0ab603cc2d98252802b03cc006809108e611f403a8015014209a4012c1b307a90056040807501220d8409085cf02c203cc006818508fe11f403d80ad049206cc1cb83d4801b048403a808101220d8403d80f7001a02340648015004e05dc012807700ae006a03bc12108fa174c68a874101260894093809a804b05840c28483090211f482485cf1a2a024c093802502fe08241794057804e16742ec856700ae03dc00680c90242009c0b0817702ea03ac0f340578122048407b800d0192009c0b08051030a18f44bc4051810203cc14e8050804f03dc00680c900ea02041b080db0602103c00dc01b004e3bac0ed8ec8804f06640e68ed480373c2476d81cb1de5005607b800d0192024400d80db010201ec06b8181002a01d41b0818501e615640b580570256009c03b85971b4e032c080855b162e04ec0ca81f701a501de079808100f6035c2ac81210e721c2404c4027804e0ba408f40278b2e032c03b89ea8037020403d80d70302048403a809106c206140b0808302ee04840b0808100f6035c0c080f7001a023403a809106c206142e9860101c6109c7a58cbd00ae039a006c0f7024201d4040809106c2061423e80f300f60374013816102ee02bc2e98d15001a006c30080e3084e203c681819122b2369a057c0f30c36390a056c00d0036020e0b58057818e07cc02c4027812201d40c280f701ba020403d802701ae015c057404b82be020c71d401b8036024a013c0750102024423e800d0096061407b80dd01e601ec013915d09e2203c109800905de454a013c0f3010204dc013807f042600241f085590389009e03a808106c203cc106812b016205ac2cb83e10436009c065404b812201d40c280f701ba02041b080f300f602b4106812b00ae1a8430d813b00de166c06b818100963b8a057c01b015e084a056c091030a0afc56d40918102024412b8105014a08dc07982750a7602b212bc363012108be03c8274812302441178081046e060412ace231c5a06ac70b416b82d63a8c74b81cd1d6105ae0b58ec3037a3b9a0b5c1ab03de3b42048c22f010202440e581b5046e060470a403fa01e06cc0b5400d807e00320ffc1ff0019041e083800c84a3116c006409381260032126c90f0019002e005800c806700cc00640f181e20032057c0af00190926483800c81af035c00640b18162003202bc0570019091e155800c82330464006424588360032120c555001908e6320800c846f1e3400641ad835a003211ac28d001908ce2d4800c8463139c006422fa20e0032114c5bb0019089e2a5800c844b1234006422389fa0032110d1710019013e027800c843f1ab4006421d972a003210bcfe7001908564e9800c842740c400642119ace0032106d09f0019081e805800c8403406400641e98c1e00320ecc6c900190756266800c8363119c00641a7894e00320c5c46b00190626334800c830b130400641618cde00320a8c66d0019048626b800c822b1354006410589a20032061c4cf00190296255800c812b12a40064091801a441c040878d0122043c71040918302384a03fc121162e07dc567407d82a203cc0a740798a6a00240f44047839638a201dc28921f100d61859009056a052c18d40278ac60cc2012c00d094e14f200ec01d004a32a40f78cb4804b02540f88ef6803b3af4646819d1d5900660e681e11951003e1e3800d801a024400c803b245a00ec00e84b50076009c18580910686) (ReplayFast.packedGroup 6 0x71c717401b8036353a010d1851dde0a7c013401185d20c8418f82bd224a1cc4079850d0242062c0788d0f02d9002e00280b101f203dc005851302f2004409083a50226155c27480e080230584180400b800a03e407b80ab01e60ba4103831b16e6143403f400580f2004406c800b000a021c7c480ef01ba018c0108047011d01e600880d9001600140438a5b1f1203bc06e8063004202ac26f852d00f202142ac818b029e03540938350810b05842ed4079815601e4023c29f040d008605582e9172e0234010873100f2011c01687708043023429784df09d60ba40428009057a0224118860d0ab2062c0498021081e396a010c13b0ee216f463a80211bc9024e72a8091a3f2188c34f408d8156023415e8231011f15642a9818b20d10236046800905d21cc42868591008e062c2ab408d85d2078c398857b19990216296878a8023002c17480b1061600440ef822d010a09e48c8408583be0c2c8ae82790f6d002e174800b0162077c7aa82050efe2e5a005c2e901b21a3c3be80fb011e0234105800b00fe011c0a5820680ff01e42a9400b8016048c11a407780ee01fc736819d1cdd01fe0f081d31ced007691590b300390176837805c80ef31f463d81cd18fd017e02f817080cb02140e140498092019403f405f80be06ac0f78e6e807f09bc13882ed1b5100b60c581b1005a00fc03b80df0122081c837809305460a746ff409381be3872048c18b0ab201de01f81b1031601dc03a80911a7a3fdc26f8fd307a902460c5802d027e01fa03bc18b00ee062c0d8803f01f2024426f8bf90391024604e834e80bf39a40e68e64808306c40c5809d21f216cc69e814704e204dc0398ada807f01040d8818b007e06040a5805e8083062c0a581b1007e0604020808b81f2030405f8d6900661762020c1b10296022a01fc14b01f603e40d8818b015602a401f829f033601041e991fb07ae0d3c10a807309be2fe4041806f0375020e0b080cc808300fc0a5861b01f200b40c5804100af058405e40418ab2007409d815f1c3100fe0d8818b008234f401f4041829603ec0c5804120ca015c02fc55900ed015e020818b029603ec8328057031a174c0e040578296062c03b4041829603ec05480f90362062c01f91fb0106000c09b8041017e17640c48563039d010609b8ada8007062c0a580fb015206c41a783d723f605240a182730ab608e40018019054605d424f40198032393201fc14b031604fc042402d83160cd409f802d02960212016c335005a00fc1ed80a901461954680818b027e02140a3814101de1cec08891e705660aec0cd8137063600044e38193149900fe0c5813f03de06ac712803f031606ac09f8335010a05046b6818b029608340a381b100ae143c8ac804114861b9454a82990bfa39c2020c7370ab6010202bc18b0296155c34a8533152e0106020827b04ee37c2020cb6b1bd900fe0c581b1005a04fc0d583bb077a02e40208ced028203bc6bf82111a5e058c4ce402d831604fc04980fb01220ee40c581f103560cd404b806b007e313c016833f08761bb434980570286314c07f811b0486093c0d18c5680af313c07c80fb0772053463d805f0f2203f40b3403f8316024c19a809700d607c40d5814918f60cd4060850d013200fc312805681330cd40e040978126062c19a80c1012203ec05581b10fce0702049c18b027e024c2ac806583de0192049c091028e062c09f807b029607bc0d585830afe161c10391411c4a06c40c586010d2a0644034842705463b8a048c18b0066024409f81ef03563b82048c18b006606ac0c68e2a8117062c07c8d110316037c042c085035607c4635408598d2074c7094083808217040658c7103a6425c7124073831601cc04580cb01f235a4060818b0116032c2dc809d010901ce04180730316022c10790910195022e2dc818b0ab101ce039808382de032c0c58037069e16e47bf4073831601cc06580830b8238640d590911c49020e0c580730196424402440738b721562032c1ab1c4900860dc80208083020c032820301223f5404a91fb007a34540398041022901ce039806501163b1c0ee8ee8811701cc03281e503d501060418065040602447ea809523f600f41ee848b008201cc5ec808b0126074c67680e90685024e679815d1aa50246048807303a607740d88ee8812301cc0328ec703ca06c40f5408b83aa037c07d809d08860f2c3a0407380ca080c0418c971946072c0f5905116b62f640458cbb03aa01cc01e80ec811701941018083192e328c0e580f103d5020e0328083192e328c0e68cb08107020c0ce81d31db1020e77881e11d8d01ce624815d18a101969158065035206fa032c0652456391a032c065191201cc6578199194501ce001844700e632e2032c065033a0694774819d0006111c77d8073a1664932001c36100060d7a036c1b1042e0d84001c4df000501960ce8ea68033006464d819d1d990176036805780e607c40e98e9e809301447174023801a008a023c1610241008e09f802318de388c0e98e2c804704fc0114033865e04fc01981b1008e015c2e781890ba60584060814b028e01ec024805b00ca15bc1388b4f04de186c11e805c80cb186c0a3814b0362173c0c485d303aa030c032813700bb01ec03a827123da2d3c02e8c4b0a820aec3a685d70cb5019603a80f5047e)) (q (ReplayFast.packedGroup 6 0x34011806101f2005c29380050002000c03e8039001607d4407825f00c60ea42cf8bcd0eda084a001c0070046003407c812d024202ec00b828b0002003c001865120ea41dc0528227020a12cc00882fd05ae0c5417e86dd0d463ca40b281d6802300140008adb05460422007c007001a03e401185270016003c0858bcd03fd003e00380050002084a005c007002e00141504007801e0014003802d0251001e0c5800b027e001a005c18b0362002c0608d3d004e365a005c0050002001c00680810296156409f80410091001e09480058016001c002818b036200040098221043a0c3409a81330282006c061802f002a07f406d911b0a060d2c0084015830a055c614848f021a10c4271855922360d3c0604013800a062c0008559003a007c00c800b000e000400a80db00263bcc3148e78803b007400c800b000e00140c581b100021cb42ac855b1f5200540098ef31cf218bc77e401f8016001c000801501b6004c77f401d82a2006e19080198c360014000818b0052002c00c8343027601c42fa8c6c803300140c580010ab200a400e80188023103c0f6400b800a00b40c580010ab2186c71b813b02be38ba003c30b043e001c008830b000a062c000800b0c360d0c00a85f50442040c09d8141003100560008005031600541a185f500490046002800f831600da005c0050362002c350859a801700140c580010ab2186c7eb4007801e00140c581b1000200b408c86a10f9602c401781d502b2001c3ff800b00e600ec00f85591f7a030401a8051028e03bc678400b8b36186c005400f800a062c0d8800101a200b408c86a10066166c30d8073001704ec0378f028007000400591850a1e000c3054005800a0034079801a800b0014010800f002221ac86f4021800a115c0674011853e00fa007c0050249002e271915e800b015402b812102a200042ac802100b23fcc40080111e4e002c00780d510d6001429383d30122014a002cf270002156406a886b02d208cc0c2855309d6200409081510042001400f8229205a0134025400580020114002804a80170164000855900aa04840a8802b0016069c2cf80d5013a00f40218209009d002e09080010ab201640088f27100204140c280d510d6016c02385270016027405b40478002011c3b8405b80c20cba008c31700210166000805520d5015e29780010c39015629880550e6a054a02ac03700ce00dc1ca800100f200841128531053e01f48ef836680a70424037869e809f0d0c05a8fea80972d1c34f8219023900fe8ae829f002e444c0008013053e005c88980d90002036c01f8d1d01ca38ca01fc29f002e0d0a009c0130785006e19783208007000c00d829f03620044090401b83620004090804b0ce5000e00d81270362013c01f80f30005013e0d8804b8482063a01fc1270362055414f803f000219ca01fc1b100461c7c06840378002156200dc1b1024e09041264017848e008a008c247065d000600082510252091c00b822700220a8200bc00104a204a40c5824102ee005c00d805902ea2b7415184792131006e00082510252062c0bb8241001a2efc00b82470542149c05d8061034e07a40628621024e120424184b3014e01f4228812d1ad61bcc12d8bab1ea2159c17a81650d4a1d4c0f340178252091c150828b031626a424f897b094a0bf45b4899d034e07a409384b308a2442c2f8817c8023149c0c5800d00c219fc0c380528007008c0aa8037183d00060008023065e0482000c001000601fc0684003800204a400180170316058400d80550bb9000e00b8001031606c4078922b00060584103829f0262013c00880b51fd623dc035401b8002062c0d8874b01a1005e0a58207000704a4000c02d1c72062c0d880570302000c0a58147005a062402580ef002e166c01f864d00b6000400d8a7300ba1c6c73d405d8c4a38d202dd06f1c6d005e001804b00ae062c0c481b10302052c03a814700b6005c01fc13f0091005e138803f1b5208ec00b405b831606c402d404b80ae062c019818903620604001814b040e01ec0a3802d00ba012c02dd1e10c020d94024404b84e21fac7a5819f197a156c09f805f0096189402d405d836200b42cd84271aaa057467a40578006052c103807b00ea051c0a0802d031606c41df805d0312015c21c8d9700ca166c034801b1499019603d81470282052c0c581b104e216cc0ec8485076a479c39d4057828e062c03d80750282052c0d880ef0146059c02b84f123ce0514242810703f206bc0c883d480af00b40d8805680bb00b40c581b10446091423e828f02ce479c02bc61b0b3601a421382a31e05000e0c581b100ae000c0c4828f02f5000e0c5813f01f6015c054818b0362017406f834f0ab6000c00c405d8316015c060800300b9015e0c581b10302022c0c5818d00c9000e0c5813f005a06c4042800300d63b2c65380df03c2045a001c1b1031604fc07c80fb0152015c0168625084e070c69e80df000601da02bc08300ad00760c5806d003902160c581b100fe166c8f0835f010a0a7c30080c107ae03ec0944085836201fc8f0818b06be021407d83d700c90216103812880ff062c0d8809503120a3c08a407982a20482023c1fd0316011c10080a501a1011e0238343162e10140b98986808f011c03c8025068501e62088342808f0fe41a1402798da) (ReplayFast.packedGroup 1 0x140948007000a0004109800700060034067812500121c2c0184003800e00340118061048203e429380050002000c0d380c5042600243104003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26680 : (runProg 6 (evenMask 217) (s26680,get4 s26680 0) p26680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h43 h60 h63 h64 h76 h78 h80 h84 h88 h91 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26680 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4386,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,Z5532,Z1139,Z1139⟩,⟨Z2038,Z6542,Z2038,Z2038⟩,⟨Z2979,(R (R Z7634 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z185 76),Z4584,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1380,(R (R (R Z5657 u43 43) u91 91) u107 107),Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z6834,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z7715,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4841 u91 91) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1565 29),Z5779,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z7039,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3677,(R (R Z7814 u64 64) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u16 Z797 16),Z5266,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1830,Z6156,Z1830,Z1830⟩,⟨Z2773,(R Z7370 u104 104),Z2773,Z2773⟩,Z4015⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4438 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,(R (R Z5553 u43 43) u107 107),Z1186,Z1186⟩,⟨Z2055,(R Z6604 u104 104),Z2055,Z2055⟩,⟨(R u60 Z3054 60),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z276,(R Z4630 u103 103),Z276,Z276⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R Z5682 u91 91) u103 103),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u45 Z2337 45),(R Z6857 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,(R Z7740 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z495,(R Z4881 u103 103),Z495,Z495⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5818 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2575,Z2575⟩,⟨Z3756,(R Z7852 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R Z933 u84 84),Z5294,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1859,(R (R Z6354 u24 24) u88 88),Z1859,Z1859⟩,⟨(R u63 Z2795 63),(R (R Z7509 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4498 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u91 91),(R Z5588 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2162,Z6694,Z2162,Z2162⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7670 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z310,(R (R Z4687 u43 43) u107 107),Z310,Z310⟩,⟨(R u93 Z1492 93),(R Z5717 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R (R Z6905 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3563,(R Z7768 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z600 76),(R Z5223 u91 91),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1749,Z5864,Z1749,Z1749⟩,⟨Z2626,Z7209,Z2626,Z2626⟩,Z3830⟩,⟨⟨(R u20 Z999 20),(R (R (R Z5448 u43 43) u91 91) u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1943,(R (R Z6450 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2852,Z7533,Z2852,Z2852⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4538,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1346,(R (R Z5619 u43 43) u107 107),Z1346,Z1346⟩,⟨(R u60 Z2259 60),Z6811,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z355 16),Z4803,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5745,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2507 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,(R Z7786 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨(R (R Z1813 u103 103) u107 107),Z6024,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2713 113),Z7310,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩,⟨⟨(R u93 Z1076 93),(R Z5483 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),(R (R Z6482 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4395,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),(R (R Z5536 u43 43) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,Z6556,Z2042,Z2042⟩,⟨Z2992,(R (R Z7638 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z226 65),Z4595,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1385,(R Z5665 u91 91),Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z6843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z7722 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4853 u43 43) u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5791 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),Z7084,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3688,Z7819,Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5278,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R (R Z6188 u24 24) u88 88),Z1834,Z1834⟩,⟨Z2777,Z7494,Z2777,Z2777⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),(R Z5559 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2090 45),(R Z6614 u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3061 60),(R (R Z7656 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z286,(R Z4636 u103 103),Z286,Z286⟩,⟨(R u29 Z1473 29),(R Z5688 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R Z6861 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3508,(R Z7744 u104 104),Z3508,Z3508⟩⟩,⟨⟨Z505,(R (R Z4889 u43 43) u107 107),Z505,Z505⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5826 u43 43) u103 103) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7137 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3761⟩,⟨⟨(R u20 Z943 20),(R (R Z5301 u43 43) u107 107),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1866 u104 104),Z6378,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2817,Z7513,Z2817,Z2817⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4516,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,(R Z5593 u91 91),Z1321,Z1321⟩,⟨Z2177,Z6726,Z2177,Z2177⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7674 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z329,Z4714,Z329,Z329⟩,⟨(R u93 Z1496 93),(R Z5725 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2453 16),Z6949,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3570,(R Z7772 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z607 76),(R Z5227 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1759,(R (R Z5984 u24 24) u88 88),Z1759,Z1759⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z7227 u24 24) u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3861⟩,⟨⟨(R u20 Z1009 20),Z5459,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1956,(R (R Z6458 u24 24) u88 88),Z1956,Z1956⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7538 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4556,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R Z5628 u103 103),Z1353,Z1353⟩,⟨(R u76 Z2283 76),(R (R Z6819 u24 24) u88 88),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3304,Z7691,Z3304,Z3304⟩⟩,⟨⟨Z366,(R Z4818 u103 103),Z366,Z366⟩,⟨(R u93 Z1528 93),Z5756,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6988,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R Z7798 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z771 u80 80),(R Z5249 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨Z2737,Z7317,Z2737,Z2737⟩,Z3885⟩,⟨⟨Z1091,(R (R Z5494 u43 43) u107 107),Z1091,Z1091⟩,⟨Z1996,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R Z5543 u103 103),Z1161,Z1161⟩,⟨Z2046,(R Z6572 u104 104),Z2046,Z2046⟩,⟨(R Z2996 u124 124),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z244,Z4607,Z244,Z244⟩,⟨(R u60 Z1417 60),(R Z5670 u91 91),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,(R Z6848 u104 104),Z2329,Z2329⟩,⟨Z3382,(R Z7731 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z455,(R (R Z4862 u43 43) u107 107),Z455,Z455⟩,⟨(R (R Z1604 u91 91) u127 127),Z5797,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3708,Z7830,Z3708,Z3708⟩⟩,⟨⟨Z883,Z5283,Z883,Z883⟩,⟨Z1838,(R (R Z6246 u24 24) u88 88),Z1838,Z1838⟩,⟨Z2781,(R (R Z7501 u24 24) u88 88),Z2781,Z2781⟩,(R (R Z4028 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R (R Z5566 u43 43) u107 107),Z1200,Z1200⟩,⟨(R Z2133 u107 107),Z6632,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u60 Z3068 60),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4652 u43 43) u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1484 93),(R Z5698 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6869,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3527,Z7748,Z3527,Z3527⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),(R Z5210 u91 91),(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5838 u43 43) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7145 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5421,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1870 u104 104),Z6414,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2836 u103 103),Z7518,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4523 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,Z5606,Z1328,Z1328⟩,⟨Z2185,Z6759,Z2185,Z2185⟩,⟨Z3195,(R (R Z7678 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z340,Z4771,Z340,Z340⟩,⟨Z1500,(R Z5730 u103 103),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6959 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3577,Z7776,Z3577,Z3577⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5231,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1763,Z5996,Z1763,Z1763⟩,⟨(R Z2675 u124 124),(R Z7266 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3873⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R (R Z5467 u43 43) u107 107),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1968,(R (R Z6466 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2871,Z7555,Z2871,Z2871⟩,Z4239⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4564,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1357,(R (R Z5639 u43 43) u107 107),Z1357,Z1357⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6823 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7702,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4824,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1535 93),(R Z5763 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z7010 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R Z7803 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z776,(R Z5253 u91 91),Z776,Z776⟩,⟨Z1822,Z6118,Z1822,Z1822⟩,⟨Z2748,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2748,Z2748⟩,Z3992⟩,⟨⟨(R Z1117 u24 24),Z5501,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2003,Z6508,Z2003,Z2003⟩,⟨Z2946,Z7603,Z2946,Z2946⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4422 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1171 u24 24),Z5547,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2050,Z6580,Z2050,Z2050⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7646 u24 24) u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4623 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u60 Z1426 60),(R Z5675 u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6853,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3452,Z7735,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z478 14),Z4871,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1645,(R (R Z5805 u43 43) u107 107),Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3735,Z7840,Z3735,Z3735⟩⟩,⟨⟨Z926,(R Z5288 u103 103),Z926,Z926⟩,⟨Z1852,Z6266,Z1852,Z1852⟩,⟨Z2785,(R (R Z7505 u24 24) u88 88),Z2785,Z2785⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4491 u43 43) u91 91) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1278,(R (R Z5573 u43 43) u107 107),Z1278,Z1278⟩,⟨Z2151,Z6656,Z2151,Z2151⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4668,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1488 93),Z5710,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6875,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z7754,Z3536,Z3536⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5216 u43 43) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1733,Z5848,Z1733,Z1733⟩,⟨(R u113 Z2614 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩,⟨⟨(R u20 Z992 20),Z5436,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,Z6424,Z1924,Z1924⟩,⟨Z2840,Z7522,Z2840,Z2840⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4531 u43 43) u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,(R (R Z5611 u43 43) u107 107),Z1335,Z1335⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,⟨Z3207,(R (R Z7682 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4778 u43 43) u107 107),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1504 29),(R (R Z5738 u43 43) u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6974 u24 24) u88 88) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3596,Z7782,Z3596,Z3596⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5238,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1786 u43 43),Z6008,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7288,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3877⟩,⟨⟨(R u29 Z1051 29),(R (R Z5475 u43 43) u107 107),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1972 u104 104),(R (R Z6474 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7566 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4248⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4571,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1369,(R Z5653 u91 91),Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7708 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4832 u43 43) u107 107),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1555 29),Z5770,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z7017,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R (R Z7807 u64 64) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u16 Z787 16),(R Z5260 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1826,Z6136,Z1826,Z1826⟩,⟨Z2754,(R Z7362 u104 104),Z2754,Z2754⟩,Z4006⟩,⟨⟨(R Z1121 u24 24),(R (R Z5524 u91 91) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2034,Z6534,Z2034,Z2034⟩,⟨(R u60 Z2959 60),(R Z7629 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4391 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5533,Z1140,Z1140⟩,⟨Z2039,Z6544,Z2039,Z2039⟩,⟨Z2989,(R (R (R Z7635 u24 24) u88 88) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z190 u84 84),(R Z4590 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1382,(R Z5658 u91 91),Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R Z6840 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,Z7716,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4843 u43 43) u91 91) u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5781,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2525 49),Z7054,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3680,(R Z7815 u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5269 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z6162,Z1831,Z1831⟩,⟨Z2774,(R Z7371 u104 104),Z2774,Z2774⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5554,Z1193,Z1193⟩,⟨Z2056,(R Z6606 u104 104),Z2056,Z2056⟩,⟨(R u60 Z3055 60),(R (R Z7653 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z277,(R Z4633 u103 103),Z277,Z277⟩,⟨(R u29 Z1468 29),(R (R Z5683 u91 91) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6858 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3460,(R Z7741 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4883 u43 43) u107 107),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5819 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7128,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩,⟨⟨Z934,Z5296,Z934,Z934⟩,⟨Z1860,(R (R Z6356 u24 24) u88 88),Z1860,Z1860⟩,⟨(R u63 Z2796 63),(R (R Z7510 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4506 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,(R Z5589 u91 91),Z1307,Z1307⟩,⟨Z2164,Z6704,Z2164,Z2164⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7671 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z320,(R (R Z4688 u43 43) u107 107),Z320,Z320⟩,⟨(R u93 Z1493 93),Z5718,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6918,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3564,(R Z7769 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z601 76),Z5224,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1751,Z5974,Z1751,Z1751⟩,⟨Z2628,Z7211,Z2628,Z2628⟩,Z3854⟩,⟨⟨(R u20 Z1003 20),(R Z5449 u91 91),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1945,(R (R Z6452 u24 24) u88 88),Z1945,Z1945⟩,⟨(R Z2861 u64 64),Z7535,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4230 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z5620,Z1347,Z1347⟩,⟨(R (R Z2264 u12 12) u43 43),Z6813,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7687 u24 24) u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z357,(R (R Z4807 u43 43) u107 107),Z357,Z357⟩,⟨(R u29 Z1509 29),Z5748,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,Z7794,Z3619,Z3619⟩⟩,⟨⟨(R u16 Z729 16),Z5243,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1814 u103 103),(R (R Z6054 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z7311,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3882⟩,⟨⟨(R u93 Z1077 93),(R Z5484 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1983,(R (R Z6484 u24 24) u88 88),Z1983,Z1983⟩,⟨(R u113 Z2921 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4399 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),Z5537,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2043,Z6560,Z2043,Z2043⟩,⟨(R Z2993 u124 124),(R (R Z7639 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4596,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R (R (R Z5666 u43 43) u91 91) u107 107),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z7723,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1581 93),(R Z5792 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z7085,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3689,Z7820,Z3689,Z3689⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5279 u43 43) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,Z6196,Z1835,Z1835⟩,⟨Z2778,Z7495,Z2778,Z2778⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5560 u43 43) u103 103) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6620 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3062 60),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z289,(R Z4643 u103 103),Z289,Z289⟩,⟨(R u29 Z1474 29),(R (R (R Z5693 u43 43) u91 91) u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3509,(R Z7745 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4890 u43 43) u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5828 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3762⟩,⟨⟨(R u20 Z944 20),Z5303,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1867 u104 104),(R (R Z6402 u24 24) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2820,Z7515,Z2820,Z2820⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4518,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1322,Z5601,Z1322,Z1322⟩,⟨Z2182,(R (R Z6736 u24 24) u88 88),Z2182,Z2182⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7675 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z331,Z4715,Z331,Z331⟩,⟨(R u93 Z1497 93),(R (R (R Z5726 u43 43) u103 103) u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),Z6950,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,(R Z7773 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z611 76),Z5228,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1760,Z5990,Z1760,Z1760⟩,⟨(R u20 Z2647 20),(R (R Z7232 u24 24) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3864⟩,⟨⟨(R (R u20 Z1010 20) u24 24),Z5464,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1957,(R (R Z6460 u24 24) u88 88),Z1957,Z1957⟩,⟨(R (R Z2866 u24 24) u64 64),Z7546,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨Z139,(R Z4558 u103 103),Z139,Z139⟩,⟨Z1354,(R (R Z5632 u43 43) u107 107),Z1354,Z1354⟩,⟨(R u76 Z2286 76),(R (R Z6820 u24 24) u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3305,Z7693,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4820 u43 43) u107 107),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1530 93),Z5757,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z6994,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R Z7799 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5250 u91 91) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1819,(R Z6100 u64 64),Z1819,Z1819⟩,⟨Z2743,Z7318,Z2743,Z2743⟩,Z3886⟩,⟨⟨Z1095,(R (R Z5495 u43 43) u107 107),Z1095,Z1095⟩,⟨Z1998,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1998,Z1998⟩,⟨(R u113 Z2934 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5544,Z1167,Z1167⟩,⟨Z2047,Z6574,Z2047,Z2047⟩,⟨(R Z2998 u124 124),(R (R Z7643 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z247,Z4608,Z247,Z247⟩,⟨(R u20 Z1418 20),(R (R Z5672 u91 91) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2330 45),Z6849,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,(R Z7732 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z459,Z4863,Z459,Z459⟩,⟨Z1606,Z5798,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z7091,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3710,(R Z7832 u64 64),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z894 20),(R Z5285 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1846,(R (R Z6248 u24 24) u88 88),Z1846,Z1846⟩,⟨Z2782,(R (R Z7502 u24 24) u88 88),Z2782,Z2782⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4475 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5567,Z1254,Z1254⟩,⟨Z2136,Z6636,Z2136,Z2136⟩,⟨(R u60 Z3072 60),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z296,Z4659,Z296,Z296⟩,⟨(R u93 Z1485 93),(R Z5700 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6871,Z2382,Z2382⟩,⟨Z3528,Z7749,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z539 76),Z5212,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5839 u43 43) u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7146 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3771⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5425 u43 43) u107 107),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u45 Z1873 45),Z6416,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7519,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4526,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z5608,Z1329,Z1329⟩,⟨Z2186,Z6770,Z2186,Z2186⟩,⟨Z3198,(R (R Z7679 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z343,(R Z4772 u91 91),Z343,Z343⟩,⟨(R u29 Z1501 29),(R (R Z5732 u43 43) u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),(R (R Z6971 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,Z7777,Z3589,Z3589⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5233,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1765,(R Z6000 u104 104),Z1765,Z1765⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7267 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3874⟩,⟨⟨Z1042,Z5468,Z1042,Z1042⟩,⟨Z1969,(R (R Z6468 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2877,Z7562,Z2877,Z2877⟩,Z4240⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4567 u43 43) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1358,(R (R Z5641 u43 43) u107 107),Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7703,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4828,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1552 u78 78),(R Z5764 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2516 113),(R Z7011 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7804 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z5254 u91 91),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1823,(R (R Z6122 u24 24) u88 88),Z1823,Z1823⟩,⟨Z2749,Z7353,Z2749,Z2749⟩,Z3998⟩,⟨⟨(R Z1118 u24 24),(R (R Z5515 u43 43) u107 107),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2031,Z6516,Z2031,Z2031⟩,⟨(R u60 Z2947 60),(R Z7610 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4426,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1172 u24 24),Z5549,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2051,Z6586,Z2051,Z2051⟩,⟨(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127),(R (R Z7648 u24 24) u88 88),(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z263,(R (R (R Z4626 u43 43) u103 103) u107 107),Z263,Z263⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5678 u91 91),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2334 45),Z6854,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7736,Z3454,Z3454⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4877 u43 43) u103 103) u107 107),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5807,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3737,(R Z7841 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R Z930 u84 84),(R Z5290 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1853,Z6270,Z1853,Z1853⟩,⟨Z2786,(R (R Z7506 u24 24) u88 88),Z2786,Z2786⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4492 u43 43) u91 91) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),(R (R Z5575 u43 43) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6660,Z2156,Z2156⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7667 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4675 u43 43) u107 107),Z300,Z300⟩,⟨(R u93 Z1489 93),(R (R Z5711 u43 43) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6877 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3540,Z7756,Z3540,Z3540⟩⟩,⟨⟨(R u76 Z594 76),Z5217,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1735,(R (R Z5853 u43 43) u107 107),Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z7204,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3826⟩,⟨⟨(R u20 Z993 20),(R (R Z5437 u43 43) u107 107),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1936,Z6426,Z1936,Z1936⟩,⟨Z2841,Z7524,Z2841,Z2841⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4532 u43 43) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1337,Z5612,Z1337,Z1337⟩,⟨Z2253,Z6801,Z2253,Z2253⟩,⟨Z3208,(R (R Z7683 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z351 u103 103),Z4779,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1505 29),(R (R Z5739 u43 43) u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z6975 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,Z7783,Z3613,Z3613⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5239 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1788,Z6012,Z1788,Z1788⟩,⟨(R (R Z2680 u84 84) u124 124),Z7307,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3878⟩,⟨⟨(R u29 Z1056 29),Z5476,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1973 u104 104),(R (R Z6476 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7567 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4314⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4575,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1370,(R Z5654 u91 91),Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z6830,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3316 u124 124),(R Z7709 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4833,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1556 29),(R (R Z5774 u43 43) u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2520 113),Z7028,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3651,(R Z7809 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z5262 u43 43) u107 107),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1827,(R Z6138 u104 104),Z1827,Z1827⟩,⟨Z2764,Z7363,Z2764,Z2764⟩,Z4007⟩,⟨⟨Z1127,(R Z5525 u91 91),Z1127,Z1127⟩,⟨Z2035,Z6536,Z2035,Z2035⟩,⟨(R u60 Z2961 60),Z7630,(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4374 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4392 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),(R Z5534 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2040,Z6546,Z2040,Z2040⟩,⟨Z2990,(R (R Z7636 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z195 1),(R Z4591 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z5663 u91 91),Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z434 65),(R Z4844 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1567 29),Z5784,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z7082,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3682,(R (R Z7816 u64 64) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5271 u43 43) u107 107),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,Z6184,Z1832,Z1832⟩,⟨Z2775,Z7377,Z2775,Z2775⟩,(R Z4019 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4444,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,Z5555,Z1194,Z1194⟩,⟨Z2083,(R Z6608 u104 104),Z2083,Z2083⟩,⟨(R u60 Z3056 60),(R (R Z7654 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z283,(R Z4634 u103 103),Z283,Z283⟩,⟨(R u29 Z1469 29),(R (R Z5685 u91 91) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6859 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3462,(R Z7742 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u76 Z500 76),Z4884,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5823 u43 43) u103 103) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7129 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨Z936,(R (R Z5298 u43 43) u107 107),Z936,Z936⟩,⟨Z1864,Z6366,Z1864,Z1864⟩,⟨Z2797,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2797,Z2797⟩,Z4200⟩⟩,⟨⟨⟨Z87,(R Z4507 u91 91),Z87,Z87⟩,⟨Z1315,(R (R Z5590 u91 91) u103 103),Z1315,Z1315⟩,⟨Z2170,(R (R Z6719 u24 24) u88 88),Z2170,Z2170⟩,⟨Z3158,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z325,Z4701,Z325,Z325⟩,⟨(R u93 Z1494 93),(R (R Z5719 u43 43) u107 107),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R Z6920 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3566,(R Z7770 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z605 76),Z5225,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1753,Z5978,Z1753,Z1753⟩,⟨(R u60 (R u20 Z2637 20) 60),Z7212,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩,Z3859⟩,⟨⟨(R u20 Z1004 20),Z5454,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1946,(R (R Z6454 u24 24) u88 88),Z1946,Z1946⟩,⟨(R (R Z2862 u24 24) u64 64),Z7536,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,(R (R Z4231 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,(R (R (R Z5626 u43 43) u103 103) u107 107),Z1348,Z1348⟩,⟨Z2279,Z6815,Z2279,Z2279⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7688,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z362 16),Z4808,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5753 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2509 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R Z7796 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z750 u13 13),Z5245,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1815 u107 107),(R (R Z6056 u24 24) u88 88),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2719 113),Z7313,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3883⟩,⟨⟨(R u93 Z1082 93),(R (R Z5488 u43 43) u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1984,(R (R Z6486 u24 24) u88 88),Z1984,Z1984⟩,⟨(R u113 Z2927 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),Z5538,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,Z6564,Z2044,Z2044⟩,⟨(R Z2994 u124 124),(R (R Z7640 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4599 u43 43) u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,(R Z5667 u91 91),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6846,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7728,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z447 65),Z4859,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1582 93),(R Z5794 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z7086,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3690,Z7821,Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5280,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,Z6212,Z1836,Z1836⟩,⟨Z2779,Z7496,Z2779,Z2779⟩,(R (R Z4026 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R Z5561 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6624 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3066 60),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z292,(R Z4644 u103 103),Z292,Z292⟩,⟨(R u29 Z1477 29),(R (R (R Z5694 u43 43) u91 91) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6863,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3510,(R Z7746 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z512,(R (R Z4892 u43 43) u107 107),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5830 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7139,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨(R u20 Z945 20),Z5305,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1868,(R (R Z6404 u24 24) u88 88),Z1868,Z1868⟩,⟨(R (R Z2834 u103 103) u127 127),Z7516,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R Z4208 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4519,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,(R (R Z5602 u43 43) u107 107),Z1323,Z1323⟩,⟨Z2183,(R (R Z6752 u24 24) u88 88),Z2183,Z2183⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7676 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z332,Z4716,Z332,Z332⟩,⟨(R u93 Z1498 93),(R Z5727 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2467,Z6953,Z2467,Z2467⟩,⟨Z3574,(R Z7774 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5229 u43 43) u107 107),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1761,Z5992,Z1761,Z1761⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3866⟩,⟨⟨(R (R u20 Z1011 20) u24 24),(R Z5465 u103 103),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1960,(R (R (R Z6462 u24 24) u88 88) u104 104),Z1960,Z1960⟩,⟨Z2867,Z7553,Z2867,Z2867⟩,Z4237⟩⟩,⟨⟨⟨Z141,(R Z4559 u103 103),Z141,Z141⟩,⟨Z1355,Z5633,Z1355,Z1355⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R (R Z6821 u24 24) u88 88) u104 104),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3306,(R Z7697 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z371 16),Z4821,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1531 93),Z5759,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z7004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,(R Z7800 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R Z773 u80 80),(R Z5251 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1820,Z6106,Z1820,Z1820⟩,⟨Z2746,(R (R Z7334 u24 24) u88 88),Z2746,Z2746⟩,Z3984⟩,⟨⟨Z1114,(R (R Z5497 u43 43) u107 107),Z1114,Z1114⟩,⟨Z1999,Z6496,Z1999,Z1999⟩,⟨(R u113 Z2939 113),Z7579,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4346 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),(R (R Z5545 u43 43) u107 107),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,Z6576,Z2048,Z2048⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 Z256 14),Z4615,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u60 Z1420 60),(R Z5673 u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),Z6850,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,(R Z7733 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z465 14),Z4864,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5802 u43 43) u107 107),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z7092,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3729,Z7838,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z896 20),(R (R (R Z5286 u43 43) u103 103) u107 107),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1847,Z6258,Z1847,Z1847⟩,⟨Z2783,(R (R Z7503 u24 24) u88 88),Z2783,Z2783⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4486 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z5570,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2138,Z6644,Z2138,Z2138⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7664 u24 24) u88 88) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4666,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1486 93),Z5708,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z6872,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3530,Z7751,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z543 76),Z5213,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1712,(R (R Z5841 u43 43) u107 107),Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z7152,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3773⟩,⟨⟨(R Z988 u91 91),Z5426,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z1906 109),(R Z6418 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7520,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4527,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,(R Z5609 u103 103),Z1330,Z1330⟩,⟨Z2187,(R (R Z6794 u24 24) u88 88),Z2187,Z2187⟩,⟨Z3205,(R (R Z7680 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z348 u103 103),Z4773,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1502 29),Z5733,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6972 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3591,Z7778,Z3591,Z3591⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5235 u91 91),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1771,Z6004,Z1771,Z1771⟩,⟨(R Z2677 u84 84),(R Z7269 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3875⟩,⟨⟨(R u29 Z1044 29),Z5471,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1970,(R (R Z6470 u24 24) u88 88),Z1970,Z1970⟩,⟨(R Z2887 u104 104),Z7564,(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4246⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4568 u43 43) u107 107),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1359,Z5643,Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7705 u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4830 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1553,(R Z5766 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z7013 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R Z7805 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z5256 u91 91),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1824,(R (R Z6124 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2750,(R Z7354 u104 104),Z2750,Z2750⟩,Z4000⟩,⟨⟨(R Z1119 u24 24),Z5516,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2032,Z6524,Z2032,Z2032⟩,⟨(R u60 Z2950 60),Z7612,(R u60 Z2950 60),(R u60 Z2950 60)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨Z35,Z4430,Z35,Z35⟩,⟨(R Z1173 u24 24),(R Z5551 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2052,Z6588,Z2052,Z2052⟩,⟨(R (R (R Z3049 u91 91) u107 107) u124 124),(R (R Z7650 u24 24) u88 88),(R (R (R Z3049 u91 91) u107 107) u124 124),(R (R (R Z3049 u91 91) u107 107) u124 124)⟩⟩,⟨⟨(R u14 Z265 14),(R (R (R Z4627 u43 43) u103 103) u107 107),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5680 u91 91) u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2335 45),(R Z6855 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,Z7738,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z488 76),(R Z4878 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1655 u80 80),Z5809,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7114 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3738,(R Z7842 u64 64),Z3738,Z3738⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5292 u43 43) u107 107),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1854,Z6278,Z1854,Z1854⟩,⟨Z2787,(R (R Z7507 u24 24) u88 88),Z2787,Z2787⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4493 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z5577,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z6664,Z2157,Z2157⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7668 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z308,(R (R Z4676 u43 43) u107 107),Z308,Z308⟩,⟨(R u93 Z1490 93),Z5712,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6887,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3543,Z7757,Z3543,Z3543⟩⟩,⟨⟨(R u76 Z595 76),Z5218,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1736,(R (R Z5855 u43 43) u107 107),Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z7205,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3827⟩,⟨⟨(R u20 Z997 20),Z5438,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨Z2843,Z7525,Z2843,Z2843⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4534,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z5613,Z1344,Z1344⟩,⟨(R u60 Z2254 60),Z6803,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3209,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z352 u103 103),Z4780,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5741 u43 43) u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2505 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7784,Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5240,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1789 u43 43),Z6016,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2682 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3879⟩,⟨⟨(R u29 Z1057 29),(R Z5481 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1974 u104 104),(R (R Z6478 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7570 u24 24) u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,Z4318⟩⟩,⟨⟨⟨Z180,Z4576,Z180,Z180⟩,⟨Z1374,(R (R Z5655 u91 91) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2318 109),(R Z6831 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,(R Z7710 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z406,Z4836,Z406,Z406⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5775 u43 43) u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),Z7034,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3671,(R Z7812 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z5263,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨Z2769,Z7364,Z2769,Z2769⟩,Z4008⟩,⟨⟨Z1128,(R (R (R Z5526 u43 43) u91 91) u107 107),Z1128,Z1128⟩,⟨Z2036,(R Z6538 u104 104),Z2036,Z2036⟩,⟨(R u60 Z2962 60),(R Z7632 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z5535,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6548,Z2041,Z2041⟩,⟨Z2991,(R (R Z7637 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z221 65),(R Z4592 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1384,(R (R Z5664 u91 91) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,Z7721,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z440 65),(R Z4851 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5790 u43 43) u103 103) u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3684,(R (R Z7817 u64 64) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R (R Z6186 u24 24) u88 88),Z1833,Z1833⟩,⟨Z2776,(R (R Z7489 u24 24) u88 88),Z2776,Z2776⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4446 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1195 u88 88),Z5557,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6612 u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3060 60),(R (R Z7655 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z285,(R Z4635 u103 103),Z285,Z285⟩,⟨(R u29 Z1470 29),(R (R (R Z5687 u43 43) u91 91) u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R Z6860 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R Z7743 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z501 76),Z4887,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5824 u43 43) u103 103) u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z7131,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩,⟨⟨(R u20 Z941 20),(R (R Z5299 u43 43) u107 107),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1865 u104 104),Z6368,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2807 63),Z7512,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4514,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1316,(R (R (R Z5592 u43 43) u91 91) u107 107),Z1316,Z1316⟩,⟨Z2176,Z6725,Z2176,Z2176⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7673 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z328,Z4702,Z328,Z328⟩,⟨(R u93 Z1495 93),Z5720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2444 16),(R (R Z6947 u24 24) u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3568,(R Z7771 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z606 76),Z5226,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1756,(R (R Z5982 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u60 Z2645 60),Z7213,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3860⟩,⟨⟨(R u20 Z1005 20),(R (R Z5458 u43 43) u107 107),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1948,(R (R Z6456 u24 24) u88 88),Z1948,Z1948⟩,⟨(R (R Z2864 u24 24) u64 64),Z7537,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R (R Z4232 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4548,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,(R Z5627 u103 103),Z1349,Z1349⟩,⟨(R u76 Z2281 76),(R (R Z6818 u24 24) u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7689 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z364 16),Z4816,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1527 93),Z5754,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R Z7797 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z767,(R Z5247 u91 91),Z767,Z767⟩,⟨(R (R Z1817 u103 103) u107 107),Z6064,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2734,Z7314,Z2734,Z2734⟩,Z3884⟩,⟨⟨(R u93 Z1083 93),Z5489,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1987,(R (R Z6488 u24 24) u88 88),Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4406,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5540,Z1148,Z1148⟩,⟨Z2045,(R Z6570 u104 104),Z2045,Z2045⟩,⟨(R Z2995 u124 124),(R (R Z7641 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4600 u43 43) u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1415 20),(R Z5668 u91 91),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2328 109),(R Z6847 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z7730,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z452 65),(R Z4860 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1593 93),(R (R Z5796 u43 43) u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z7088,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3691,(R Z7822 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5281,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z6242,Z1837,Z1837⟩,⟨Z2780,Z7498,Z2780,Z2780⟩,(R (R Z4027 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),(R Z5564 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z6630,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3067 60),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4651 u43 43) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5696 u43 43) u91 91) u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2361 109),Z6864,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3512,(R (R Z7747 u64 64) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z533 u12 12),Z5209,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5833 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z7140,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5308,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1869 u104 104),Z6410,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2835 u127 127),Z7517,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4522 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z5603,Z1327,Z1327⟩,⟨Z2184,Z6755,Z2184,Z2184⟩,⟨(R Z3183 u61 61),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z334,Z4769,Z334,Z334⟩,⟨(R u93 Z1499 93),(R Z5728 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,Z6957,Z2473,Z2473⟩,⟨Z3575,(R (R Z7775 u64 64) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5230,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1762,Z5994,Z1762,Z1762⟩,⟨Z2660,(R Z7240 u104 104),Z2660,Z2660⟩,Z3868⟩,⟨⟨(R (R u20 Z1014 20) u24 24),Z5466,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1967,(R (R (R Z6464 u24 24) u88 88) u104 104),Z1967,Z1967⟩,⟨Z2868,Z7554,Z2868,Z2868⟩,Z4238⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4560 u103 103),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1356,(R (R Z5638 u43 43) u107 107),Z1356,Z1356⟩,⟨(R u45 Z2298 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3310,Z7699,Z3310,Z3310⟩⟩,⟨⟨Z380,Z4822,Z380,Z380⟩,⟨(R u93 Z1533 93),(R (R (R Z5762 u43 43) u103 103) u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),(R Z7009 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R Z7801 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5252 u43 43) u91 91) u107 107),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨Z2747,(R (R Z7337 u24 24) u88 88),Z2747,Z2747⟩,Z3990⟩,⟨⟨(R Z1116 u24 24),Z5499,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2001,(R Z6504 u104 104),Z2001,Z2001⟩,⟨Z2942,Z7583,Z2942,Z2942⟩,(R (R Z4347 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1170 u24 24),Z5546,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2049,Z6578,Z2049,Z2049⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z7645 u24 24) u88 88),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),Z4616,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5674 u43 43) u91 91) u107 107),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2332 45),Z6851,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,Z7734,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4870 u43 43) u107 107),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1639,(R (R Z5803 u43 43) u107 107),Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3733,(R Z7839 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z901,(R Z5287 u103 103),Z901,Z901⟩,⟨Z1848,(R Z6262 u104 104),Z1848,Z1848⟩,⟨Z2784,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2784,Z2784⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4490 u43 43) u91 91) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1261 29),(R (R Z5572 u43 43) u107 107),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z6648,Z2150,Z2150⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7665 u24 24) u88 88) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4667,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5709 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6873 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3531,Z7752,Z3531,Z3531⟩⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z5214 u103 103),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z7174,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3774⟩,⟨⟨(R u20 Z991 20),Z5433,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1920 u103 103),Z6422,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7521 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4530 u43 43) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1333,Z5610,Z1333,Z1333⟩,⟨Z2188,Z6797,Z2188,Z2188⟩,⟨Z3206,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z349 u103 103),(R Z4776 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5736,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6973 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3594,Z7779,Z3594,Z3594⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1772,Z6006,Z1772,Z1772⟩,⟨(R (R Z2678 u84 84) u124 124),Z7272,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3876⟩,⟨⟨(R u29 Z1050 29),Z5474,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1971 u104 104),(R (R Z6472 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2888 u88 88),(R Z7565 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4247⟩⟩,⟨⟨⟨Z174,Z4569,Z174,Z174⟩,⟨Z1368,Z5645,Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3314 u127 127),(R Z7706 u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4831,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1554 29),Z5769,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z7016,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R Z7806 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z5259,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨Z2752,Z7356,Z2752,Z2752⟩,(R Z4004 u91 91)⟩,⟨⟨Z1120,(R Z5522 u91 91),Z1120,Z1120⟩,⟨Z2033,Z6528,Z2033,Z2033⟩,⟨(R u60 Z2958 60),Z7620,(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,Z5552,Z1174,Z1174⟩,⟨Z2053,Z6594,Z2053,Z2053⟩,⟨(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R (R Z7651 u24 24) u64 64) u88 88),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4628 u43 43) u103 103) u107 107),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u76 Z1451 76),(R (R (R (R Z5681 u43 43) u91 91) u103 103) u107 107),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6856 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3456,Z7739,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z489 76),(R Z4879 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5817 u43 43) u103 103) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3739,(R Z7851 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R Z932 u84 84),Z5293,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨(R u63 Z2789 63),(R (R Z7508 u24 24) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4494 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),Z5579,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2160,Z6680,Z2160,Z2160⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7669 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z309,(R (R Z4679 u43 43) u107 107),Z309,Z309⟩,⟨(R u93 Z1491 93),Z5713,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6889 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3559,(R Z7758 u64 64),Z3559,Z3559⟩⟩,⟨⟨(R u76 Z599 76),Z5220,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1737,(R (R Z5858 u43 43) u107 107),Z1737,Z1737⟩,⟨(R u113 Z2617 113),Z7206,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3829⟩,⟨⟨(R u20 Z998 20),Z5441,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1940,Z6440,Z1940,Z1940⟩,⟨Z2846,Z7532,Z2846,Z2846⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4536,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z5615,Z1345,Z1345⟩,⟨(R u60 Z2256 60),(R (R Z6806 u24 24) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7685 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z353,Z4782,Z353,Z353⟩,⟨(R u29 Z1507 29),Z5743,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,Z7785,Z3615,Z3615⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5241 u43 43) u107 107),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1812 u103 103) u107 107),Z6020,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2708 113),Z7309,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5482 u43 43) u103 103) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R (R Z6480 u24 24) u88 88),Z1975,Z1975⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7571 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4583,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1375,(R Z5656 u91 91),Z1375,Z1375⟩,⟨(R u109 Z2319 109),Z6833,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7712,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z408 1),(R Z4839 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1564 29),(R (R Z5777 u43 43) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z7035 u64 64),Z2522,Z2522⟩,⟨Z3675,(R Z7813 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5264,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1829,Z6154,Z1829,Z1829⟩,⟨Z2772,Z7365,Z2772,Z2772⟩,Z4012⟩,⟨⟨Z1131,(R Z5527 u91 91),Z1131,Z1131⟩,⟨Z2037,(R Z6540 u104 104),Z2037,Z2037⟩,⟨Z2965,(R (R Z7633 u24 24) u88 88),Z2965,Z2965⟩,Z4384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26680 ok26680)
