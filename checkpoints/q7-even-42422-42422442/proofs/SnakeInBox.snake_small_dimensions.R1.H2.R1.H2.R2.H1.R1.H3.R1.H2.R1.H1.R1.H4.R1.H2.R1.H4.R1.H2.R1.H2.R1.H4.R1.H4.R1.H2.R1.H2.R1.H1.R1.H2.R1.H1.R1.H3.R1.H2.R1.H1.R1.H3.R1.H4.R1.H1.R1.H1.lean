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
private def s26491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918829992434565166) (lf 57349) (lf 57349)) (node (lf 1044936279962468516) (lf 1008911876090347584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027423888) (lf 8707529810309797806088) (lf 14027423888) (lf 14027423888)) (node (lf 16577880275) (lf 8781541983078813581350) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740205152082650513412) (lf 92369580261406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 10403037198) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 9002983960264349253640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248813248) (lf 9076770970644182138950) (lf 17248813248) (lf 17248813248))) (node (node (lf 1140957193) (lf 138552156323916) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150015983770) (lf 1130512369127571492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 13959856148) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 1368227) (lf 1134999473396236328) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 1130533262130511942) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 129755526299716) (lf 7986798631) (lf 7986798631)) (lf 3539327))) (node (node (node (lf 872488965) (lf 138551552344136) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 738675560167014408) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327403610133) (lf 134149546344456) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 8781532985775163473976) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7453250302387237781643) (lf 11274879016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 1130511268542185492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034163414) (lf 108861046964236) (lf 15034163414) (lf 15034163414)) (node (lf 3383707) (lf 1071984268622545000) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 8264898036627138740254) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 1062940781927301158) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191888) (lf 1153055654958497812) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359055)) (node (node (lf 8412526040113757855906) (lf 9297969755648862617644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745221) (lf 138004682899566) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249700) (lf 16510484598) (lf 15638249700) (lf 15638249700)) (lf 13087637548))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 1071941932593037320) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406084) (lf 8707610875103090622472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 8781541999571487998020) (lf 7852597337) (lf 7852597337))) (node (node (lf 774698310208405636) (lf 138550008840236) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974287270038) (lf 114359612391446) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728715) (lf 108861181181966) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 1153055659521900632) (lf 3375389) (lf 3375389))) (node (node (lf 47830836371475) (lf 8265006123018195828766) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702584) (lf 1130531062167699512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 8707908120375079010326) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 1384489) (lf 9298122878036193493036) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153036) (lf 1099005862830047336) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639757) (lf 135255903092846) (lf 139104127639757) (lf 139104127639757)) (lf 14362894422))) (node (node (node (lf 9597689991) (lf 8264916043329066860560) (lf 9597689991) (lf 9597689991)) (node (lf 3020234769) (lf 1130511268005314572) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038389123694614) (lf 7969885227341442498568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719085) (lf 1153049061109858372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 96216999387275) (lf 138550545711156) (lf 96216999387275) (lf 96216999387275)) (node (lf 1414164371881738282) (lf 16846094424) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305037) (lf 936856484162600974) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 156136825651212) (lf 7822203205952626606120) (lf 156136825651212) (lf 156136825651212)) (node (lf 1663171) (lf 1062957274601717828) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 118758396592166) (lf 15906709733) (lf 15906709733)) (lf 3449251)) (node (node (lf 57727112224777) (lf 963865983540903982) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 140754334679156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 8781541981979301953572) (lf 7449731119) (lf 7449731119)) (lf 878297596123529256)))) (node (node (node (node (lf 1204357) (lf 107214061289518) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 116553870327880) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 1071971071664439334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 92918464454789) (lf 105563719991326) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987297813) (lf 891797947900542990) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 9076842994153359736840) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8781713137456840015942) (lf 3195139) (lf 3195139))) (node (node (lf 114908697043081) (lf 16912449614) (lf 114908697043081) (lf 114908697043081)) (node (lf 532541) (lf 1098968479434702884) (lf 532541) (lf 532541)) (node (lf 1585320401457348696) (lf 17181081620) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342661)) (node (node (lf 29140078370853) (lf 9298167911833444024360) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 1130537660177088582) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 13960265798) (lf 15638257863) (lf 15638257863)) (lf 878297594512916496))) (node (node (node (lf 1409392645) (lf 1135024766928781398) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 828747552714588168) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 6789140484234552836104) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 1062963873617641528) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5167521805) (lf 117659019165736) (lf 5167521805) (lf 5167521805)) (node (lf 12416606359) (lf 1130522263658627092) (lf 12416606359) (lf 12416606359)) (node (lf 778315) (lf 129751768203276) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 1099008065410072684) (lf 3293449) (lf 3293449))) (node (node (lf 3556941829) (lf 8264916051025648255006) (lf 3556941829) (lf 3556941829)) (node (lf 4362592287) (lf 1107976778201088038) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909264) (lf 135249997512726) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424597)) (node (node (lf 1368103) (lf 963864884029227052) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534404) (lf 138005219770486) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638249640) (lf 130856380121176) (lf 15638249640) (lf 15638249640)) (lf 13087703092))) (node (node (node (lf 7231862348606289805445) (lf 6420178585559972954128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260774) (lf 1107970729612066824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 7305739390291907379208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 1044949475913433156) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 918828891648401540) (lf 112161863598126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515577) (lf 11007123492) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 129751902421006) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 1153052362060709992) (lf 3522845) (lf 3522845))) (node (node (lf 14429642899) (lf 1008893184392675358) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151800) (lf 1098979474550980664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 108862657576996) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 57727112241189) (lf 7822230230848925761582) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 140753058881640) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 17181884534) (lf 139104127590573) (lf 139104127590573)) (lf 16912449603))) (node (node (node (lf 10134610055) (lf 9297942718657935556624) (lf 10134610055) (lf 10134610055)) (node (lf 368657) (lf 972862741059141644) (lf 368657) (lf 368657)) (node (lf 135804653084887) (lf 9002902895471056437256) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513900345000124) (lf 1153052359644790852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 96217938911371) (lf 116561118134336) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548443) (lf 15973179502) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 972891878251495438) (lf 16980353229) (lf 16980353229)) (lf 3309863)) (node (node (lf 1288081174635470862) (lf 7822230227550390878248) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926090784102505085681668) (lf 1130537660042870852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 135251071254566) (lf 16443613413) (lf 16443613413)) (lf 3391869)) (node (node (lf 57728185999369) (lf 9298122879135705120814) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 6124949611188743929864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 9076843009546522525732) (lf 131407344877742) (lf 131407344877742)) (lf 878297596391964716)))) (node (node (node (node (lf 1335431) (lf 105564055601216) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 1135023662652096590) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 91268592222216) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 1153040263003439142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 92368171745412) (lf 116558836432926) (lf 92368171745412) (lf 92368171745412)) (node (lf 103916265447589) (lf 972862741193359374) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 1153051256106614792) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 1153056757825585222) (lf 3293443) (lf 3293443))) (node (node (lf 114358941237384) (lf 123159664394326) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389107765) (lf 1130511269750145062) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802136) (lf 1044949472692207636) (lf 193520556802136) (lf 193520556802136)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 7822203208151649861676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 140754334302278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 130855172161606) (lf 16040911015) (lf 16040911015)) (lf 107212048023568))) (node (node (node (lf 4630683653) (lf 95667175669776) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 1130512367248523272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117112149942421) (lf 8707601867903835865096) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 8781695115361749106744) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167751181) (lf 98967589650476) (lf 5167751181) (lf 5167751181)) (node (lf 12416508055) (lf 1098963531162615828) (lf 12416508055) (lf 12416508055)) (node (lf 1810643) (lf 8560036924712169029644) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 140753461969006) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283269) (lf 783713201815928862) (lf 117110136283269) (lf 117110136283269)) (node (lf 516127) (lf 882806692436803640) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 8560036930209727168534) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 10847144907794593103878) (lf 8265060173910305767468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 1130534362850115672) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 129757942218856) (lf 16040960235) (lf 16040960235)) (lf 589891))) (node (node (node (lf 2617319431) (lf 7084306408210998558736) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 698136016963354636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 7969876220142187741192) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693417238545760312) (lf 1107999870696734788) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 43433863553039) (lf 138550143057966) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362543145) (lf 12349300792) (lf 4362543145) (lf 4362543145)) (node (lf 794717) (lf 6125057700878335901710) (lf 794717) (lf 794717)) (node (lf 3490079) (lf 1153055660864077932) (lf 3490079) (lf 3490079))) (node (node (lf 14429642887) (lf 7084324435803647606824) (lf 14429642887) (lf 14429642887)) (node (lf 140750441906360) (lf 891820488761327684) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 129753378816036) (lf 7852597349) (lf 7852597349)) (lf 3342691)) (node (node (lf 31338833174537) (lf 7527136368864564609070) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 1130537662727225452) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 1153012775078117412) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 878297595452440606))) (node (node (node (lf 13355901063) (lf 7822230214356251344912) (lf 13355901063) (lf 13355901063)) (node (lf 11215908652483279650832) (lf 1071941932861472780) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 135804250415255) (lf 1062963870396416008) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640521278) (lf 1071971073811923014) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 783705509597364358) (lf 639048) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564827) (lf 16846340214) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 8560262105793049591822) (lf 794719) (lf 794719)) (lf 3359035)) (node (node (lf 999903581552459926) (lf 8265006128515753967656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377247941) (lf 140754334285892) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 118759604551736) (lf 16443547813) (lf 16443547813)) (lf 3506557)) (node (node (lf 101716168335497) (lf 954862082686779444) (lf 101716168335497) (lf 101716168335497)) (node (lf 52232104501263) (lf 6124958618387998687240) (lf 52232104501263) (lf 52232104501263)) (node (lf 909421) (lf 1153022670817132582) (lf 909421) (lf 909421)) (lf 918841537910636588)))) (node (node (node (node (lf 1597579) (lf 963875879145463872) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 1130481580922486792) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 13959757832) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1153051258119880742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9597722763) (lf 94569274638376) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 1107970730014720014) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 78074720927756) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 1098997070293794904) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 6641584558137745408030) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 138002669289510) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 9003056024455457079316) (lf 123709890961617) (lf 123709890961617)) (lf 3375437)) (node (node (lf 125905692598437) (lf 7527082324569524437036) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 138004280246376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 14497218648) (lf 1908841) (lf 1908841)) (lf 1135014318145765392))) (node (node (node (lf 11074084997) (lf 112159850332176) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 1044920334828765192) (lf 3154436111) (lf 3154436111)) (node (lf 119311307415701) (lf 6789149491433807593480) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 936857587298123844) (lf 7986913337) (lf 7986913337))) (node (node (lf 95117487743109) (lf 11543363628) (lf 95117487743109) (lf 95117487743109)) (node (lf 16577454247) (lf 1130494776001740822) (lf 16577454247) (lf 16577454247)) (node (lf 1827027) (lf 1153049057351761932) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 8781695132953935151192) (lf 3277077) (lf 3277077))) (node (node (lf 954862087049461892) (lf 810734799580200990) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564847) (lf 114361558589496) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 972891878788366358) (lf 1876131) (lf 1876131)) (lf 3440987)) (node (node (lf 127004935774343) (lf 1008900880974069804) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132458639373) (lf 1062977065811017832) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 17181769832) (lf 8389501005) (lf 8389501005)) (lf 639043))) (node (node (node (lf 4764852231) (lf 7084324422609508073488) (lf 4764852231) (lf 4764852231)) (node (lf 385065) (lf 738675560435449868) (lf 385065) (lf 385065)) (node (lf 65426781003799) (lf 9002893888271801679880) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 8781623064364780814404) (lf 2072701) (lf 2072701))) (node (node (lf 43433863667727) (lf 12080234548) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288703145) (lf 16845946950) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 7969741115451901263886) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 1269899) (lf 8264916056523206393896) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 972885282054144068) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 101166210285606) (lf 7315693605) (lf 7315693605)) (lf 3457393)) (node (node (lf 2751766537) (lf 95662746697774) (lf 2751766537) (lf 2751766537)) (node (lf 130306960629957) (lf 1130538762373087342) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 7305793448880598712356) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 86866653634590))) (node (node (node (lf 40134926016521) (lf 918813493921644560) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308936883) (lf 1107970729880502284) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 140751448113160) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249042656) (lf 8560262136579375169606) (lf 17249042656) (lf 17249042656))) (node (node (lf 1187857) (lf 16912449608) (lf 1187857) (lf 1187857)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1153049057485979662) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 319523) (lf 1008898681950765096) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 1130522267014070342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 128105521160357) (lf 9298167918430513791028) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920488879339945998) (lf 6051198663690790535176) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 936857585284857894) (lf 7986913395) (lf 7986913395)) (lf 1008913530458210348))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918841538044854318) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 8265105220901695832128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123159329734800) (lf 8781316786604770230280) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880243) (lf 972891879862108198) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740205152083120300038) (lf 94568603549726) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638464533) (lf 738675560569667598) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1153040260990173192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157438144) (lf 1153040265150922822) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 79724190736521) (lf 14227767374) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 1044925283906158628) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 127553281785876) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 1400995) (lf 9298113868637915480104) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 1071965573368102982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 130855037943876) (lf 6912794663) (lf 6912794663)) (lf 9664225296))) (node (node (node (lf 1409359877) (lf 954875276826345539) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 1130493675550572552) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 135249057988616) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 1153029269094957112) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1155085) (lf 112161460944936) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 891797948303196180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034163412) (lf 13959790604) (lf 15034163412) (lf 15034163412)) (node (lf 3178761) (lf 1108013065641574504) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 9297915704756752678942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 1071947981182058534) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 108861718052886) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 864785691287486508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 134154378502260) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542568) (lf 2097360) (lf 128108541542568) (lf 128108541542568)) (lf 11677319203))) (node (node (node (lf 11074183301) (lf 138548129792016) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 1130534357481406472) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117540287063797563540) (lf 9002758780282980319240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 9002902928456405270596) (lf 7852597305) (lf 7852597305))) (node (node (lf 918813498284261508) (lf 98967723868206) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986675349635222) (lf 1044920335768289302) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056403) (lf 13959806990) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 1153056759033544792) (lf 3391773) (lf 3391773))) (node (node (lf 1252047976952643590) (lf 86866653675550) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 141300197744825) (lf 1130533261190987832) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 2751782949) (lf 9298167914032467279916) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 1130537662458789992) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 17181818990) (lf 139104127639725) (lf 139104127639725)) (lf 15033172035))) (node (node (node (lf 10134560903) (lf 7084333429808762830864) (lf 10134560903) (lf 10134560903)) (node (lf 368681) (lf 891797947766325260) (lf 368681) (lf 368681)) (node (lf 119311441748167) (lf 8560181037701221892104) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 8781713136357328388164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87420906365063) (lf 12885491776) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564861) (lf 15570526312) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 7969876223440722624526) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 1302559) (lf 8264925063722461151272) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1130533261996294212) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 3825541129) (lf 1008901980485697582) (lf 3825541129) (lf 3825541129)) (node (lf 8707800064226900869260) (lf 140753998405750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 9002902910864219226148) (lf 7449731119) (lf 7449731119)) (lf 810740295393411107)))) (node (node (node (node (lf 1597573) (lf 1135002774548742190) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 138546787237960) (lf 11611234443) (lf 11611234443)) (node (lf 102158438002440724053245970) (lf 8559964864919107715080) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 140751448358950) (lf 8389566549) (lf 8389566549))) (node (node (lf 756683911430455428) (lf 10603790366) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93091568025198314593337380) (lf 1130512367651176462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401685) (lf 1153049057083326472) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 9003074066341757288518) (lf 3219847) (lf 3219847))) (node (node (lf 79724123619464) (lf 117661971955796) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389140541) (lf 1107975678689460260) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 8707601874500905631764) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162439)) (node (node (lf 88253503491431971867082756) (lf 6641611587432091074604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200121538) (lf 1107994370387132486) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257831) (lf 118760544075846) (lf 15638257831) (lf 15638257831)) (lf 89619861930000))) (node (node (node (lf 2483134469) (lf 86871082516496) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 882790748243132424) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771155) (lf 7305649318299359805448) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 1071971072872398904) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 123156577386536) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577405107) (lf 1044920335634071572) (lf 16577405107) (lf 16577405107)) (node (lf 680011) (lf 135249326424076) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 140753327751276) (lf 3326217) (lf 3326217))) (node (node (lf 5704687637) (lf 9297933719155262193694) (lf 5704687637) (lf 5704687637)) (node (lf 532543) (lf 1130538757541249062) (lf 532543) (lf 532543)) (node (lf 1153045214430691536) (lf 17181098006) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473749)) (node (node (lf 10846892702916925472774) (lf 1135001672419442732) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 17181573275) (lf 1663051) (lf 1663051)) (node (lf 15638233256) (lf 134154915053656) (lf 15638233256) (lf 15638233256)) (lf 12885426211))) (node (node (node (lf 1105927) (lf 711647910793822224) (lf 1105927) (lf 1105927)) (node (lf 1071952929991475342) (lf 1130538755527983112) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834291348) (lf 8560117987306438590472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825528) (lf 1062963874422947908) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1171471) (lf 11677581358) (lf 1171471) (lf 1171471)) (node (lf 35737953542185) (lf 16845668388) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 130851414065166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 1153055660595642472) (lf 3359007) (lf 3359007))) (node (node (lf 10671546503) (lf 9298167906335885885470) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231151800) (lf 1130537659237564472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 13959987236) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 3825541159) (lf 7896017207143898185774) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 140754334580840) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 6789149506826970382372) (lf 130307497500845) (lf 130307497500845)) (lf 16913031292))) (node (node (node (lf 11208351879) (lf 7084360451406527102992) (lf 11208351879) (lf 11208351879)) (node (lf 532521) (lf 1044920335097200652) (lf 532521) (lf 532521)) (node (lf 122610110881943) (lf 1153030365385375752) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513899808129212) (lf 972891882009591878) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 96217938911367) (lf 117660629778496) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056381) (lf 16846274670) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 1062963870799069198) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 10551960982613777367054) (lf 8264952085320225423400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 1107993270875504708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 17181229094) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 101716168335525) (lf 9298167915131978907694) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435743043599) (lf 8559919828922833928200) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040935598) (lf 1153049058962374692) (lf 16040935598) (lf 16040935598)) (lf 864785697394393132)))) (node (node (node (node (lf 1597575) (lf 105557948653632) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 9298167936022699835476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 101164197019656) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 8707908129171172032550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 92368641532038) (lf 117658348077086) (lf 92368641532038) (lf 92368641532038)) (node (lf 101716973625493) (lf 1044920335231418382) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 9003083039456151584776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 1044953874765250648) (lf 3326211) (lf 3326211))) (node (node (lf 114358941221000) (lf 138552827412566) (lf 114358941221000) (lf 114358941221000)) (node (lf 499757) (lf 891803996086911014) (lf 499757) (lf 499757)) (node (lf 123710025179345) (lf 1062963871201722388) (lf 123710025179345) (lf 123710025179345)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 8264925065921484406828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 118761215713368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 134153707094086) (lf 16577781959) (lf 16577781959)) (lf 963877532305375248))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 114359612276744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007239381) (lf 8781388844198808289288) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259798) (lf 1153051259327840312) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 81000834017446539126980612) (lf 105564659515436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577405095) (lf 1130537656821645332) (lf 16577405095) (lf 16577405095)) (node (lf 1810635) (lf 140751448145932) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 140753864622196) (lf 3293453) (lf 3293453))) (node (node (lf 98966046916740) (lf 8264925058224903012382) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581247) (lf 1130511270958104632) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 936856484699471894) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 11745435815) (lf 9298077842039919706156) (lf 11745435815) (lf 11745435815)) (node (lf 1053954476615417994) (lf 1130537661385048152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 1597512))) (node (node (node (lf 4764803079) (lf 756683907067609104) (lf 4764803079) (lf 4764803079)) (node (lf 3154485265) (lf 698139315498287116) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254295) (lf 8560172030501967134728) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 140751448604740) (lf 2072827) (lf 2072827))) (node (node (lf 25840603750411) (lf 105565196386356) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953526453) (lf 13154607172) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 7969732108252646506510) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 1153056760509939822) (lf 3522847) (lf 3522847))) (node (node (lf 963857191810515078) (lf 774711499716657192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 1130512371275055172) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 130852890460196) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 57728185999399) (lf 864786791201767470) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960662733) (lf 1099009161364930670) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 7231952429390097743908) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 864777994370547742))) (node (node (node (lf 13356032135) (lf 9297969740255699828752) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1130534357749841932) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1071971069651173384) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014103650366) (lf 1098992671576195142) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 783713206245908618) (lf 14227767368) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2056383) (lf 2097307) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 8781623034677966864398) (lf 6510338079) (lf 6510338079)) (lf 3391803)) (node (node (lf 999903581552459918) (lf 9298023796645367906344) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747289221) (lf 114362498113606) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845)) (lf 3539325)) (node (node (lf 128105521160359) (lf 1008905279020580916) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197523471) (lf 8559928836122088685576) (lf 61028197523471) (lf 61028197523471)) (node (lf 909417) (lf 936856485773213734) (lf 909417) (lf 909417)) (lf 94563235029036)))) (node (node (node (node (lf 1597587) (lf 1008911880586788928) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 698139315229851656) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 118756383326216) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 1153052357631524902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624254603) (lf 95668786282536) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 1130494775867523092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 7969633027961332547596) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 1108004269548552280) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 7084306415907579953182) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1130522264866586662) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1153049057888632852) (lf 141302345474265) (lf 141302345474265)) (lf 3391821)) (node (node (lf 99517145063557) (lf 810742496161595436) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745223) (lf 129756331991148) (lf 57730333745223) (lf 57730333745223)) (node (lf 860233) (lf 15570960488) (lf 860233) (lf 860233)) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 9664315408) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 1130531058946473992) (lf 7449468967) (lf 7449468967)) (node (lf 134705007206597) (lf 936839991085285384) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815065) (lf 7969885260326791331908) (lf 7986815065) (lf 7986815065))) (node (node (lf 112709673787525) (lf 116559775957036) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577257623) (lf 882790749182656534) (lf 16577257623) (lf 16577257623)) (node (lf 1827019) (lf 936830095883141134) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 1153049062452035672) (lf 3162391) (lf 3162391))) (node (node (lf 954862087049461892) (lf 8264952079822667284510) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564831) (lf 138002669436984) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 1062963871335940118) (lf 1925351) (lf 1925351)) (lf 3473755)) (node (node (lf 11745419399) (lf 1135001672419491884) (lf 11745419399) (lf 11745419399)) (node (lf 59928551661581) (lf 1130533264412213352) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389500973) (lf 134156257230956) (lf 8389500973) (lf 8389500973)) (lf 1597518))) (node (node (node (lf 2617434119) (lf 774698305577123856) (lf 2617434119) (lf 2617434119)) (node (lf 4362461201) (lf 747682759690207244) (lf 4362461201) (lf 4362461201)) (node (lf 65426780905495) (lf 9076680864566774104072) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037500) (lf 9002983993249698086980) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 81604190059559036492267526) (lf 116560312827956) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105565532881064) (lf 1704091) (lf 105565532881064) (lf 105565532881064)) (node (lf 761933) (lf 8560036925811680657422) (lf 761933) (lf 761933)) (lf 3260709)) (node (node (lf 156134677839884) (lf 9297933724652820332584) (lf 156134677839884) (lf 156134677839884)) (node (lf 680003) (lf 1130522266879852612) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 107763280150566) (lf 7852564549) (lf 7852564549)) (lf 3482023)) (node (node (lf 7046766629) (lf 963865983540854830) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 140753461534830) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 9002893903664964468772) (lf 1957999) (lf 1957999)) (lf 107212987547678))) (node (node (node (lf 9740061023700435124228) (lf 79170072281104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466515) (lf 1130538755796418572) (lf 1466515) (lf 1466515)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249042624) (lf 8707836089169320017990) (lf 17249042624) (lf 17249042624))) (node (node (lf 9346855575561) (lf 13690847308) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400987) (lf 828752501791981604) (lf 1400987) (lf 1400987)) (node (lf 778319) (lf 9076870019049658892302) (lf 778319) (lf 778319)) (lf 3408193)) (node (node (lf 352291) (lf 1134999473396187176) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 1044943975603830854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 13960249412) (lf 7449927751) (lf 7449927751)) (lf 3441023)) (node (node (lf 128104447385737) (lf 918839882200711232) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339913230) (lf 6124985639985762959368) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 7969885243834116915238) (lf 7986896979) (lf 7986896979)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 1106053) (lf 95668451000366) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 9298122889031309770816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15034097808) (lf 7231799291609604079624) (lf 15034097808) (lf 15034097808)) (node (lf 9224480056519836713138) (lf 1044949473900167206) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9740205152083120300036) (lf 95668115193886) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864357) (lf 747682759824424974) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 8707908112678497615880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 8781695123058330501190) (lf 3162371) (lf 3162371))) (node (node (lf 114908697059469) (lf 14362001486) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362575925) (lf 1062939682415673380) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 134150351650836) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 1466531) (lf 8265105207707556298792) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 1130534361642156102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 135253084520516) (lf 16040927463) (lf 16040927463)) (lf 878288798419763216))) (node (node (node (lf 2483101701) (lf 1135019269370642508) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 747682759421771784) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 17180983304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513849524) (lf 8707755016679445807160) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5167489035) (lf 11274928168) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424645268) (lf 1130512368053829652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 118756651761676) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 140753059315816) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 6641602572536254922782) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1098969578946330662) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 13959872534) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457359)) (node (node (lf 8412526037914533249156) (lf 8265006130714777223212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 138005085552756) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542568) (lf 127557845188696) (lf 128108541542568) (lf 128108541542568)) (lf 11678277678))) (node (node (node (lf 13221666949) (lf 6198817656675055681552) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1098963530357309448) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 1153012773199069192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 1153030369411907652) (lf 7852466233) (lf 7852466233))) (node (node (lf 918828891648401546) (lf 105564793733166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974287171734) (lf 1071941933532561430) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1728667) (lf 118756785979406) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 9003074085033454960744) (lf 3473693) (lf 3473693))) (node (node (lf 10671546515) (lf 954849988058873886) (lf 10671546515) (lf 10671546515)) (node (lf 141300197728441) (lf 1071957876786708536) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 101166076067876) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 31338833174565) (lf 810743595270570030) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323595) (lf 1108013062084804712) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 135256305746036) (lf 130307900154029) (lf 130307900154029)) (lf 15033983072))) (node (node (node (lf 11208302727) (lf 783705504831881232) (lf 11208302727) (lf 11208302727)) (node (lf 4362444817) (lf 1130512367516958732) (lf 4362444817) (lf 4362444817)) (node (lf 119311441748119) (lf 8707754990291166740488) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131228) (lf 9003074065242245660740) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96216999387271) (lf 112163071557696) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548467) (lf 16846225512) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 936857583674245134) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 1288081172555022350) (lf 7084360464600666636328) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1613893) (lf 1071964473856475204) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 129753513033766) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 7046897705) (lf 1135002771931119662) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 140754334695542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040935654) (lf 8560262117887677497380) (lf 16040935654) (lf 16040935654)) (lf 810740296400142376)))) (node (node (node (node (lf 1138823) (lf 1135014320159031342) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 1135023662652096584) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 8707538817509052563464) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 8560262118987189125158) (lf 8389566517) (lf 8389566517))) (node (node (lf 79174032212100) (lf 112160789856286) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973740197) (lf 114359612325902) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 8781713103371979554824) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 1153051260267364422) (lf 3227907) (lf 3227907))) (node (node (lf 936828446616682632) (lf 123159530176596) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074925) (lf 140748495478820) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 936856484565254164) (lf 193520556818524) (lf 193520556818524)) (lf 3211591)) (node (node (lf 88255274414894044227608610) (lf 7084333445201925619756) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117661100425350) (lf 1130538759688732742) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577847527) (lf 127556637229126) (lf 16577847527) (lf 16577847527)) (lf 107212047974416))) (node (node (node (lf 4630618117) (lf 92368640737296) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 1130511267736879112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311307530389) (lf 7969732104954111623176) (lf 119311307530389) (lf 119311307530389)) (node (lf 974935) (lf 140751448506424) (lf 974935) (lf 974935))) (node (node (lf 3020005381) (lf 138549740404776) (lf 3020005381) (lf 3020005381)) (node (lf 12819308711) (lf 1130531059751780372) (lf 12819308711) (lf 12819308711)) (node (lf 1558297154291384394) (lf 17181016076) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3178765) (lf 1099009164921700462) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645083369476) (lf 7084333437505344225310) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243487) (lf 140748629696550) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 8560027923010472411158) (lf 843877) (lf 843877)) (lf 3539285)) (node (node (lf 88859811084653856798556166) (lf 7822338316140471222316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 1044953871208480856) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 135254426697816) (lf 1925227) (lf 1925227)) (lf 12886237248))) (node (node (node (lf 1006706695) (lf 6346436645261274316816) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 140747891343368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 1071971073677705284) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 25840603766799) (lf 117659421818926) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362543157) (lf 11141341222) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 135249460641806) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 1153056760107286632) (lf 3408159) (lf 3408159))) (node (node (lf 118208171532423) (lf 6420241649148895789096) (lf 118208171532423) (lf 118208171532423)) (node (lf 140750441922748) (lf 1130538758749208632) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 118758262374436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)) (node (node (lf 2751782921) (lf 8264952088618760306734) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301381) (lf 1071986464089030764) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 7969741127546529169444) (lf 139104127393965) (lf 139104127393965)) (lf 878296495940796446))) (node (node (node (lf 13355835527) (lf 810727102596153360) (lf 13355835527) (lf 13355835527)) (node (lf 335889) (lf 1130531059214909452) (lf 335889) (lf 335889)) (node (lf 135804250415303) (lf 972891877848842248) (lf 135804250415303) (lf 135804250415303)) (node (lf 9335178535360133824700) (lf 1044949476047650886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6420178585566483398790) (lf 123158187999296) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564851) (lf 16846323828) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1071971070053826574) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 855771350710796430) (lf 9297969753449839362088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 1130538759554515012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 108863999754296) (lf 15906676901) (lf 15906676901)) (lf 3441021)) (node (node (lf 92919941079177) (lf 8265006135112823734324) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 78074452492296) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040902830) (lf 1153051257985663012) (lf 16040902830) (lf 16040902830)) (lf 107213927022636)))) (node (node (node (node (lf 1204363) (lf 107215269199936) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 698134917183275016) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 107761266884616) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 9076843010646034153510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 92368641532036) (lf 123155906297886) (lf 92368641532036) (lf 92368641532036)) (node (lf 134702591025317) (lf 1071941932995690510) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 1153052355618258952) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 1062968273274765400) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 1130512369261789222) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 140751448211476) (lf 141302345490649) (lf 141302345490649)) (lf 3375433)) (node (node (lf 99517413531813) (lf 7084360466799689891884) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 138003206504536) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 135253218738246) (lf 16577781927) (lf 16577781927)) (lf 1008913528579162128))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 138002669043720) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510599237781) (lf 9002749773083725561864) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913385) (lf 9003083065844430651448) (lf 7986913385) (lf 7986913385))) (node (node (lf 95117487743115) (lf 11543314476) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577405079) (lf 140754333892628) (lf 16577405079) (lf 16577405079)) (node (lf 2056413) (lf 8560262104693537964044) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 140753998839926) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 9297942726354516951070) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575599) (lf 891813891691561016) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 936857584211116054) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 96218610196615) (lf 954857684640317484) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679437) (lf 1130538760896692312) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819)) (lf 13690830915))) (node (node (node (lf 1543626759) (lf 756683907470262288) (lf 1543626759) (lf 1543626759)) (node (lf 385069) (lf 698140415009931276) (lf 385069) (lf 385069)) (node (lf 65426781003847) (lf 8707745983091911983112) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056435) (lf 8560262135479863541828) (lf 2056435) (lf 2056435))) (node (node (lf 43432789794827) (lf 12080185396) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622761) (lf 16845930564) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 8560027918612425900046) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 1153056760912593012) (lf 3178789) (lf 3178789))) (node (node (lf 1302683) (lf 7527046293573482151976) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 114362363895876) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 135250937036836) (lf 7047258149) (lf 7047258149)) (lf 3375473)) (node (node (lf 57727112241161) (lf 7896071250339426730030) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301325) (lf 1130537662861443182) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930401964) (lf 8560118002699601379364) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 86866250981406))) (node (node (node (lf 7305658333200028598407) (lf 864770298124697616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482931) (lf 1098963530625744908) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 1098992667415445512) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720439936224313406) (lf 1107999870830952518) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 783713206245908614) (lf 14362001480) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466539) (lf 2097403) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 1153040261392826382) (lf 6376054863) (lf 6376054863)) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 954855485617012776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964839618) (lf 138002669551686) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 134152767569976) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 128104447402121) (lf 1135006070466002996) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879339946054) (lf 8707502788712033533960) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 893033) (lf 8707745999584586399782) (lf 893033) (lf 893033)) (lf 107213927071788)))) (node (node (node (node (lf 7158066364012550996100) (lf 13086867528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 10402988040) (lf 7315234829) (lf 7315234829)) (node (lf 64327403610181) (lf 127552476479496) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 936856486981173304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11476787339) (lf 98967321215016) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 828747553519894548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687700) (lf 90169349013516) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 140751985573976) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 756691603649003550) (lf 14161191059) (lf 14161191059)) (node (lf 16980123837) (lf 1044926383417786406) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 9003083046053221351444) (lf 141302345474257) (lf 141302345474257)) (lf 3457357)) (node (node (lf 125906229502117) (lf 7822230229749414133804) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 138004548681836) (lf 48933166964745) (lf 48933166964745)) (node (lf 860201) (lf 15839395948) (lf 860201) (lf 860201)) (lf 11543085091))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 1062934733338279944) (lf 7449468943) (lf 7449468943)) (node (lf 121510330671253) (lf 7969741112153366380552) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815033) (lf 8560181070686570725444) (lf 7986815033) (lf 7986815033))) (node (node (lf 112711552868493) (lf 117659287601196) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096216887446) (lf 1130511268676403222) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056415) (lf 91268994875406) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 8781713147352444665944) (lf 3211543) (lf 3211543))) (node (node (lf 116560313360516) (lf 9297969747952281223198) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819226783) (lf 1130522266074546232) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1107999867609726998) (lf 1990887) (lf 1990887)) (lf 3490139)) (node (node (lf 15503581351) (lf 7896161321232462676012) (lf 15503581351) (lf 15503581351)) (node (lf 12249124504285601153092) (lf 1071984265065775208) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 135255768875116) (lf 7315497005) (lf 7315497005)) (lf 14227767363))) (node (node (node (lf 4764917767) (lf 774698305979777040) (lf 4764917767) (lf 4764917767)) (node (lf 532527) (lf 828747552983023628) (lf 532527) (lf 532527)) (node (lf 103367511432038939215151174) (lf 1153029265873731592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585662906428) (lf 1153040265016705092) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 81605370723237347941498886) (lf 117659824472116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 516157) (lf 2056400) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 1153012773601722382) (lf 1024093) (lf 1024093)) (lf 3309861)) (node (node (lf 156136825323532) (lf 7084333443002902364200) (lf 156136825323532) (lf 156136825323532)) (node (lf 1614019) (lf 1044942876092203076) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 108862791794726) (lf 7852564517) (lf 7852564517)) (lf 3252619)) (node (node (lf 31338833158153) (lf 1135002771931070510) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 140754334629998) (lf 130305886822541) (lf 130305886822541)) (node (lf 909391) (lf 1153029267752779812) (lf 909391) (lf 909391)) (lf 1135014319085289502))) (node (node (node (lf 9740205138888510980100) (lf 1134986279256653840) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1990835) (lf 140747891376140) (lf 1990835) (lf 1990835)) (node (lf 9076798002144061571270) (lf 8707836055084459556872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304157438144) (lf 8781623065464292442182) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1140973581) (lf 117661435084876) (lf 1140973581) (lf 1140973581)) (node (lf 2056363) (lf 882795697320525860) (lf 2056363) (lf 2056363)) (node (lf 6375989279) (lf 1153052356020912142) (lf 6375989279) (lf 6375989279)) (lf 3522881)) (node (node (lf 417827) (lf 9298077839840896450600) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 1130531063107223622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 118760409858116) (lf 7449927719) (lf 7449927719)) (lf 3473791)) (node (node (lf 128105521160329) (lf 105558351347776) (lf 128105521160329) (lf 128105521160329)) (node (lf 123709085556881) (lf 7305577260705321746440) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 8560181054193896308774) (lf 16577896691) (lf 16577896691)) (lf 864786796906020910))))) (node (node (node (node (node (lf 1138821) (lf 95662746656814) (lf 1138821) (lf 1138821)) (node (lf 1044936279962452104) (lf 9298167925027583557696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123159329734800) (lf 936831194992132104) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007157) (lf 1062963872409681958) (lf 2007157) (lf 2007157))) (node (node (lf 92918464454791) (lf 98966650126366) (lf 92918464454791) (lf 92918464454791)) (node (lf 64325255864341) (lf 882790748645785614) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 8781695088973470040072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1153049061244076102) (lf 3187075) (lf 3187075))) (node (node (lf 114908697059465) (lf 15033172046) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362575917) (lf 1071946881670430756) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 135249863294996) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 1351717) (lf 9298122875837170237480) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1098987171132375110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 17181474884) (lf 16577798375) (lf 16577798375)) (lf 878296495001272336))) (node (node (node (lf 4630585349) (lf 123158389325902) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 1130494775062216712) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 6125057697579801018376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 1153030368606601272) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3020038157) (lf 116559507521576) (lf 3020038157) (lf 3020038157)) (node (lf 12416606375) (lf 114359612375060) (lf 12416606375) (lf 12416606375)) (node (lf 761939) (lf 127552744914956) (lf 761939) (lf 761939)) (node (lf 3227913) (lf 1071986467645800556) (lf 3227913) (lf 3227913))) (node (node (lf 3556941843) (lf 774706002561171486) (lf 3556941843) (lf 3556941843)) (node (lf 4362592303) (lf 1130537658029604902) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 118757322850326) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342675)) (node (node (lf 8412526040113556504708) (lf 94563235069996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 135253890130038) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542568) (lf 129756868477016) (lf 128108541542568) (lf 128108541542568)) (lf 13087653934))) (node (node (node (lf 13221798021) (lf 6346391609265000529936) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 1130537656016338952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 7231952413996934955016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 972891881875374148) (lf 7047159865) (lf 7047159865))) (node (node (lf 918828891447050372) (lf 11677532206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989973884518550) (lf 1130537656955863062) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2056395) (lf 127552879132686) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 1153051262549065832) (lf 3490077) (lf 3490077))) (node (node (lf 118208171532435) (lf 1134993975838048286) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115624304824) (lf 1130534360702631992) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 107763145932836) (lf 1925283) (lf 1925283)) (lf 3473761)) (node (node (lf 22542605918217) (lf 810743595673223214) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 1130538761970434152) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 17181868148) (lf 139104127590605) (lf 139104127590605)) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 783705505234534416) (lf 13355786375) (lf 13355786375)) (node (lf 532525) (lf 114359612309516) (lf 532525) (lf 532525)) (node (lf 122610110881991) (lf 8781541966586139164680) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131196) (lf 1153051260133146692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 96217938927759) (lf 12885540928) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548459) (lf 15838961772) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 7969885230639977381902) (lf 16980353237) (lf 16980353237)) (lf 3260711)) (node (node (lf 1288081174635470870) (lf 810740296735686696) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 46734412161093) (lf 1098986071620747332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 130853024677926) (lf 15638241445) (lf 15638241445)) (lf 3375485)) (node (node (lf 7046766601) (lf 8265105211006091182126) (lf 7046766601) (lf 7046766601)) (node (lf 8707854107422429315212) (lf 76974940848136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 1153040262869221412) (lf 131407344877742) (lf 131407344877742)) (lf 783720904101576748)))) (node (node (node (node (lf 1204359) (lf 1008913530995081268) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 9298167931624653324364) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 90169080578056) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 8781623047872106397734) (lf 7852433461) (lf 7852433461))) (node (node (lf 756683911430455428) (lf 10603839518) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 134702322573461) (lf 138002669092878) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288983) (lf 9003074032256896827400) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 1153052359779008582) (lf 3260675) (lf 3260675))) (node (node (lf 114358941237388) (lf 138552693194836) (lf 114358941237388) (lf 114358941237388)) (node (lf 499765) (lf 882796796832153638) (lf 499765) (lf 499765)) (node (lf 193520556818520) (lf 936857584076898324) (lf 193520556818520) (lf 193520556818520)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 783720897994670124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457193447558) (lf 140750777180230) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 129755660517446) (lf 16040911047) (lf 16040911047)) (lf 918841536031588368))) (node (node (node (lf 2483200005) (lf 94567664025616) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 891797947497889800) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470319301) (lf 8560027915313891016712) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 8707836081472738623544) (lf 16577880279) (lf 16577880279))) (node (node (lf 5167489029) (lf 95669054717996) (lf 5167489029) (lf 5167489029)) (node (lf 16577454265) (lf 1071941933398343700) (lf 16577454265) (lf 16577454265)) (node (lf 1827037) (lf 936838891842076684) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 1108016364176457838) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 783713201413275678) (lf 117110136283283) (lf 117110136283283)) (node (lf 516143) (lf 140754334040102) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 936839992024809494) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215)) (node (node (lf 10847144904496058220550) (lf 7896125292435443646508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772262603) (lf 1130531064315183192) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 17181638744) (lf 7449976939) (lf 7449976939)) (lf 589859))) (node (node (node (lf 1543577607) (lf 6420223621556246741008) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 140754333794312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 936856483759947784) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338057388088) (lf 1098992671441977412) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 43432789811215) (lf 123156980039726) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639465) (lf 16845684774) (lf 3825639465) (lf 3825639465)) (node (lf 8389402717) (lf 17181032462) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 1153052362329145452) (lf 3473695) (lf 3473695))) (node (node (lf 14429708439) (lf 6641602578033813061672) (lf 14429708439) (lf 14429708439)) (node (lf 140750441922744) (lf 140754334187576) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 127554355527716) (lf 1876069) (lf 1876069)) (lf 3162467)) (node (node (lf 7046766631) (lf 864786790799114286) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323589) (lf 1130534364192292972) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 8560036937906308562980) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 783715955963707422))) (node (node (node (lf 11208417415) (lf 810727102998806544) (lf 11208417415) (lf 11208417415)) (node (lf 532497) (lf 1062934733606715404) (lf 532497) (lf 532497)) (node (lf 119311441649815) (lf 1044949471886901256) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 1062963874557165638) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 711647915559436422) (lf 138551351017536) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564843) (lf 16510050422) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 1098992667818098702) (lf 6510338127) (lf 6510338127)) (lf 3424565)) (node (node (lf 999886538786652302) (lf 864783492264230952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943859833552900) (lf 140750642962500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 13960151096) (lf 16443547845) (lf 16443547845)) (lf 3473789)) (node (node (lf 128104447402149) (lf 98961281581108) (lf 128104447402149) (lf 128104447402149)) (node (lf 61029271330887) (lf 6051171642093026263048) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407344877742) (lf 8560118003799113007142) (lf 131407344877742) (lf 131407344877742)) (lf 918828892922937388)))) (node (node (node (node (lf 1335435) (lf 105558351306816) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 698136016694919176) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 108860778528776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 1153049059096592422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1006739467) (lf 138549069316126) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1130534357884059662) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 1153056753664835592) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 1071975472529522776) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 6346436652957855711262) (lf 1543675923) (lf 1543675923)) (node (lf 1024061) (lf 114360350629926) (lf 1024061) (lf 1024061)) (node (lf 141302345490641) (lf 8707908119275567382548) (lf 141302345490641) (lf 141302345490641)) (lf 3457353)) (node (node (lf 95119098552453) (lf 810742495758942252) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 127557308735592) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 17181491270) (lf 15503777959) (lf 15503777959)) (lf 1134996725959720976))) (node (node (node (lf 10000343173) (lf 9664266256) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1130522262853320712) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 1153011673687425032) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913369) (lf 1153052358839484472) (lf 7986913369) (lf 7986913369))) (node (node (lf 112709673787531) (lf 112161729380396) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577355943) (lf 747682760361295894) (lf 16577355943) (lf 16577355943)) (node (lf 1810587) (lf 1153040261258608652) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 8707908156658962727000) (lf 3244303) (lf 3244303))) (node (node (lf 116560313360530) (lf 810734799177547806) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575583) (lf 1130512370469748792) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1153030366324899862) (lf 1876163) (lf 1876163)) (lf 3391835)) (node (node (lf 127005338443943) (lf 963864884029276204) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 140751985139800) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 135255500439656) (lf 1941613) (lf 1941613)) (lf 13691805772))) (node (node (node (lf 2617368583) (lf 6420241635954756255760) (lf 2617368583) (lf 2617368583)) (node (lf 3154452497) (lf 10403020812) (lf 3154452497) (lf 3154452497)) (node (lf 47834326425623) (lf 8781532959386884407304) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056427) (lf 8707836088069808390212) (lf 2056427) (lf 2056427))) (node (node (lf 43432789794823) (lf 112162266251316) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953526441) (lf 13288824902) (lf 12953526441) (lf 12953526441)) (node (lf 761941) (lf 8781388847497343172622) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 1269907) (lf 7895981175048344272936) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 138002669535300) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 17181212708) (lf 7315693637) (lf 7315693637)) (lf 3408241)) (node (node (lf 3825541157) (lf 8265006131814288850990) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 1108016360619688046) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1153022670682914852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918841536971112478))) (node (node (node (lf 1122313) (lf 8265006115321614434320) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 1130537656284774412) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 1107999866670202888) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224555201) (lf 140751448621126) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 783713206178758790) (lf 15033172040) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466523) (lf 747687708499165220) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 8781695092272004923406) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 303139) (lf 963862685005971496) (lf 303139) (lf 303139)) (node (lf 954875284410613892) (lf 972886381565771846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274567) (lf 135252279214136) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 101716168319113) (lf 8265096207105371308084) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920480632667160590) (lf 9002650693891923230728) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 202317522370664) (lf 8781532975879558823974) (lf 202317522370664) (lf 202317522370664)) (lf 1008900885470511148)))) (node (node (node (node (lf 1089541) (lf 116561319460936) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 16845438984) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 129751499767816) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 8707746009480191049784) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13624270987) (lf 105564391079976) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 882790749048438804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564376788) (lf 107761535320076) (lf 14564376788) (lf 14564376788)) (node (lf 3547567) (lf 1062977069367787624) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 756691604051656734) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 1130531060959739942) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 1153052356423565332) (lf 141302345441489) (lf 141302345441489)) (lf 3490125)) (node (node (lf 6641602578041397330052) (lf 8264952087519248678956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 130855843618926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 15973613678) (lf 7047028777) (lf 7047028777)) (lf 11544059948))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1130533257969762312) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 8560036922513145774088) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 8707755023276515573828) (lf 7986683961) (lf 7986683961))) (node (node (lf 112711552835717) (lf 123156845821996) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287270054) (lf 891797948437413910) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826971) (lf 107761669537806) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 9003074076237361938520) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 864777994706092062) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1044936279022436408) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1153040261929697302) (lf 1892547) (lf 1892547)) (lf 3539291)) (node (node (lf 8486285992611741450374) (lf 8265105209906579554348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052438445024641036) (lf 1130534363923857512) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 17181802604) (lf 68726792233005) (lf 68726792233005)) (lf 14362001475))) (node (node (node (lf 4765048839) (lf 7822194185559232315408) (lf 4765048839) (lf 4765048839)) (node (lf 385041) (lf 882790748511567884) (lf 385041) (lf 385041)) (node (lf 103367511432038939215151126) (lf 936857583271591944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585126035516) (lf 8707908145663846449220) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 87420906365067) (lf 123157382692916) (lf 87420906365067) (lf 87420906365067)) (node (lf 516147) (lf 14496784472) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1153022669206519822) (lf 15101305045) (lf 15101305045)) (lf 3326245)) (node (node (lf 156136825651220) (lf 783718698971414568) (lf 156136825651220) (lf 156136825651220)) (node (lf 1630403) (lf 1130531062973005892) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 13960003622) (lf 6778560549) (lf 6778560549)) (lf 3424633)) (node (node (lf 57728185999397) (lf 8265060175009817395246) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132676) (lf 1130538762775740532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 7969885242734605287460) (lf 909359) (lf 909359)) (lf 878296496611885096))) (node (node (node (lf 79791760605864921497911300) (lf 9298113855443775946768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 698140415144149006) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8781623031379431981064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304157438144) (lf 9002983994349209714758) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1140973577) (lf 123158993305676) (lf 1140973577) (lf 1140973577)) (node (lf 2056347) (lf 891802896575283236) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 8707538824106122330132) (lf 778271) (lf 778271)) (lf 3547567)) (node (node (lf 1351843) (lf 1008898681950814248) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1062958374113345606) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 127556503011396) (lf 7986798663) (lf 7986798663)) (lf 3506559)) (node (node (lf 828755251310133384) (lf 8265060184905422045248) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15034097868) (lf 936830095480487944) (lf 15034097868) (lf 15034097868)) (node (lf 16443662515) (lf 8707755006783841157158) (lf 16443662515) (lf 16443662515)) (lf 107214061240366))))))
set_option maxRecDepth 524288 in
private def p26491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ea7f0c3390579152e2a5801c9fbf14c429985e699db03442f08cec851f0a3c099418f82ee00ac10f818e9fbb194c33e4fdb866a3d727ecc0f104160264119452b85de08b21bec35d09be13841be45298a5612bc2944fd78a62179a7eac633057611fa7e9c2b508fd3f4628185229f9f02640614fcd82b2030a7e5c40f0c093f2604c80ee9f8f060c105801c9f4f014c7d34fc5866a0d1a7e1c2370bd13f062c1838386ae0e0a7dfc58f0bc93ef61ab805f07093eee028805f18d13ee613a83009f6f0ba417d822a9f6b06042c8854c9bfb01440298dfc9f6724fc3514fb18242119420b4faf85d2132a7d6c1f10b2201940df4fab8b221792439c2370bd521c67d588730c1621c27d5c60d0c1e21fa7d4c07f0daf1b5c7d0c7650d491bb63ae86ec8dc31b847d0807e9f4f0d5c1c18fa580fe3e8e3858fa18ec61a8a7cfc00f002a03ba7cec63517513e6e10482468e5310943b687610e511da61ae803b06f518062a686550c02132a370c1790dc11d7e2c285a2832705dc79e81928d2f1da434b87450a151a6634c875e86d70d541b54f998ec61c2a6a1cd431ac6070c6a74d4383b6073c6a14f9782ee063a7cac06301193e4e12385e89f2306d42f44f8f8622196a7c6c5850b413e2e35886d89f13187433440c9823204d2062c0c5000e0322335c32d01b205a22dfc6190c2615321a8c62d0cdd0d3e18a85bf0cbd05c60aa8170827b13a43354137826e002409e409586a20b8c1a74093812a0014049468b808a0dda344c0030d161a227c3c5b507650e4e03883929f0b14347c1c67308f73b943a1439386be11ec2c983929f0315941ba4f7f8ace3df60f785a4887715540c7439186be0e42217c42f0876132a7bdc27d06013de613a82be9eef00540a9438d86be0e327bac35d02fe011c00e4f73881a132a7b8c20904552a5e54b8a9509953dbe2b9804706f11c1e3a087069edb1d9436b438d88de0e3236fc5891ecd0e4623783908d2b1a5436f40a182b202827b5c09f01dd3da61af838c9ecf0d7c1c74f658b1e3d862cb82489ebf0d7c7b046d3832e007234fc6d30a1a1a7c3a646cb9ebe1b2a77fc5db04991b3e34d86ce8e4b3bfc3924f638b6217927b0c597071d3d7e3bb87429ebb08241264f5b89ca110a7accf470a193d5e1af859707251ac63ae86b08e431ddc39046b98ea61ae27aac4e107c13d4e27183211ea3194c3354f4f8eca1c0a7a6c6c30e891a6e34d87249e8f3bc43a247338e961cca79fc6990e613cf638387410db93cd627483e690eb0c6c79645ed82aa0564077411f87fa17b408f88750cee21d479a886504da09a44af8f45131d3cd619785df04be096443d887d10a613ec16c8f3490eb35d443a825f139d35d6137825d10c91b8637081ae9ae31834188865c934716c42e8491d8b1a17923bac20904911b1e2c385a08d43158c311853d0b4116ae2d586410c8635c22d5cd730c8a36922d4c5a90a6216aa16fcd751b56191c6da411f823e19dc2f683fd1e7e0b7c7a3469d8a7a150c2f2428b8a6214cc2f2427384e60a2a16fc8f11e9a0b7c16b834705ca1a7443e826913551a76790876703661a8415f87750c563cba16fc30f1e7a1374790860d09f617743b3876d0ee21a8434c869d0eea1bbc3638f2f0ce6058431582df06623d3c1a382e50582268c48e826d10953d3e164828b043222d27a6c30f063608241a382c905ae3cf426e8f210c1a1d9c3b687710d421a6434e87750dde1b1c0b080a30456061c14582df1e9713ec77c4f499db61dc27a3c86d04da09a44b389971e8b0c6c7a1c2d7068d3d060b0865f014616dc7964f3f823e0c642f68f3f068d1d563ba87770ea93cfe169811e9e7b21f4136897a9e771a843ba86729e7316142d447598d361d6278ac3131e293cde77287669e6b19cc4368f338ef23cc67788f209e5f13ec2ee866e9e470c6c1a34f21861e3c8a4d1c62d029e23d2408c2f504a11d3e0c181850601047e33d85ed07fa145c79088750e9e05540b8817301d203ac40a88110ca609a44d183230b9a08241168f2d060200fc08f801c9e430c241fe8f2f1e1a09ac1378f21059a13ec19585dd1dbb3b741a04f2f84de21ea796c20904613b7676e86729e570ec42654f2985ce0922793c653064617343364f258c6e18d46d24f2389ba183432e4f0b9e160d02790c3fd10da3c744294f1f8df61b0e3b586c29e3b0c7c10481951e360f5c1164f1b832a0c7c115478d86c20d8c265478b8f1a1e2c00e4f1986e6007278bc15f0cba049430384449e2b13742dd865e9e2709d4788c209063e0c02787c4dd02bd3c36133826f10b53c2e77886fa9e130b3446a4f0789ba1972782c5630b413c0e2b7837a9e031b5449fc7630dc117b61fe85ed067221ec432825d10ea0cdc425892f81b23baa2f6c33b067224ba2f5c5eb0a7617b2497c93f04be24ba49fc0f504be27623a7c9fd127e03d60678eea81e703cc00680f48dfb1a7c37e46878d0e1d3c2974eff8eb61df277ec5df1df713fc3394ef98bba19ca77bc11900393bd60aa81729de710342224ef18ed61da2777c6f91ddb1ddc3654eeb89fa177419886731dd305a4773c77f0da31d2c3684ee58eee1dd2771c3471dc30b9415f42d985b23b7e18c83469dbb1dd43bb86f89db71a743634ed989de143276bc4d10612057a288c3af07bd143e28884a50a1d) (q (ReplayFast.packedGroup 6 0x7540d643e387c612cc1f4475b8b06017c49f90370359180e122875a882b10543018122885b10d4216505d80ba4172850c3330691427e28586f30e891c3e02c84b1047a1c3a84ec2750535426e108854ca13318b448246b58b0a426206dc6b501b542662b085a2a12f138c332509589be110a849c4e107bd42462d8873aa11f04bc091508d8ab60db2845c23903591a3617182c681bb1a3406e50898076421e2b283788ebb08e43ae5045866e05b2811c58720891ade2c3902283cb07946ea81cf1b951a3635b868ca10b40541c250838976148a344c0970d11420621f8f02a0ff019c7b44b0195fe2c04265507985ea0b1a82dc6910dd140d624788f4a03715dc1c1500f80ae08e42bc81aca00f404c80f50058ac216823b0c0590b0608e43b08fc0a00315ac1bc4fd585163e327c4c69d20d51dde19d876b8a063bd23b2c28b0b411d8e2c28f628ebb03743ae81ac8ec31c4c37581ac83cb07940e58dce8eb716440df47518d72000a3a5c569201d1d262ca8fd48b57015c80042df8b560b7a3a0c35d20f11cfe026905a8e7b014480d473b86ba401a2bfc05f20690a3e1ab857e8237046c147443b82ee10ea39bc6531f110d4627b8350831b05dc0c6418b82ee062a0c8c17703210da61aa836886df0d541b741b182f206c20d5c17903550e161ab8384835b05e40d6438786ae0e1a37fc3a120091b2637f86c88deb1d2c37a471f8e961d2237bc74b0e3d1a4e37b86928d571bdc35546918e821a42388c7410e211ace3a086b28e3b1d6c38e47178eb61c5a377c7610ddd1bce3b586f28d1f1dac347471b8ed61c6a393c7770e4d1abe3b286ae8d0b1d8c342452f8ea214ba256c73f09591cd639d84ac8e4f1cd425646f58e7a12b2379c7370959102e393840a85c31bd4170468f8de60b82001c68f00051a3634680028d0b1a1400146918d22000a349c693000540363308569201941f62a185d0a0f7163c1c544b180b212c27fac49b1fe9407e02f901e854b0d7c1524fe982fe3fa27e5c6551f95063e2ac818e9f630d8c7d84fc180be3f027c3c3611f0d04f6329813c8cd713f4335468b86ba1a2a791c3351e450e36038838c9f030d747c0439180e20e427bfc58b1efd048e0ab81228c0b195430242138306084a0dfc181037d0ece1b083b2834f05fc0d341a582fe06920d0c17f0341068e0bf81a286ef0d741bb46698ca619a2333c6530ccd19963298664882f0d8c20b419f82fe067a0b7c15502dd05d60aa817482db05540b6466d8ca619b2783c3171e0d0de61ae837886eb0d741ba4f6f86ba3dba793c4e91e4d41e61e88378a0ef0bd417782be846b103423e422f845e0b9c11a50058062401283ac06720e7163c7b350318b62173a7d6c56b20613c4e19c8f12848706047d68241048641b2838c27f02711bae37b86eaa0df0ec41f2506d854e0c02835c58d0c6541a601d82c49f0b13c47c24731895a1cc422f50678116419600380f09fe3164c7f8500586aa154c802505d86ae417221ec0731ead10c621e8430a0c705e411f81ac86db0d541b641af82f206ba830c1790af206ba82fc0fb00fd3e862b48fa0a0bb11441c2501182f2404239cc4ad0e631cc43b08738a0b715e480d5059820201fa82bc5950c65032602280c8a0ab16c433085cea0a73ecc03d447388f211ca81dc071207510b621684caa0a316241c7c35f00ce0e3a35ac7630d691d4e029811708b61d4c80f504f806e0242826c437093d40862b2843920411bc63bb86f105c1412e2c48feea03705e40e6901aa093158404144b18af60fcc1c1444b806e0232223c4470962112a823c5630ebd0dee1ae837a8e1f037435b870ea08b169c29a8632a0870ccc15e82e5068d41062c581f520491aee3b186baa0630d74818503f852e04da81ec117028540ee2c48390a07314fc2a0801ca06f08dc078503586ae15fc80f9013a0261c42819c35f0ac240c602083dd06f10f6e1ed83cb099511ce23984ca857317fc18042b7856e0ae4180502f8b1240962b285a6810b05e40289024810716c42e9400181060004042502d86aa009c1b6502b8b0a17a2807d00f0cc2082478d85d8a0430d74810500ba016173a7d0c5fd0cc21882381cfa10e0540a60138484a04f05e4812c581035d408e2fe8632a04301141bd501f82f2160c0d7501d86ba15941bd501b847206b280cc005002615bc21b837a8e171c2c3b186a30101405e21c8134a02b3d3c38650138e821ba2235c46b08ca132a808c23b0359403e330900d8ba2402e2a18620890b0d542ad841d06d9120e24184b909093d7e0398f5ea013103424050078bfa15bc2a65005883e0db23b4c56f086e1da2781c35d1e0532be0128021195d15fe2bf845b07091aa63a086a8858b018c04842c385860bb416250038ac6169a7fec1791ff940060bc8239035a036c3aec6e50d6f1d7435b4fff800a054a7fec57900b606ba1c5c35f07151d4e0a186e70d7f1d4c35f4ffb83fa024a152c06d071d0a8615282e505413fe63388ff79dce059a7fac4df1fe714042914ff188da0e2a7f7c5650b413fb67f68fef1a9e07746b94fef83c207a46a24fed983a304c0ef8c0e9fd705fc01f819e8c530b444694625823204ca2ecc6290a6a18922eac5d90a6617527f4c573034d10c621884ca9fcf16c42f34fe58bfa188a0b9c2e905c6140c0b94fe389c6) (ReplayFast.packedGroup 6 0xf9c17d82f114de2f343ef8249164208ec05888028fbf07bc2f98bb88f9b2b9c17482fb046212dc264815902ae1e1c7ba83e702fe00740c391cd05e2470c12487cc8f0f473417482fb0462055c178815923aa47043f787e9049a09240c0801d0f0e1f7c51ec5f114e11f7e1ae83bb15a51e1e8e08a6f160a02a43c391c717362ee408387df03b228f23f4d1c102ae05643f491db0f9a2f34582823b1642060400e853f238e06fc5dc81c10fbd1f363f4815902aa03dc0ab815923b2060400e835d0f99476e3f4815902aa29c411e80f714a147068ed91c114dd47568e682e905f608c4264815705e212dc0ac83e706ba00740c0824923ae47643f491db23aa29ba8edc219043a2c128ecd1d9047a08e459151d9899212fc25b84c5150a08ec54b51d782b2055407b51d594b6294452c823904361fa28e7c15702b2473a8e9c15902aa03dc2f6823701f243228e8cfb300fd473e0d1817f0a6e00728e6c15702b2473400e8b618a7e2d828e6c5410a8e17923fac32906811fbe0ab81590fde1fc400e47cd82aa1fd43f887cd01b22a1c1dd8a50a397472c0e181d91449472e57b81cd144147268e481db039e2bda8e4cb0303862c728e2c1070bd92dfe08380ec96c315142f247df86ba2d842af8219005a0d7c5bf87df03ea28f41cc91c4a38f0d7c5bf835d16c20e5c3f651c580a6441a8e1c53706ba470c10e87f107762bf40d181ef0bea2d728e1ca59034607bc2fa8a6a8fd3055c0ac87e90fce00728e0c21b14b11cde27383210e6d46fe14a81a0a37b02c40b051bb83060604123414d828e053400e51b986ba0d841ef461b899a0f0230ac6150c3615328dbc33b0a0a053c0b851b58a7a14c431351b38676052c0b651b189a246ac7a6850aa35f13bc8d6c4d123563d3428651ab8626029c0b051a99c9231bc1cc8e6ca34f032c0875197810e0442127c331232d092e12782ef049545fe27c917ea34b0ce48d1c1b3234341dc124445f8c5a117a506c60d0c1e28328ccc4e32331048e2098122a33f0c747a8519d8b3a25ea8cdc31d0cee0d3277dc3311df53bf61968efca2c704948b151998cee3d4289bc4d90cbd0a5e14b86228c9b193489b8670a32f3b9c0b54eff81963bfa8cac56d034144b626f912ca32706cc12451918b1a179a8c7c1a10ae215b4336518d9dca3d2a1a7c4d9069d0f061d683c088bf1024245845ea317127c8c4c5010a4d45ae27b916aa30f18b48c2c32b0ce1460e3b9913ca30313e4772917f866245aa8bec3fd09c2148a8b9c0b922e545ee7728ef989fa0cc477c5179832a0a6a8bbc58b0b4145d62ef8672a2e702d400e508387fa02f42e690828def15ac1bd43bd8dee0ef23aac7550bed45c61d683f98bba0fe28b7c1bb01ca091a8b6c10904611cb6364872ca2d718b43385169845615b40d25167862e13742db865ea2cb0c6c89a447f881a11fa8b1c607053d45861d683f8a107420c1f2515f89b216e48aec3170cbd192e2ce864aa2b701ac00e5159880214a28abc06101ed45560878113045601840fb912689ab13546b85153863a44d2897c33d225d4546247850ea29f0cc47748670a29b164c1c5514b8e4a0fd28a4c0a30b6e08c28a3c5e30ce534860958d20a28b14ec2d051439de235c28a0c6730e4a0fe2295c52b068d44fe26a860b0cb944f63058f06a2773cdc32e51398c9a44de34c877aa26b0cd41a65133866a0932215c42b099544c625c8440a25b1404896512f81ce1daa896c49b0a4944ae073824ca2531c74362512780720242399c7330efd1bde37b8770a24b0ecc26551058086441276fc33305a63b7a891c043033d4486198816b0ce2447e09f862b058144760d98246a2370b5c2d451198ace068288bc0711ed144562af90bca22720ec41880d91055444601c81a2a21f075c85e4e658ac61594732510d809a03fc03d510ba1761b5c0004ef780d23bda884c5830359441e85e81011f51441608e8132a20700940808fa921d544060808000a1ff01b4839508d8846423287ec3f90e6b1a6c39a50fb8ae61d02301c06b0c0543e62bc804d0d460a0e49f81ae83170a0c0c550e78ae6439a87bc6d70321436e02190da8967157c25950f58a0a3bd2879c5670ebd43c6021857105320692877c04106ed43b628f810b080543ae2aa90bca1d3009c040505f8042013482f50e7808e0dea233c46708c6132a35cc6b9032143962a990dea1c710e434550e18aca1d02852c0472149420602290808e8301043a050df86da0dac269840907821c7439a50dd8aba42f2852c1ef214940462be9010a1b707e42b390d98526069286bc0730dbd43562be873ca19f0a1486750d380e21b7a868c55f06d5433e2ae8190a19b09d416050cb8b120a9235cc6b90259432603f8fb30359431e0e085a8a18b16242d350c38b16169a7d1c597037d01f67d1807ca183019404846858d0a1ab4059475b80c2040c04c875aa17f040c04650bd805608647cb50bb80620a0c0c850b980b606ba85bc571034942d62988f66a1670c7c79650b1817a0f8a4afc1cf0472257a857c567034542b6019855f21520a0c3848695032142ae02f8583202142a620f836ca14f076c1d0855f1f2e3cf41b650a58b16159c0df81a51e26068a851c573034941c617782308db715cc0d146b98d721b6a81bc2c9058512ce019836d0322106483843e98af2))) (q (q (ReplayFast.packedGroup 6 0x28e25b5c15902ae3dd48398b6b1f1a28e25b5cb6b07323e345bd4b6b9f1a2d7214bc61105f6055c1748159052e2c945b58b6f1eea08ac0414b6fa0e62dbc1d2839f15312dbe517839714552dae519815902ae0a5c5988f75164a079c1cf8a67195e352c5b990eb21fe1b7454686a922192cc651983a516a92cb62f98b6496530bec178815902aa03dc7b082a4852f0a5c592c5f315d12a46557903d158929be026804f15220e4453f46038be62e0a14bc603052e28745378101004218440f390731ec615d42c88b1300a2474c03f8a890d4624fc39f4a99a0e62d4214bca1d0c0629bc080802102b2055c7ba81e70aee014c03f86a31f324154226829702ae05547c48b6b051e054c55d4297943a0a5c56d860314de04040f380210aee3e9c029807f0d463e6482a84f50d4a3d3c2a9836d06d6134c20483b5076e2a6456f90ed15e52a662ed80cb21f929be0ac81571eea079c30885b714be009c2f98a7120e62a645378a630aee014c7d2905494df009c8398a9914de298a301cadb143a079c30885b705f60ba411585f30c062964538802520e6298c2bb8053153201fc3518f9920aa29bc52f80838ad6020a537c0530aee079c7d3807f09ea1a945378f4f14a20fac87246038be628740f38b250c06014c8818ac8964b41cc5744b0d879e10dc1ba4a9981f217b454c460383ce166426484bf096e131458091030be60144026804f17062c4c5448abf0c060ac41034b0b8202299a584c10114ad2a6607f810114a129f608985ec8e1f025c07e83f30e1d1abe2c68f62890b076c87542978c220bec0ab82e902b2121414b8a2b0ad63dd411585f3148216c43208a45149a19842e845fd8b1e3d8a041c3cf01050a5e0f384890c220bec0ab82e902b2191c320863b052e3dd411586af0bfa29d45a48b09220601441598b248d5f079c53c8b0b220617cc028804d17ae2ca45908a988bfb05640ab8f7506ba079c2fe8fa114fa2c3488185f300a22cb22fec15902ae3dd40f385fd14fa2c3435790ea8bfb19842b5835d02ae05642e885d50a8e3c6214bc4b7098a2cc45b38b6f052e2daa242c4890c220d9432386410c7617f40f384848bfb12dc2628a29148a293452482978ad23e842fe8661052e110a242c6110c7619043238489004e2e3c2428701127e17cc5e98bdb1f862e2c029808097172e2c5c35029a05216442c68b28a0532f5c2ca8b229f8740fc2c7859317ad2f6e02881ad04be01fa5e9c611171e17cc2ba8bd2971712fc2628b8b162617f43a44bd3a07e18425c7c0270c7619042a986a51e9e0db42f9848b17a615d42bb8579004e154c1b68419171e0d7c8144bd38be6009c2a986a51e9e0db420c8bd30d463e6482a8fc3171d2f4e5eb8bdb1f422f4a7e1c58f0b620d7c2f986a3127e1a947a78553205201447e181aca0ab014c1c2503f9ec64404538448583ce009c2a986ff06da121420c8ad12202294c81f8a74a053009c814836b06da0ed420c8be397c63d8c5e94be38ad22cb45eb905517c52cb62b485fd1f422f6c59690478b623ed25c7cb8b171e3e845c3407d80fa0a3a2a5c15702b215242a550398ad640961e78378979b014c5dcc1dd01012e6e0ab815920712e4e0ab815502a52dfe2b290c2960b1b5c03d46118c222b9a4adc04f00f51f3604b80fd01651e1e28f834c8c230ba417d82310f0e1f343088a1d12b600ec56984b7099200ec1f3821d077622da558c1fd0b51267656b839715c5256e50a803b007200dc8e085f514d6256c5298a5914be0ba425b82f7098a29d41518449133918463088a5694df014c0ac815501ee091452d81cd0b06474a308c611135b17d457146af8dba1aa4880461182021f343c3801f0c2215640ec90bd0dba1aa44d686af00a601ea357c1d90ab242f436e86a90202007c03d804d0d5d26b630881d90ab242f436e86a90f9a1e1c00f815902aa1b7c4d6910720be014c0288a89160a2c4a4d6c95b0b0a26b41cc839d14de3fbc5ac4a6f896e16142648fef07ce2dbc4d9c51f07fd26b625b82e90cda07642ac90bd0dba1c1c10e801f05f608c45c384c9096e3fbc1f38b5107760dbc30589b293332dcc1ce8b928d5f2a3487f8b728d4f16147f746118f9a08743c382e905f608c40ab81590d4e1abc7ba8043033607e44ad84b709920f9c17484c50cda11245378999136626b4308812b156129be1dd8b3116ce2a7c14385b913411abe10e82e905f608c425b895b0cda2c24357858500ee132425b8a6f1fde0f9a537c9b31fde18343058049133204c44d6495b8ac63e32401c70300fd1abe2c283bb1fde2bf2353c6a7043a01dc3e682e905f608c435791cb208e161426482e9096e19b44ad85b912aa40941f346afa1e61f32353c7cd0f0e0ba417d823114de1abc8798585037e08dc0f182c90202087417482f710061a9c82386ed053a09c4166894e8d5f1f340f786af164305640aa8b05848a03da357ca6f020208743c3801f1506352c04b8b210d4a1abc58280b29643078c00f910c960b01dc1da810b080129be2d481ef03e62bea51ec2f7098a0acc8df8604933b108c144899c9007040400f84c9097e12dc262910d00f62a0c02990cb16011fbe8eb810a8fd3013c81e47df82b205545bf47cd8be22ba23c3c2e905f608c40ab8159239a1e1c0bf8f75239e00743e687df043a28f23efc4b70992) (ReplayFast.packedGroup 6 0x32be01a808e97b7055c0ac818100e600725e9c55f00663ea47cb4b8f838e01fa5bbc93f03552d6627f8168967f2e7c8088b16964b13748ae499d9dde0d0240ac3a5074e2d623f6c0731f451e2e26e865e8ea32b8c0e78acc8c23055c80b4609839a079c58e412d8ea204b22a5c58f1fcd06fe03e8a5701fa04045408061143901f6308807d15b62c244ce82fb05d206fc304822b0332065c2e2817f03f62e6c2a5854d06be2c2c3d946098c2201f456d8b09133a055c1788159164a05fc2b6803903da07ec0d3801d06be182416c8b0b102a09943f6460986be2c240ab81590c122c2c3c5460985f60bc40838a81048e0b645858acd04721822592c61100fa2b6c5848ad300fa2b6c3088b09133a07040df8a57076a00b45648219222a1b6435887cd16492a9e019855f154e4452592d1c515011ffe1a3874a837f184403e81bf15b62c244ce8089080106fe0ab8159037e1f7e29b8539003906fe308807d15b62c244ce82fb02ae0ba40ac8b25003a15143ef81fb037d1f7e0ac8157164a00742a286110ba605640ab8b25003a0d7c5cd861100fa2b6c584899d05f60ba4178822b03da2cfc3ff8b51161e2ddc1248b650fbe08ec5c78a86967f0bec1788b3f06be2dec58e82fb05e209245de87df04762a4c5c7c3f310111ffe1af82fb05e22e3c12487df23b21ffc1cb8602971f2e6c5bbc2fb05e22cfe8e282471fcd2c9630882fb05d205fc2a381be961315ac01d9024933b2ddc17482fb00fa2cfc01c822b161216a45c78a5715a608644a9899d20e62c925c7c03915912dde03e8b3f00722c240ed8ac8967f024403e4b0b933a2b4a584c5a915c52a9e79e836a94fb17cc5384a458072473a51eca6b04322c0a0f1c1e314bd28a656481d715a1264626484bf096e131453182191601255e54982391639253e57b8239150516b62d8902a8a872e6c7b3429785f60bc44c841e384322bf20dfc22b0ba501f617d82f102b205542a18a3d14662dcc5858b09173e01f41248b1701ee08ec0868a8d07e6219a03ec543146628f45b98053148a2c2c5338297172e0bec0ab82e902b2060403e81bf0456352c10c894f03e62ce44ab81e3003a0d745aa83990b59078e02981e3008a0e645aa495796722a9c0c5cb050315253e6a5821916e601f42c584bf098a253c15882b3090e2b045d3845b12ad253e6a5821905d20bdc59c900317460a74142894e83c7086403f91070d4a157c7b68b55031628a20dfc543052e2e5c2c58b0905f60bc40f781bf14fa093203ec05302ae05640ec81e31a962ce47ba82b105662d545608ba7073201f2584c543052e2e3c5cb4a4582ae056452c8f750f0d29063818368947b0a5c36f8ae2945f08ac2ea4a2b80fe3ecc8084a29808a2a9a50dc05120a6404250bc10b109d150e14b854315c528560f18b3e8a87184417d82e90ac2150c11585a11736065c2d449a194b62c8c589870f1509264612491d68f0f00840138a5e8b4b162c4d045438c2216942a18b09147a18442b082fb05e21e1c8bb8248931f2b4c1cc8ad68fdf0ba417883468f0f28f430885a50a8615844c887ef23ae0ba4178898f10ca1e1c4e4c5890b411e1e17482f116d61e1c2024991a3ae042c3a5c74b04ba095442c498fa3b2162c0df81f3068d2586268875d9db245ec3a1474b90ae099c4314609931e099c4e745ad8abe441a2d2c561079e174c29d8fee8a8728f45208a150c22158417d815705e205644b085d10baa16b42a285470a7600743048543144a09242be91d7142e025c07e80570b4a1d740e081cb239646fc51445a587e61b7c5174543947a18442b08a1512c217542e885ad0a7605640ab85470a8a00743048a2b132216940ac81570c2215842e885470a8a00742a181ef009229343a581310c4526461da802d037e475c0f781f3142e2884514809701fa08642af910f13173e2c05946099456290417d82f11322182450b824d047a262a304c3b5219628bc2bd8609134307cc2d246098c1207bc5e94609945229142ad802d06aa0ba417b8a21053a05dc10c8285221e268436a86dd0d0e1c1c304836e9317291417482f7037e07bc0f98a2114520a7410c8285131526465158a450ab6290417d82e905e212dc17b84c5144a092411d91d7142e015c5bb80431322286c224829f139228a25bbca251442472c85e8a499e0240424c8c1f90b4925865158a410ac20bec17884b7098a2ddc5c98a25049208ec52481f9237e436c5228a1b0892108c4c8826312c129265148a4d0cc2291480285870c7229224e4c423050e27225e9c2e905ee44648e78043053d2e4e2c58f7c96ef29045bb9004971707cc2d44b77944215d42c58589144a472c517823b00be445478081ac947b2e3c51e4b6b96d60e741cc8b5896d72d441d18b7694b300940108a589643076488a4a3d8c222e2c041829714d628e45ae8021020228f45b58b03222a157c36e86a91726441c82f805115262c8458e4b93873241cc5bd4b6b947228f42b68b6b1ec615d42c785911bfa2c7403f86a323a624fc39e8a92947b16c40e081cd03b2078c58e8b03167e06042c8856d239e28f4005854c9717184414b82fb05d208ac5c58b8f14d615b45b58101004241cc5bd80531ec615d45cd858d0b22010c5e28b1d155607343a9807f15861a8c5c98f99089a41525c7c7630c212e2e14b86110ec6)) (q (ReplayFast.packedGroup 6 0x132425f84b7098a03fc2f98a97173e400c00285ec810701bc0f186030146072c573815900a615dc7d3807f0d4a1a8c7a78f6d1f320e142f986110c0a2d9404183dd08761abe10a80c68c0b13d42a9860506d5184627a80a3008200fc5b28b070aa64344302c3ad21bd15fe1148d4a87070f5c1ee8b5483c72b9c00f8027004a17cc041c15916ca020c58341b9820a17b2041c3dd00eb08a4063406f80fa01bc03581b91eb2072c03e806f00d606e457381e300ea020c1c1802114f90e0e03e804b039615e40df86e0810701f402581bf14d62c745de8021145501d603e8005010601d45418b7a80eb0e7c03a41b983c601f40028ae7070606e40418a7100ea2dea0dcc06f15ce16c403e806900d6078c02581bf039615fc0dc8a6316262afc010807f0d4624fc7fe41b9839606fc03e804b03c601bc035806915ce16c42bf86050d5e06e2302c1cb004201fc351893f1f32181455b887307d118160e5828f203e176c57390291ec515fe5bd8a6b163a2b0c01085830afe01fc5e286a31efa46421c1cae70b6201f4037806900d6078c0e583830c0a18445bd8b1d158615fc8c88bc48c23078c037838300fa01a40258005037e072c39d86e90d521c4403f87870042008c5318a5514a618442bb905d14d11cee0e581e300de0e0c3028ae70b6201f4034806b23221cec5898ffd157d1cee03e806f00d201ac0e58b17158215fc5d3460580fa01ac02582370c0a2dec589873b07d1181603e804b037e18145358b1d0042160c864460580fa012c0df86048e7701f402581bf0dd21aa403f802114ad18165338b17004247441f44383972e0e7c5b941b994d6295452d8a79073e15fa037c1e3037201bc5bd8a890396298c573807520be1a8c49f900f1626405c301407596e60e9450a8b5080df06e40f1807d009600140df81cb00ea0e7c2bb8a930706008403f8fa70d4a1a8c7a78f990e7601bc2f98a9480df01bc53f85db0c091cee03e806f15ce0fcc3029017158918160258011051e181452881a920522b9c5aa8b9f174e16c439d8ba30c860acc59c4a51835240a40028ae720723d8c5b24605835240a4573856d000a004c17b84c50aa60dac1b683b50832297c52881eb034a0a541598605208e2f5a52fd02915ce190c5f14a519ec62d121c1c577073e072c5738a5115a21a943518f4f1f320e0c1c283eb07e2299c81c878721ca297a549c07d000a2b9c5498787004240e45334a9380fa0e7c02581bf039601fc351893f1526407c5424a93873e01f402581bf039601fc351893f05e20bec12381cb073e403c2f589a08e1f154c1b5407580fa012c00281bf03962b9c5358a9300422a0c03f86a3127e01d4561806f163a160c39e4075952629ac03e81e300ee04fc03a8ae7000a2a0c3878bbd0b22255e7b18ae68373078c03e804b037e072c57382fb05e22964041807f0d4a3db44ab81b9132306ec123495796f6264421d8afe837301f44ab8077040606e40df804b0396296457381e3010601fc3518f9916062d7451e910314f92d767f38ae6960701f403b8203037201bc0df804b0396296457381e3010601fc3518f990d4a3db40088b0314d62a4c5619115220e1c3c1478b5d0aba2ef45e290911781020e7db807d000a020c1cf8a8394e22e5a041cb7b074a2dcc5a880830c0529c61cf839920722d7251eca8309622c1a50bc3f31f4d255e03b81bf0396285c7db81bf00ee042c51e41e3837e01f403b81cb05f60bc4039806d048e255c7db820303c604344278a3d84aa21320f1c07700fa01cc4ab820305e201b417d8247009600140e58ae70a9640e40f18b1d15ee296c51e8b0e83c701f402581e3177a2c1c5388b65147b0e9488141e394b23edc03e804b037e404437486a900fe409411f894d03c60e9451e495785e201f403682fb00e6091c038804b037e2b9c7c5854b0396255c8158a950be62a4a815cad10d4624fc7ac873f21aa2ef27accb1d0be62c8a4abc1cb15ce28543c3902512ae0e945878abb0e7e1ba4354895a92af1e1c5618b1d12ae3d62812ca93074a2a1a7c5c07d00e601b4038804b037e2a340e58ac114ce2c5c01082391eb32ddc351895a9e3301b45468b1715a208e478c4ad1a0be295a522cf590cbd28561e78f6e83972b9c0e090c703961824568875100fa01cc0e090c703962b443a8807d142a1824035806f05f612fc17884c503ce2dec5618a93204a2914159824d177a121c5e2823d1f1540965bd83f3177a405e2c88f6295a3079c0ec8b028397072c50e4a458b62431c0e082f7098a182450a81e703b22c0c2b6875100fa004c0028fb5034a0a541598604942b079c50a4751807e1d42514c0450c2128865148a21147128a65148b1d038e2c0a514c1d503c22bda510ca25039228823a8c56d0452068a0e5c1cb159a01943a881c100fa291451441cb8ea2072c568500387ae3f327e1c10300f93ea601a8090948b08a452247518ea23e96002803500f91f7e0ab81590fbd3e8e0ab81590a8a151c00e47518ea207047d080650b5247227d0c1c101213e2e22d89e08ea31d440e0856d034608a40e082fb05d2455404947519f16042403e8065038216a43a84f8b8382024a7bec2371ef91ae62ae82890d713df649f81ac9eeb07e48624f61839a08e48868f199f6606aa777cf011f2d37f617d82e902b2030c062803f0459) (ReplayFast.packedGroup 6 0xdac3028fad204201f40df804b070604340348b3f0dd21aa41f780210046294a1f7c95b15810e0e0aa80f310ce2a341f98b7286d72b9c00f8075027640e44c7420781f2400c0df41e397060e645b29039173d04ee57380ed000101d657380010ac227245738001003e078c03a90390276072c5a8820700fa06fc025807f0d4624fc1f784bf027612dc26484c515ce000400f81e320722d441038a6300ea06fc0e5807d009601fc3528f6d16422c04351893f0ac21ad45c1901117262c4a103c1cb15ce05641eb9003020a031c07c8a89045201341038afe83c704ec0f18ad6840f009403f86a51e9e05645e986af21a1078e1c1801f0002072c573835f17b640cc25882070bda03e40f18ad306be2f6c0ac8157003a05fc21f802700fe1a947a791d30a5a0dac1da80c7042a2f4c564443f887e2c3a103c35f003e2f6c1038051009a2a12103c2f106be007c5ed82fb048e12c47d1838300022b9c8198589039617a4103443f82b22bdc21f86af17a512c61c1800115ce40cc1af801f17b6072c17d82f1009601b412382070b123f9a103c20716aa2cfc01391d0887f2bdc5878025100643421c1c13b003e072c1c1807c87df01ac58990110ec62e0a1c1c04b00262dcc5ed8f188277007c000815707de008401183830f0e2964529902121b629a452e843f02760a64258443f80020e0c1f780210046294c3c3902114d2296486d8a5d087e12c63228a7487070fbc0128ac915ce007c1f7802702b208a41c180c680eb0094013815920721e1c57e83d700e90fbe029801f03962b9c0ac873d0e7e0fbc81c83d72006041406380f9042a08a403f86a31f3228f45e98a8709622d921f7c73f0e7a014c00f800103961bfc1f7820700fe1a8c7cc8a8d09622e7a1f7cae70e760604051815702b205540358fc9003a03e41ae8053039601fc3518f990d4a3d3c5cf8b551a9615ec868855f1f4e0e141d683ef21bd1cee0f787508dff014c17d82f102aa092437f80f301f201fc351893f0e751bfe54686ff162d1cfe000858512ad1ad62c285b105f60bc47c986b50b0a16c47c8807c8e7b2b9c000876300a6072c0df807f0d4624fc2b0873d22ee0dfc4d091d922111cf602981bf00fe1a8c49f807d00d61cee574901115991aee1b58f3d1f2d1abe1da86ae852f15ec39d401f95ce000400f806f8b16401200fc6bb00de2b9c00081cb0ec6001403e8041161e2c4c1cc801f16460a5c2bd8a850e7703fc50b46bb80de2b9c00081cb0d76180c3b181a9003e001414b8a8d0dff01440d480ff00fe1a8c370c93f167d180e002807d0ac2180a35dc00500fa01042b086050c070f5c802853b0ba602e4301460596aa0e645b9460387ae10022bfc55f21750f7609588328373001436f40ed8b124012037c0050dbe000603b81cb15ce01bc0008fad15c60e7c1d28b31102a0e0c5a880ed000a007c01e803f16de2a7c57e8b6516521554543804d01fe01ec50d86a50d462c3c7b686bb0b2e3d5c0c88391089a049c0a18aba81db0d7c0e58ae702b22f6c80180c7161e041410a82290af22a1c57e873d004a3c0421d408382fe00fc00e400195c601bc03b8ae702b2020c1af8001003e009c012802317b60e0c07680c70dc215fa000c08300de2b9c00083dd0c0606e41ee835f06fe2f6c0208a988c0701bc041800106be180c5ed80411659180e037808300020f740e58ae70c061b842f98b9e8c072c3c3018051150e03fc302807e8dc315ac3a04605a3b218121eecae70706072c002804b00e601b47e686e101f240e403f8b0f21f22a1a000c08300de072c57382fb05e2056400083dd000a012c03682470dc20f5c2a59003018e03e410a822900fe2f4c4a786048dc31bfc58b43dd8002020c0378ae707ba06e60dc8b1700a21b820dcc2fb05e2152c0dc82468dc315e437046ff951a03fc8e8873e8dc3072c57382fb05e2152c8e9824687bb000403781cb0c0647641ee804d0c0a184607f807e8c0b1a8c49f83e91eb10006041806f0002181403980ff07b918160399072840f03fc546400180de020c1af8bdb007a165c57380010be63d8c55740018396020c037807300021a943518f4f0d761bfc839807306be2f6c01f803d00ee0bec1788603049a1fb410382b10b2e29bc03985f3152211347ab460381960f762f984c9097e12dc2628a9703722e7a0f1c051159903b657e8a9f0ada1d4411481a705260812041c06f15ce020c076801f004e00941c18159018e08a47d68afc81db072c573815901da0f7407c80c320060304302821504521c240f18d4a87bb03b40e58ae70c06014c03f86a51e9e0f74302c3b50c210f760e5805300fe1a947b68f4f15ce028c0ac80c7042a08a421d83dd1a9640e457e460383962b9c0ac8b7307ae400c08280c715120854114804d15fe01fc36b843a81db2b9c2d881cb000a181430183b5017603b47a786118e1e0e0a302c03f000a072c10a80b901da3db421d8ac881db03b4352808081db05640aa805300a201345898a89048a03b2301c03f007a010405181cb018a03e430186a500fe014c028804f16a22a8c57f8b13157e154c88582b11669180e0e58ae71eda180c54f8afd0aaa06442e982890ad22d9a301cf4f15ce0f74551908d170e15a42e943dd8396014c2bb807f1f4e1a8c7cc86050709078e34a843a810701bc04180f915ce)))) (q (q (ReplayFast.packedGroup 6 0x2a644f950059e423cdc8b550038ac6168c29e86229ffb159c1174ff98d921dcc7904f0f9e621b325edc6c31de23c3c1438f0692d726245c9896b0c1a2f6a7fbc30f09ae04ac0af4ff19f9a26927a0c31709ba1b0c7788f4095af0cc456b4fe9950622fa5aacb551e922a127e6c60d15853f0e02390a29f6f0024007808a9f6b08c41168faf807e42da7d3c25f04da258a7d2c03f007a0a6a7d1c33d068d3e462ee84fb0c5a3b943374f8b86563d2a7bec00502693dce14f804305393d865b08fb49eb313fc19881668c3b0c8430e84e70cd92d661988b589eaf09945034f3b86e604c47ad44c189ca0f9c26084489e3f00ec1f14f1995be1be2788c3191f893bfe2ea8dbe9dd309bc13489a49dcf176c065824a9ccb15a42e84d59830606041244c3f9df60cc427f8ee8987315b42e84c378ac2168c609c53b0ba12f8e0a5814500392ca659486c097b72b0c4c44bd784da09a44ac4bd389ca3dca5e6c00501e12b7e27f833115bd2f164e1825313d52b7e7768ee515bd2a1e13a8a868427084c1804b6586622a62499cb6512650d2e1a5829c978315b44d14bbd84de269412989d687bf13941ef4ba792520cb44c94ba39db61dfa561cac315052e7e61c8c2703be30fa5cdc4c3096a110a587cb0f182635640ea8d7284af2e6c129825712b12e6e4b1826113252e5e340873697273b7c5c3c26f11d92e0e78f834096e73b7c3404b6f8d023d425b5c4fb22812d9e0308065048d2b0656088ec96cb03d44f1434b85da0d2a5aec62b027e3fe25aac3170dc12d463168a62968b0c5c7874b3f866213fc7fb8efa9673322c0ed8c36966b0e5c62f4b0d86622c32598cc45039e322a596c27505792ca627d8f3a95a30c5c5684b2382e201a477a4b218cf20d3258ec03501192c065808c44962f0c5c78786c923052c4e368877f12bd2c3e58781d303a23072587cd6303d23042551c06120cd0cb61968aa292b70c5c4ad4b0d8412091c3ba80cb0bb62c345ac4aa38bbe2a8c586cee71df52c1e27b8a68960718ac09f82c6960330dc0e48c8a95ff0c2c32e4afd9fba2bd257bc62b14c52b8e27d91468c9f167c3274adf92be447c0b34ad79df63bfc5ac4ad189ba197c566cf490e75256e77886c3063e13744ad873b0cbe0bd48a44ac98cae08341804aa389fe2a8a047c061011d2b160ab82771e2103ae26e83171586057a074c0eb01d12b0e7a48f06953f3bd404c8a9e95830b444554abf803203ba193c327065224ca55dc14d02e11fe617a82e7053903a6074801c8fef1fdc3fc854c936316ec4d84213875e0ec41094ab78e9e426c1804aaf807e42ba551c0cd02d108ce11982a2953f05c477a806901e1027604e82129533033c54bc4fd02d12a565798f12851b0a34180440f881e1102549c6fd06812a4627c8168951b0ca40b44a898df61b0c3704a8786760c02542c5b9226d2a0e26e91aa95033c5426e8f49235508ce17a823294ff08241164a7d83b2441a4e4c4e913911abe1cb86ae9437073450d4a7980a23d8253ac39d179929c60ed910294df138c8414a6b8066429a534c32f22e90e0e2ae838280ef01dc5cb4a6781ca465a531c4ff229d297e01890a894bb126481a4a5b80ae422a205c35b08152666189899892bf13fc4af473b862e1cea52cc03321a1295e02f910894ab15c48df4a538ac23992528c031211928f60e7900e94670d7c7f8428f80ba0a3a515c3370ed51aee2b686ba8db7011c36d4a1d863a466250bc0471fd1272632983cf07863ebc7a849a1899a14324ccc4db2379263e7b78fad0455257e198867092b70c5c26e86c31de2057c8b18f0692af06cc7f0494f89ae46aa370c4db0dc12196278850a902b13b4268850a825b025c014812c900713cc2868f850e86176c7768fdb019605a23ffc50b08f619c23f6c33922391e1e17a82e5032a08b239fc249049a02648ad473d861644fa39dc4dd02c11bfe2e6813c8dc302a40b0445588aa1bca35dc03f0452069a1ecc3c907b2132a35ac569208d1abe01385530aee020435286a31e9e3e641b6848b20a9181619d817087d301441f444b39e9e3db42594603807602422a1c0330abe0db2296c52d03ce073466d452d97e2073c5f944bf97e2070c5f7408382ae056404144b18ad2402a21fc66107df147c33c4383851206421b5c56b1619081e0028f6683c740647b341cb80d203da09dc0611f8504365698adf072a2b5a03ac55f0219000603a800100ce3e942a1401f817a173a000c001143a007c56d407796e60e5c5aa401f9f4a04ec00f8ae705f60bc45848077040e01f40328061048e072c0308a80839701945858acd12be08e404388648277007c571410d80661aea00fcae70ac245dc57385611f1a072c17d82f10492007c03a806123b204340f1813b037e0bec1748857109e07ec11541e3837e0ba417882150b52021c0fe87fe821b007c002807502b2043410a813b01810436573801f000a012c03a80771f5a043409dc0870b5104360e58ae702b203041148d4b16aa01bc37086d480ef0424801407580022872037c0330abe3e5a00fc00115ce01f400f80350c0628ca00fcae70ac22e6c2d0400195ce00040378ae700021d8c573801f00ea04ec086836b03c608ec03b436b96260e645879039162d04365b59039133101de573801f00ea04ec0f182fb05e2092400080770396) (q (ReplayFast.packedGroup 6 0x137c24d8ef284670c7c0ca8232a2bb0c2c432819b0e8a1d3477886fd15fe18e41a0515b8b120e2a30cc5c70c3219b28aac507229f1a0437f514989da123c2855147861e057a0b5c33102d53b8e16b8ee28d5f014c3574a75804a29d2571c32f15c50e0e0178382a2830bec00085b705d208c2890c0251a95200e19888029ab313fc890473f9ab21cfa5bbc05516ed40de09f9036948b133c5224b8386122e0a89bc32f0fa1447e2788f839f06142a88ec29d21020a6a88cce0f19b208ec679510f862605825c1cb8302c13d2621c83de993310dc14f434f9e920d3a060c00d000a03025f6c5970a992f9e5f38bed02023262249c493106d185e30b8cc2a21707840e38e04a213366c0f38c189bcb1ffc6288de518f5441e2789184a2070eec65150fd823a04d271dc17f1c7543e61958f84813b02745434433893220da13bc41104ed09e613c8432a11f0e947234a8782aa2a1a7e5c0a31cab0c240b047ff8ffe39541cc8e789c77060c1164e0d8ffe31446f2c39718c11ffe1cf83a51c75124e249883c8d3f16dc000461586421854336419b89e21ffa0b2c4f30d3e0592024c19b0091375605d801c84ef09dc8474dcf8ada444230bc0ff183110ce30b8fca885710cc2154dcb8d860582625c6c3133130be7358e93073e31b2614c56b06e92f9e07f80fd17cd2e7e247849512150a4601c808e851b0a4414641c5838a30bc61481c903c22e7a617c1c503d2074c5cf4c29985207546e541c5985e312c0e281dd173d312e6f781c7189530be6ea8dcf03a230ba6e6cde51b9a07240f08c3c9b9b30b40ea8dcc9bcb379463d81c71c1943ce24c88a0a1db328c0808c18882f14f420b4b2d80d201ac59650eb80ce04426b3c23d0472359a707c23d0472383a872c53d0a62188286fc4f3065214343658168a1ab073c52b50d1933a05a2862c49511d142ee24788bc9a8b3b947768ad784120ce456b478b9a8a44646b945ff862e1b0c778873b0f16028c2ff50af94d23cdc54249f99e6e197a153c301054e091a4fbc5611345188e2b88622927727dc49d89f893ef18344fb46d781021b5c7cb50a980d2054a5e6c0071799429e003800501dd402e27d80d121052aee2828aba9f4f0c6c19a900a84a72e1c5eb825322ca3e9a84dc1c918dd1b3e3679160a01f0ce48075091a24613024fbc60b13ed42360c48d5697af094c5eb465b8b76196a129c1c104a5422e021822a8c03164c300465b8c1a196a841c5e322c12d7619c81b3066213fc4ab8b5d057d419e4d185b11fad283e1459030936326c450785bd138526c62dc89b08dff0c8c37f4fe986460c025aac30f1fd1284e11585b1129715b42e7494989ca132c1e584489277183c50945ff8b6e08ba12dc31716a9094e12988aa84af0c8c2e68fb51e4d094e12d8253129617fc5c9905b20be176c49d8941061e0cac12b83410df23b9433984fb1291417e0d983391619416e0d983390ee93b761958edc8bff094c4a585ff064619fc07c8cb3880a368a40dc2090fd917fe129825b041217fc115819702fe252c340905a8e9f32cc0808c788bff055412d833d04a6082440d865306021d3c4a58b930d0217fc2e186bb067a06cc82d8775006a17942c282029037252c33e825b04a6206c19e81b30eea0a2c82d8197017e40c453f505b8412416c19e820903661fb413d877516c203a240dc26f1035416e19e815515ea0c0281fc7810ce53d0e00a80090185252e12d8a8904a5199e7768ee515ad17fe53f86671ea206642ff894a95130c6c5e249ed8cf24592499c3051f99096e12d825f126527361998f4284b740fc340903f04a62e4c82d83230dfe096c4e689d713be0c3c5448fcc84b740fc129905b1726417c12d89eca0bf096c18783230dfe27fc37086c11dca2c1c8db8a02a0b740fc5c9905b139a275c4f583092069416e12d88ec89ab3fdc7a484d48f030c5c3bc878115272f6c549503fa07e3e9a4f1c5df0bba278a829c035018540fe12983371e89405e19b8ff986360d327e6c32b1f993d5e37c8ee99dca45aa5dec3571ff109467768ee516b23bec065825084a7094c77442518bb6094212bc2cd1281094e5eb8253177a095a5e2c3351e852ef619a831d1e852e9e26d83c084af095c1348ba686930ccc16b8348953316242a6425784ae2ef24b5c33b21e9252e273862684af095c129831d066e3d0a129c96b04a62a647ab8bc51fe2252a7fcc05f20b6295a7f8c33903660b5c7f886d10efe257c77d862b0bb646827f8c2d7066213fc5ac8167019604fc798cff10fd92a661298a9912522e4c4cf83171e620ca47f44f3184a62a644948b93133e25ac4d2833305ae3cc480790169e632a644c9825312522e4c4cf8f310d9a19ac4dc4a9984a62a0c7fc8a989fe30bd44ab425384a63fc47abcf5713853fc61298b931fe227b4132899e9fe30c5c7f8903586563fa679886fb1f9b0b341a04bdb862e2f6a129c253122927ce16b809484a725ac7f482d7066e2e4c54186c11dca3f3412989cd03663b8c31589f309f619bc2ed903384920b9c1a34ee383660cdc7714fe99726267c26e8d710ee23b6c7f4496b92d62562815c27b060100fe1048f2d045a00fc814c5670349409601c81a4a0332b7c80bc7671e41403e7768ee515be0bd456b500b84123d043bc86cd15ad2a665c9899f12762a0c19886c11dda) (ReplayFast.packedGroup 6 0x43ec5d446ab8caa2d6c3558a7716d91aae31e8635166648145b446398c6a2f52311c073145a28d40d385efa1f61b6a039c35f0cae131c17f84bd05e612d417c817f00e60a6430085ef00e20b1a2f7c5ef074a05fc0398299074214bc32b835f097a12d426382ff0c0228dc17982f9071a0b1a297c1a7224d01ce2f783a1074a15c42b685310aa60d5415290b5009601cc0338a27146e28fc5238a190af23e4c52185af047e14bc53d8a4a8a5f05e42fc852f0bfb1bac0d845ef95ca07ae0bf85671531069e0d385fd03d607bc0bf82990ae22b945d08aec834f069c56c42998cae19541af8bec834f0a640d385fd03d6479452742bba1ce10e464c429986fe17f40f581ef034e0bac17c829905760e748ee90e7175e2e6421b8439053e481a1b4c2eb05e6147c1a38fdc857717f40f782990cae0aec2ba857b177e06cc2f742bb8bfa07bc0f582991682014c0e082bb0ae215cc5e18b5f0c72009c31142bb8bfa07bc0f582991682014c0e082bb16be009c1b48bc30c72188e5e38bd1089a1c2c82a4369804e17f40f781c10cae195432986230c42065420c80810d4a3d3c8e1836917760ed42eb42bb8bfa07bc0f58b410caa194c5a3859523ea2f1a14cc5fd05322d1c2ca82bb0c86191c31e8bb523e62f7a15dc5fd05322d1c2ca81eb23ce2d3214cc5fd03d647dc7ce85fd03d60a6415d91e517c10aee02981c10caa194c2b890e90d4a3d3c310841920590a667ce8b69073e15dc02981c105320aec82a42998e261aac04091010bea008c5308b6315420a6435d42bb8bfa0e7c82b8abd0576478282bc44d0caa0a3c82b8b6c9f3b17f40f58ba097a3195482b4ba18c8647da53dc65514ed17f62fe8ace94e70e5c52845fd834e47e42fe8a73149d29de2c9846d0c6529ce32982d70cf517f68fc920523fe41842fe839f0bea1ba4354805120b2195c3298a730c6a29dc7ce8bd094e747fc83081c10bfa0e7c02891f90be617d437486a920b22e8453d858d05aa2f3c35d8a7294f7195c3298dbd14f63e761148c389743195c2f2900717b117f683086e90d5247fc8fc81c10caa194c2fe8f9d2412480c2b9835d02fe2e827cecf9d2413481402890e924032da43208b5aa05b154c1d2902c9f3b19543299203142a15cc17e82eb096a130c8738741088a08c490045fda3fe47e40bf92050bfa0d740238573174240e42fa8657098e0bfc25e84b517a22e0430086351b792e8632b84c705fe12f425a8b75174a18047ce45fda3fe48245ba85f30bea2e842fe8b9ca41347e490290610dc63d3c8ff855124120e9481684190946147c57a52098ca62dc428f82d70cf9481e50b90fb808e0bf417590faa0c347fc0e0805120c1481632a865324052a7e54f90eca4070a5431152018526285a7c9c65705fa0bcc2c790ff1f2547fe8fc81f915c943ee87d9039046147ae5a3858f177e47fc536822923d547fe17e82eb014608c450a8b98a00f1954319844d200d47e68fc81a7040947e617982f923f247f62b385a0849f13fc12751fb8c5a401e8038fbca3f3161c15f4a998cae19541af8a98a3e715cc32a865323e5479e329863523ce2d2c21b90e4a3ef47945a743ef8ca60fbc8f351f58c7218fc5e18baf23e710dc31050e9874a43a28f6c39f074a2d4a8f2c2eb05e6478e32983470cf5069e0f681f7034e0be417982bc97cb2ea431e8b3a96572d3c31e8be4834f069c1c681f7034e0e4c8f691e3034e07dc1c991e523d9069e0f681f7165647b40d391efa3ea2b620d3c03923de47cc8738f9508e210e40d351f395aa0e5c56c51ef85e60be48f782bea3bf2dd41cb8b56834f00e417e82eb05f215cc1bc8769053e069c05e82310b6e2c245d4863d23bd478e8f18b3ca3df47bc8f991f587362b828f9cb370c8e2de28f7cad90caa0e5c319858d094247bc8f8c5f3174147be01c8f9507fa3dbc56a51ed83f62b928f5c5f1177547a632b8fbea3cf18f431d8b3c965707ec0f681f716562b9286ac5310c652d1e32b865502fe0d742b9854c96572cac5a1c657168617cc7df8b4696870d7c32b84c70caa0bfc25e84b502fe2d0c300854d0b1e43528f0c63d16d943562f9863d17b12f3e2f98bce968715b42b885f50c862f42595c65723c217ac11b8b4321aa247459550d58c8617d486a8b811712191c5bc8b91087e2dd286ad0d50dd21c447de844d0c8617d4323863d1f1236f45da8ba917ca10fc5ef4b438cae194c2fa828b16762d3c5a18679023e173a595c63d16554796323863b1699478e31e8bb4a3c317cc5a385f50c862f3c5ea864717622e8421f8bdca3bf2d0c5848b3aa3bb2df45af8399147515462a9855116d1476e2c181c314b63c040375163863a458a8ecc21b1f2d475e00683b2a3ab146423351d38ade3bca8e8c5b91489473e2c285910405457619584cf22b947362ef8f84a3930c542dd8a44a38f0c6c7a051c58a060cdc0b851c3804e155c1b641938abe064a36bc21b03b21b5a7d7c2951f5d46fe031904e88f311e48a646e594b61f3435886e4a37b018404650598042073482c4b8f804a2e3a8ccc051039a01fa7dec5831f793cf60198f3ca32f0a1472751918ef23bc4592518589ca0f9a8c1c5dd121145ee27284408327064c1b74f7d801e3df28bbc0bd045d45d601990cf1e7b3cf41b7434b86320d2a55dc3371575458e33b86689de7))) (q (q (ReplayFast.packedGroup 6 0x18f6009800b011a0244084810703ee07c46538cc71a9e358c10c91da8b231ecc527835f0026002c6c48d8d074a154c60b85911ada02340488109020e07040fb81f1194233046a48d5d147a3c0485e45918f660d7c5278d8d0742362c56c835d1616196429b83610a921644310842b0c7a36542348a0c8b230d7c52785911b19297e78090ce949f14fc29b85a094970e9459a4a4784ea0c7c8bc434f869e2662347c17b02fa1a3a521cee515c50ef626e83bd164928de3ac85f694631c0c56d8add13e2368a516c33d02e1287e50f86eb06ba145c28e8ad515a61e3250fc35d1af5283629f85490c6527c628d85150f1925e618c834c92970cac1a047958f2a2e4c40747498d863bc45a284231e0d1c4e303812501d51c0e28f8af30e051c2e277881c8e07147c289851915ea1e32375c35d1b0d1b5e211836e8d0f156436b42ad855a41b231cc5b10b660932300c5310a76174a2fec065209d17e607d807a8bdf013c0128bb88bcf0c542dd84cf0cbd16be2d78d2308a636522d7c451089e34a209cc559027116463218d928aa33dbc05e86da86d336646cd839b1b110bfe26f852285f302541a382bb863a19e214cc5b11fae173a148c59d0b3625e20d3c4e322c504e610d81d71f2d017609c8291172a01745a381a71f860aec59d8295174a190431b8298857718fc32382999752161c5cc4291834e17bc02e41eb823e149209cc1a700ba3f0c17582f9057601740d386db21f604e42d48b98827304e40d3805d0db643ec5d48fc3052a18d45d2413980ba2d1c2c68587034e1b6c87d91f1173101ce18b8f0b1649017614883690272017403981a703d62d4c5be83550aae159c14c90db240a2a945c48a510e02168c2ba85850b0e162c5c28b8d162a16bc2fc81790d0d0a6602e8b370e162de414c85870c7e2e3214cc05d0272195c2f885e5170907ae0f5829123d22efc1b485f102710a461b485f50273017414c8b531702069c17f8a311b9e08543a88a65005a1bac5be807302720ed438787050d621f34545810705210bfe0d3875114ca00b43758b7d00e6195c08085f3170a04e47d583b5162a1c3c3819198853301cc0d386570caa05fc1af81eb05fe2d7c5dd87510ada29b414c854d005a2c7c2ba858f177e08ec26186ab1475130e0e6810100a2432217fc6571f7e0bfa1f7c1cf159d0bfe1af8657098e0bfc25e84b502fe2f3c2f9856d0c022d0c5ec92050c710da602e8b7503d62e641b4805d16ea07ac5cc835f0cae131c17f84bd096a05fc2b88601240a2f921b4cba50c6a19045d48a7b17290a4e32b82fd05e617942f58591048d04e632b86531295017656e805d0912287c2f3805d0912480402e8489098612d422085e7052601cc0d386af06d225d420e841f148e04e4559436987de179a149c6eb06d22d7c02e848900e612d432984c3143e11045e18a0d0c8a107431b89f116822f1c1498a4286d30da402e848906fe195425e84c30c8218ec50f8a4717be07543a48b2686d301742448a1f0dd62b9402e8489098612d422080730aee15441b48b690bfa417456383ef0562073c59343ef86d20fbc02e45fd80e61c347a78a5f156604e41f7c647169504e60d38043052604e42b68a2d22450da6320805d80ba0fbc2f383690c862cf21b4c5e707de01742fe805d06d117f63218b4e8bcf1bac572459580a6008c04043ef946e06c635d8af480bb292c902805d0d762f8202ec3ef15e2292c37580730cae195435d8a4f148615dc2ca8633089a11c4159805d00be06c47de85e70e2608dc2fe405d96222a6c55c8a5100ba42122caca4b0d761654597858d149601cc37586bb149e290c0d8ca4b240a1aec539805f00e606c480d8a610e1929ce53086e28363017c52585770d7629cc0d84a619e9e2982539c5e117b9290e5af8aad14a21c0449f8f9914e615d42ca858d163e2efc02f8a431f8129ce32a8633089a0acc7de8b1e949f1bac03981a700860a4c89185310ada0acc5398a4f14762c7c0e6900694e728b40494a4f949e2cbc0ea900694970fbc375837f00e6069c32a84bd09862ebc5ad8bb50aee48145d98a4b1552010c2988fd30c65292e1bf8655098612f43a48b1b00be2944380893f1f323f047de844d1f122ec4521c5e3036104e601c82931f6e04e251bcbb3143f15c450f43ef948628dc1f786350d76292a1f7c3ef148528de3758bcb0c5628dc9028b2a94c32f845b88a731569010e02190d8949748145d94a438dd62ebc35d8bca87df18ac1f78b2a946f2f2c31a8be0810b07440424a1f834e195432990f1143d28b617e82eb22d9287e5cd86209433195c32985ce8e171aec5c8407380e61bae0d385a88d77147c329867880e701cc572452fa3da28c41cb8a2c80e701cc2978ad9073e287a297c0730e1614bc8ef86ea8a5f14bc3858073168e0184032806316ea0bcc17e82470bd647c417982fd048e2c6454785eb05e60be450c86bb177d286611c83f311951c2e03981a705fa0bac049810915b21bac1cb8ad50db62c2411846eb8a5e0194031801305e6195c32a82f902fe2b942b3854d0d77161c163462382f22ef2039c0730c46069c355c03900ce0242039c07303d61aac5af81eb034e47ac36d46ab80e60e9c0d386ab0db62d1c35d863d0c6a479c90290fb17491aee25e835f02fe12d432b84c705fe15cc30081a70db6) (ReplayFast.packedGroup 6 0x121c3c887c512c21e12381c2dd02c11bae268852e890f121c3dd800b0f8a134400587c509e214342d2c81d0e85121e2d284870dd50d7e199835e8dd71e6c19687a68d2f13c453444878c5618b424345a586ba0c6c0058b61066a08241e985a502aa0d341a386790baf194c15645a596c20d743828fda8a930cd47a2835c8a8b26b4180452f865e47321e9c3350ee90d8e00584d10f890d86278850c86bb1e8400587c509a214bc37583d30e8a1b0c273835d06c60c4c887815f01460494224854506c21ecc33081348a8b26643db43d380161f14286850f09120f4a297c00b14da1eca1afc2d32199079658081c703c2385a0ebc1e503ae076c0e18dee8687029c65641799ae2123c34b401b866e2d84073824d208a092c17382b1068d00662f98ea680271a5c32f400b8a8a14dc143801b0cee146c28a851f001617440bc87f115ce2e743c6400b80320c6c143801b0a3e145428d8677068616dc000878d0026002c046853f0a6e0d7c1ae85a10a5e1f321a1caa502f237f403b878c80330c6c143801b0a2a146c33b85450a6e2a9405e85cf00ee27c40aa82f100320d1a03bc2fd151d006600d83430cee151429b82870a36145455280bd0b9e147c5b0835f06ba0064385877513e2169403b87cc80330a1c00d851f0026002c00c80f702220b5c048401b8e06138427184df0a6e152431084af1042151429b85d70fe2006c76847038e06203e199919a8e070a1c381853f0a92149c2808633101d2ab62ef85dd10112aa62818604954b004c03e878d05d60bf402e822a84870c6c1214a1f81ce25aa4fccefb226e19ca22ac45507e91f0618c8a1e890f0d7c1b187c10a0a053c243435381ce0d4a412c9f91df51fee17382b1048d1fc63f887fb0b7a20921b0c36106ba46124d6c9ad00012a866bd91031b392a6e6e58744951f017411642438e92090c791452f8a5e4772385c05d05fa0bac11643d3850e1f141e9870a951735ec6c483971b3504d61ae81351b0d20360bb880c94f70e7c6274a77819e3392539c38107e929b625183d294cb312c3a24a61a2861d12527c4ef09e61f6a524c4e508911cb60af86c30df6252a213cff70e5a109a1b3c3671af50c161958304943f0b4c8504a1987323072182c3051eae3f32414c62d1e66257a40fc36106ba173405e8f348f97139c221401b9052006c27386eb82ee1f2a00dc01b0dd6108c40f813586be365c52783971b71006e00d800b026a3422506c32f223d20a657a8af30f19209e8b087210d8120861998ff8903b3b94797447b88f61422407c177105218b46d047ff815632a23fbc7671dca3e2a143c3d30a8a14fc3fb8653103a17942ee87ff1b862ba414347ff87a620742ee85450a7e17946cf47f787a61f323f8c5b90b761fc23e6c17710411ea62d78d268f2b0cdc87a452b863614aa2e9c3d70ba51d2619a8f9a8e0b004c55f43d387a61d241cd87050a7e14dc1ae85a11afd1d261ae870506be35e2382c3d3072a0e841af8a4f1b191ac62ac91d887a71d241ae83d3149e1ac21e9ca4f07a5169e10d806e8b23086c8ed43d386ba1d2438283d31d6e2d842f88eb887e7091407843d38b2216dc00083d302120f5c3ca43d387a61f342a2853f149e179475c43d38f9a1d242d381c10b220d742ed83d3020e36940fd81f504960fcc6718c9b19a6336488a805f14910fce2ed83f31c1e20221e9c3610f520f4c1b185b700021ffc26587f708091ffe2a285370ca60bac17e805d045617423fbcca50032004c28180ef0e92331407e83f30f211f363a4839706ba35f23d4c7a90b6e00043cac53714321e523d4c7490b4e16441ae87a91afa35341cb81fb1b491ea63a4835d0e0a16442a285370ba6041c2d382150e920d746d28d7d198a07d48ed8d608f2b101c14391588e930d7c6c545a786be362c29f85370b4e0d746d28705872e35f2358ce47072e3a4a2c8c35d06be164452786918ffe0e741d383a31c7918f61ca839b18a5064e01981928b230d741af853f0a6e164470685a118f5164629b853f06be18f41ca85908c7b14dc29f835d18a20d7c626839b0b42314a2f4c3a118c516461d085a118c50eee6be8d8b0732306a1a9c33d1de905e627091b882ef0d7c1ae87b302ee287c1a98179146204321a9c35f15b20e5c5278ae482f305e41b08363050e0d4c28a851b09950d4e1af8a4f06d10a1e1b083630a2e14742654179943e0d7c6cb8395146236ba0bbc7b306be0d7452782871af235ec6bf839f073630541dd87c50a1e1d143618ef1168a3c1c59286070b6e00a409280a306ba0d7c6bc83530026002c0468091020e32fc10e8059012e17a40bb8691024e1ea411987a082ef05e40bb85908bd31ba436e8a3d090a16466ad81ed1a8d0eee143835d06be35e43d98a4f1afe0e7c60a8d7b0026002c64f810901190a1e3d98a4f002616441cc8395072e366c60e863d1ae60eec05181090e76112c36186c91a061d143b9850f1e0e0a1c3ca43bb8f6616441cb8a4f07323074009800b011a1ecc5278591072e329c32c85450a6e0eec10a821d0ba236c21ddc7b30b220e5c5278399183a366c0838cc70cb2329c1dd802d072a151429f85370a921f3435887050e921d143ab850f0fee209c1f98db30bee17a42db855721660dbc26a880e8e933bc43a48f070ab60dba1ddc5450a6e0ed41dd85cf1b61)) (q (ReplayFast.packedGroup 6 0xc7c7ae85db048e06ec29f80a3017a09f43cd815706020c0c18d87d7044a1cec2ff86c10ef21f6c27d900f09e2247c897897e8fb70ce4807866f0ce618ac19582c1028a246a3ebc97312fa260426d816106562ca229fc3390412091c7ae86550cae0a2c7b0427d86720b9413d827d0f3614fa18fc3390412091c0dd865306460c7c3cd815720550c7e1918653067208248a08f7b0a7d01de18f80768f9f01743ed46d780621b5a31ec39d0c791f1e02890588f5b017485247a589be1ff23cbc0510fad08d624d8234828f14140a3478f89be1e3a2fec1f10bf91866274861882d713fc0b5465b80ba2be229cc05d14450a9e19c82a6896706a481b430d861a196a146c02b14f908f602e828c830b403c37c4183a3021d0a00fc4b31e4100460c181850a72150418d8e3b0b6e000400f80110a8d05fe11e8cfd0472386a00fc17f1016007c12f879682ff060c0bf831b0456028c71d85b715a1150629c85410f59151e3298fe88a8309743d2401f8636007a29cc5470a8206040c183390bca092225ac99d0fe9007e2a38539030605fc115801f1c75005e015898b1f2d004619d82e30672151c2a085e50302004400b80f7096a1a7e6b389f8896b1a7c0c1817f100a28bc3e78efb0f8e1de425a822b1c761c6c40080a30b6e2e9a517c5dd1009289e0e181db1c2d1a7e32983330d3e15124fcccbd0476332a370c30f0dc127c618484db02bd1ece16a87b2933b1be47768ee510c926467a3914885ff0bfc26f9130904f209c6548961843a086c64e4957843229aa4a5c4cf15fd21965ac8ee71df51ff6280849b0a411fae267850a8fcf0c548e847c78f8e1f9c13387fc8f8f095412e87ea8a8b0ccc2a2423d847a08ec66e479f88520f6a2a2c0750f3e060c0c2831d060212dc00085b70cda1504782879f0306061418e85448f3f1f1c432879e8f8f1e7c4a58ad10f8d252e2a3853902fe1744413469f8306061418d8e3b0d3e0c0225ac5cd064638ea1ddc4b5077521962dd87c6904f087410c8d50857b0b8c15e47b383663de23c4c2dd1535093612687b3048d1ad68e38744853b18f4626407784ea1e2432a805d00ee1ad414e40c3801a00140614821866e466a40fc99d02cd207641386e0901b13d41c083fa90130cf4073816c8d972d943658ed8828f104c0a384808a7f08247ae82471e5a14fc115472d86121cb214cc05d00ee2b2c14c81db15c91fc63618ef11e2d1f86195819a884f135c09584268fbb00940e380511dde06ba3edc223044e0c023ebc1cd20211f46016836c87e701ac1f9403d843a02ca005c099007a002a308c04d0c211f360368f688bf3013401085f8825b1de43bf86c30da205a45a2812d0e7508d628082348017002c77b47c580162aea30ac00b0c291eee0058be281d3002c07447b780162ada39fc00b0e7d1ece00590468d6b002c35a414d801605323cdc00b22e51aee0058fc68b7f002c2df454d8016153200ec00b003918967b3853b076515ae33c82528ad3010c16f408f820e023a25ac4b5182e0e5460a44b587460e746bc4013899e13c400944b394861d9a08cc119006e12ca1f7cf3712bd0f860ff85a88533195c32985610b9d01d61798af500ea0bac8f1407580ea1e6c572429380a22e3a03ac07523d217cc575407585262bd403a86bb23dd0a4e149829915b22b3c14983ef23f50a661f78af1159e2b6480385f30b1a2baa149caf500ea0acc35d8af10c762b8203ac6570ca601d414982990f650bf616a8624853315ac2e8429380ba0bf4175822b1f5a01da03ac79b15ca1ecc02e8d4b03b647c45ab805d1a96195c3298293146a0e9403a82150baa419c73283b5046e2e9452c8701127e0fa41f04075874a01746a580330cae194c03a843b076a1b5414c85cf127e08dc2b483e9174a0f8631a87b685270a4c02e82fd098e0bac25a865307c228ba149c7bb052600d485f47bb80c20a4a3d9cb9d0bea1eca3dbcba905662c623d9c79b17311e9e30781908f43070c0ec8a268f372bd4329911b0cf51e662ee85df13c11e4e2ef85dd13b11e460848b1c8f1f103424d84408da7002c118822d01321b4a3c6c2090fda0ce41808957000201a42db808304591e260058339041209d47898ac502b245047d2801d165a264214dc2f505ce0a6a3c2c0470db642cc8514705801602dc6ea4549913e0b3444e453f801615b482340838016020c03e4537804e290403f400980123ffa243c487183a07346b1448783ce073c608436388b6362a1aec4d110ca1d0c772918682ef13440bb428781ce0cf47ae4135867a44aa005c00b0f8a28c4143400b8a0e1ecc0058681026905de432874d0dfa006e184894a80170d8c00587c50036293c28687431dca0d7424381770fba29a4401880c890f0d8c00587c50036293c28687430e423b94243835d16c2207c29b87d714d21f447ed80cb22e21f6a29bc36300161f1400d8a4f0a1a1d0c29b836300161f14401835c8a6f3b9455689f88037002c3e284f109a214343a18ee514d2006c2a487a68037121c00587c509e2134428687431dca29a45b0853f0a6e168c00d88090fc217742ce8db2890f002c3e284870e0a1e3c266835d16c213c428687431dca1c8453487891fb6032c8b887908e0b121c382800b0f8a13440aa81770f32194c274878d09e2141428687910f263e443a147058016) (ReplayFast.packedGroup 6 0x35da10cc18b1b6e00f461181e983f6077a01ec017031636dc810803d1aaa436c6d68d77210219146e2403d831636dc01e8d9521ae074a01ec1d9002e062c6db90211b5a0e740298219004a00ac6b481e91a52020435286a31eda3e6482e857b1b820a0c666803d1b410a0e12285ad0d6236f20f4c02b1ad2005c0c58db7204236b41588d7703d210ea10cc017031636dc022908683d315740128a75050a077487b41df80563552005cd29001633320c5c017210237143218017210237140c58d5521ce10e40f4418b9aee00ac6b4818b03e2308c01281df056234a40278a710d0e0a4a0efc18b03a607c410c8c228317077c611802b1ad2062c10cc39f0431062e0158d690302062c00b90811b8a011414184390d160dec37b89750a6214cc25184e10c16183c4bd861512cd0a0e00b90811b8a07a63208dac83bf005c2fe81d3805635a20c5c0170382062c6bb80431aaa07840e48c230bfa35a2021c5730085062e0e081e903be074c6118d55030a35a2011cf5f1ad1005e6d080231b6e005c6aa8a150231005e00b8ccd0046062c0808dbd184600ac6b48db7050636541cf80531b4229c42f98cab1b82026408283f2850700ac6b48db70136165c1228fe6831736dc08c8b091b4104062fa8db6802f04046aa80231b6e062c611804d0bea36f47d68cab14e2005c2f9839f000a37048398d94831700ec00b818b195508667af8d94802f076c2aa80fd012e086400b85f5076a40046de418b9f5a04662fa8dbc8203008c6db8f6f0bea36f41e78da08047341c0808ccd023236548288c230046435c53c8d68823304046668d071b4243846558029023235a401e8f6f0316355201ec1191ad24384655809701fa15941da83cf1b7a00f435986dd0be237043af81c103de063c6aa4119a1c232ac2b285830056355450a8f6f1b7a0ed410e86e503821d7c2f88dc08203341c08c806100d6308c0808d688233341c57782831aaa1eb46b485a903f6308c080c0231b424384655810114360462141cd07005635a46d090e1219632ac6ca818b843200bc8208c2303b204040298b7f03e6062c6bb407f822e1ae2015c07f184600ac6ca80eda0a241d46db809b8be6370203fc02b1b2a00940768d8500fe36dc2c483b7074636b41c890cb1a52333404d828319550ede03f8db701da36142af802500a200ac6ca828d1956026c1b5d0cb199901fe0768d85005636542fa807f0be636f411b854b1b8103b6028802b1b2a070c0768db706d6404451e8dc121fe33321b5c0250dc63db424286b1052732ac7d68dbc81db00ac8258d94813708e40158d950386026c3588dbd00fe03b46db407f80a2070c1d283e9127e01fa076c02b01da365204dc23900a22bbc57886d50dba24fc3549011035a18446e08575074636b46d0809b0716119c8ea83d507fd0a0e11c81c3222a2ddc36a41198d4e3702015c1c300be0a0c08c802b18460e641ce8da11b0a36b48708cab0d4e370480885f10dc636f47b6836b21ba3712015c2830b06017c0e182931b0a00cc2af8da100563fec6bb83b70dc63db485e86b100de433c6558dbd042a37141eb86011e090ede0d68a5b217208dc6668d2900c241947ca42939b420a0c2b2805f03862c248708dbd1956063c36a893f20223e346e041198506160c02f81c3030e0a4c6118da1005604646c28b0921c236f41178cab12c2063c42d86d5127e097c0d6411985060a4c6118da10056070c39e81191ff635da149c2830b06017c0128da1076e32ac14681010986156414982371b7a16b46e043b7804a0a0c0e190e11b0a157c1db86a30daa1c043088f9714b2333410a83b50ce50ede2c1805f127e40440d688731b810a0e02f8db70aaa1f6c1db8c23051a0a0c6d043b79b6e1f6c2f981c31b421d6c24286d50dba17d449f8f990e0e36f451e8fc11f7a2c2427a8d85154e150c1dc83b722c2102439a47db9b6e160c0e1839f072e308c6d08d8500561d6c01d808d090a018436a8ccd127e296a3adcdb719560a0c1cf839718463614015803507a2030c04642839956160c02f81c30eb6308c141807f804a155435186d500fe09a47cb475b8aaa070c3ad86d50e0217d46de8dc916123614019806f0a86064410a84190c1e40346e2475b927e1d6c51e8ccc887742046e241af9e0a3712015c583038604240838cab199a08640158a5b0dca476c37183b51b0a3db4844843b1b6d046608c8d070afe42b436a86dd1b5a3e643838fbd0a86113420c849e8233160c02f81190dc606ba39ecffb0e791f5e24185af12ed1cf60d482c285270a4c7d987968ce7041406246478c8e36b229fc6471aed026e04d83c71f0d09f61e683c30852132a0ddc295216d061601c90c0825b055c3cd914080ef0ce48dd8209048e06ec29f8f5d00ee09f42ed831f0fda1f5c8a08301063604b489788ad113e2274455832b09e240fa096c3392376082412381bb04fa14fc3eb914106020c0c7ae8077063e1fb43ed812d124640d448c412d867246ec1048247037609f429f87d722820c041818f5d00ee176c18f87ed06521ff40c287e30fca13fc3398b3f15be13743bf86c10ece057c368873d022e2d6402a812c830b0b340c287f48ffb25b478c89328fb70ce48dd8209048e06ec13e853f0fae4504180831b1eba01dc18f87ed123625cc80c89648faf08243f683392376))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6c0a1873b0d121af21aac35509a20d6c1ac84f1213e12643d8435586aa1f0a210c2d31e210fce31b865c87e314140a6817487d7298428543cd8d361df457140df877a037c00e43bd81c646ca1abc4cf132235c21aac48106b60d5c1aa84f70c5a0ef4409849108ba3cfc3bd8f2f102d0ef61e68355077a0fac24887b087d718b427b835b06ae117479f877b1e5e0fac3ec43cd86aa471409f83cd09ba20843e443e987fa3f421aac3550f7d0ef61f4835b06b213dc1de83cd0de6124409f8779238a45fc3ea43e986aa1204409881909220ef21e6c35b06b213dc39c8460877b0d6c1ab835909ee0fa21d4c6770dfd0d561de849b0f7a0ef424484b1079a1cac38b83bd09120d541ab83a90f610f3626b83cd077a12241aa835b084a181c0d387c8879b120440b848107e212041de8489102613f41ab83590a861c5439083f2877b0ef424083cd07e346dc3e943cd877a0cc4240843f102d0ef61e683bd0a0215143e443cd87e214041aa8daf1b0e14948968529079a0dd434588230ade34242108dc687e319dc28087b509c2148c1fe87c90f0615341ad835909ba2a041f886f5095a1de439187710d9229a42538b250e76201c3f985b7014621d22a6c4fb0f71151627186770a49120624087b883d713840f585228a870d541ab83a881db1404076454188a6257a29fc0750995120627d835706b21202269c38b1ed214c4002837889870de43c744bf8b260a921d4c59b075110fe1ab835909f610fc7a543bd86aa0d641de44278c1e109a259c32f16d512c626e835506b644f43058728894f13ec1ab835907e511861ad83570c5a1182242c5dd16d512067c5843f8bba452a21dc30b0fe9107e2db887487e717741fa43bd8b720ef21f5c3f307d50fa637983e887e73cfc3bd917e87d31cbc1f44221844208f215cc2b91e9a1b821f8c35906b61bca1f5c4a7094a0fa6316845c87ab0c5c52243b989c619b21dbc50303d205c21c2c3cf18510dae19c82d723450c7e195830b22ba133c1a0863f0c8a44ec88342ed865e0b162f18f84857313341b042978d06368a149c2ed10210a3e6c8844f1b510a36073824a850b28dc3b742399f1617743aa41ab8472015c0d541ed820632ba0c2c1ed03090046008831e825b0044096428380221b4a10cc0110e09080600887c483e3004454c41ef802218520f4c0110f7503a600880e8829b00440a641e580221e6a0efc0110b7d0776008854c803b004400e405b80b6409a0e9c2b90cd1074625f81cd03b2334203fc02f00fd06be084820280231504008854483170c843134181944e355a0a0c1e5160237440ea8dea8273133c76c41238c5a002a08cd13b22fd04063418dbe81db103424d848081bb0cf42a3409b833229fa047cc25039a35aa040c4e90cd900ae10280390401008e80a828e802f015404b80dc8017002c6db80171b0a008c1d28c23072e365483a809a804736840118c230056002c6db80171b0a009c7a7870f076a37248168419010236b43208dc5007a0462040c023184600ac0058db7002e36140138f4f0e1e0ed44d98dc8807b1984258402b8e1a1a9400b8d850046308c013800b1b6e079c2f986111b82333487f8d950d5e014c2bb8dad070a368422684a10a3e3722011c02301022282011c023005635a40058db70bea36f40f88d770c8637146e4843f1b41008e0058db7005635a46d6802303e214fa011cdad007a020401182c50fad02060058db70102076c6aa4081805635a403280391f4100f60058db7002e361401a8037007232ac6838d55083e255a011c02b004500b613d81228057002c6db81cf0056355400b8d85001636dc01e8dbd0ada03b46ca85f31b8216c46d08081199a00b465582290ba500b62a98a3d00be15e43748711070a1b8c7a7876107d60fc411c802d012e03f43e8870f0c4616ac269848b081205043984081801636dc0158d551b4200e4047810703ee10146bb8dc90a3e191a01ec101001716a401e8c23001607a46b4403d801635a400b8d85010235dc01e83991b2a00ac6aa85671ee900f60408d77001635a409c803d1aaa159c0fc87970ebe370209cc00b1ad2077c37486a90dc63d3c0058d69010235dc00b8d8521b607e46838a511b8a3ebc3e38caa8103002c6b48051002e361401381d1030204e437486a90101060600b8d85004e002c6b483990302365209cc1391b2a002c6b480171b0a009c0c0d0cb14f2333209cc00b1ad2074480f403d83a6002e00b8d850b1616a40e081f503de07cc6118d551aee009c00583991b2a432c666910d0d4a3db486781ae8017062c68380171b0a16a40f78d550abe07d461181f31aee07040c0803d1b2a014c1468cab00161a947b681391b41002e00b8d85004e18442f7800a8273005c6c285a903de35542af81f5184600f46ca8053051a32ac01381f31aee070409c806f1b7a08541eb90490ce6370414b8ccc807b005c6c285a903ea308c01381f31aee07bc6aa81c103ba1a947a78f6d0a8604e403790cf083236f410a803d1b89077600b8d850b5207d46118027038218441b5418b802e36142d481f51846009c0f98d7703de35540e0818b0dba1aa48868ccd03ba432c6ca41dd873216520c5c1dd0afd00f68068dc8802f00f4611818b1b6e005c8208d68802f005c0c58db7007a308c10c91bf1a5200ac6aa90db0966) (q (ReplayFast.packedGroup 6 0x220a24ac7d1092a1d0c3a286c31dca3be43e547d1892a1d0c6a282008f8f0ce47dc479581c2039400e466f836641e43f645e39a8a1b022c1c7430e42160c447449589e62682063c10f022200d4063447b89e211ec337420184022324268832f058a23ea106c4951175080610085e30f8646dc49a83170419178e10087c30bc51e4e76f89c68bc71334279850d0e8a3bc42f146d38932222a357cd9f0476357a297c5b90b7a2302253c8a702562272100c4cd040214bc24c88c68403129c329850707fe1b4c273840d0f8e17ac0aa83370a0a132c3ca81711b3208046cf809f08de1e4c1d986af0a664512369c5070da51f2e4cc88b88f930cbc44247c7899a14bc44287c58eba232a3d9c499092a23ca39ec0450e79069613781a489df13bc8e443b786760eda342c08b0d0907b603081ec8daf0ce43d9455b8ab61b5a11ecf2304120cd48a0831b04791ae6194881e805f00bc35c47bb887e271a253c44d094e1eec3e2832909e623243d184cd0a1a437c3a187451dda1b0c0b38ed71caa045c02a903d0052029400147c5894e46dc44247bb894e46dc4e8892d099a1d744e944a785da46dc253852f099a1ed649788fa894f223426684a7111d18e608b8016841b474427789308417082c10683b28bc7457c46842ed91ce231447284cd05d9100e19785e31f05090e2ef8866834b097c134898c81171acc04591650d66022c21086b301160cd410482430636141c8db86790ca63c8c16b825708062b6c15382ad0196429c6af8639034a211477588548f0700043c1914088fb162423e47318bb21ed2045c7050e62090c35985070f8a19e43e38aa301161e5401a8039045e17343dd47c78e62090c41685070b52101488447bb907213343dd47c584861cc441685a90126121a3e1c4cd0a5d1efe2ef8a0c8f6b0f7409b87b48f7b0c6c4e647bb8a5e21243ae88668f733dbc4c7822c8f6b21c4682475b8b021f72121c6b3048645943ad47b183ce073470b41d983ce07646f545c5841206f42e282ac8e2b17d4755462f8c5e18c438a458389de45821c3c583070d1eb631a8eb286ab0ccc1aa479b9e021ac2121c6b30eb6082428382431e463b7c16b82570cf1090e359875b1e460b5c76f91b70f36141c33c84030ca6090c8538fcf0c71198e33185c32249090e7ed82430c2d1e6e00081bf0f0716dc6fe423d847a08aa3b7c5dd11951c561558714844310343e541c38ac23ff2045c0650115069656d81c3039e352c6cd8567044206923b0c0ff19dd1d6e28384050d661d6c07983370a0a1cc40498a9e8eb71cc40498507080a185a398c6b306361cc419983468e73103401b873901191cf680090810cd900de01d803708851ce6031806708fd00b60a4802c8e6b08148fe81fe8e630b5c35945c58caa17143854201866e14140aa81710402027c235463984120c6c8b48874897712bc25d83e68b9f0cd4104831b10ea08c431c85ce80331cc400c8e9e8e6317c42fa8ea08e5f06543fc8f1a81a3133c2668900819b0334068888e8e572fac0e78be88adb30ec0e78c6e846308c42b6822a8e530d542e247179dda3d6238acac903b91c461d383a1189d1b3e3678db88e1f239c07a88888e1b100c6cc47058a0e32ca209c61f08251bd638883868dcb162424146d3894636620f7c4e903dd1b3e1cb8d968d7b439c11746b38a0e190e2028642852f101414b40dd84120372357cd891b360e5c1cf8d7b00763062352c6a50d5e0e5c50c46af9b1a0e9460b46a59af235fc1cf8c1487bb0f7441e455f8b02157c3ee45b58b6a027c1d946a382a2052400e45cb894636ba163c275058d17162e585c503b91a4e8d48a4b14f638e2209c37122f5005600a841322491a2624a89028d0f09ec2a342ef85de2c8c35d46858c8a15ec8b286848c8b20fc2bd81390cee19143438269137d191641f86870c8a22f2343c57b027219dc34386891e4620fc16b826d13091a1e41f857b02721a2476f82091e460b5c12b86868d1315ec09c8677107e1a1412f89e68d0f237415c88fc8d0b134429788cc8ce7065478d822f0cc21fe2335c3c50805197624b860f0ca1191e06784fd16ca177436744ad973e12b2001c6bf0005191627891ac8c871a046d1463f8b92170c0ee46159f120922308c339232518061858bdb0fe917f618781608bdf14d483e45e181863f222e9cf371df116fe2ce82cf0ca104e641f813904de09b4134825f140a261c4e08a8913d1071604981c486ab19547bd4139827209bc41f401786aa005a001c355000516c61aa8692827304e441f88eb0b6216fc13488bc8b7f16fc7d388928b7f082418d833502aa471479182a900ea0c022d8c83f04be23322d5c0c50ffd16566c3857f8a3e35f209cc1390af720fc13788ea827304e448843cd879a402a2bbc4ef120904e62bb8913107e24148d781390d6a22f22bccef122cd15de4668913099e0bb4482455d86224742240c4cf090115568d688bc8aa73d043a2454d8bb60f4a2a1c33b076e02643b544b189fa178406c86cf0cd512b624e8dae894f178c87c448187aa11862f890f8887f177487c40d380aa034c1adc6c31de20d6a212c6f90e861d9c1a087eb0c8a252a1adc355062e13745a28161150a045c014868486b309d416a8b5c81d73bb47ac80eb16b1050e53289a081d70d5430680551e4203ac3b881170252) (ReplayFast.packedGroup 6 0xe601c834f007a147c2cd8d9b0b52026c7c6905a81370c8c04d403d864608243dc803d016a030c58e83bb0b1e165c7b2824b067a178205ac32304121ee4796866108020d9c17f8442807b0c8c10487b9007a030c58e8f67077500f6191820909c608c42d084010a460da4280838a8073138c897803d0a2a147c19182090f72194c01c80a3016a09cc56d8d7b020a14ec1d982df151636242c585850732092c0818c1885bf119c2594105864606bc0828a8a835f3d9c15290ea8073082419186531e5a08ac8a0810f0226170c07080e50072198c00e8411002a127a082c5a90b42026e2e4809a807b103c22b840f035e44bc19182090f72138c01e80a3020a09ce471888b09b6178c72a410584e61a942c784b3020a3fca139c109020609cc1b4403d935a0c8c10486531e5a08ac01e82df032e00441df8794881f06bc19182090ca6103c2db85c90b8600f400085a10bca416c16f4105820a04241258f5f0d490b7e16f84fb8f8e0b6a207c1af0646082427186530cda08b478289ad081e1f1c7da440f8ae20654313869d20b506be19182090f72103c0d784578b52161482d41af881e14c4104832309c6115c3308447088212e429181af0ad208ac0828010835f08240db84fb045206ba27dc22b1e364412259c7cd04e5115e104832309c6187422b866c881f0c8c271840f0cda3c1419184e3081e19b430e820908af3ed47968457135a299c1df81e488af138c22b440f8cc2103c31f445784120c8c30e866d1e5a3ed408287ec88ab09bc44f444391d209bc41e43bf84120ce4343434f91c609bc41b411b8236074e2f5841b1b85046e03b811b0802368a08dc4e303a6082457983231ea2170c3348653131e046c1a783bf0a26368a1dfcaf30ca610ac1d980e10021046e27181d304122bcc19186690ca614a429284b902360d3e3e391b48237082457983230cd2110c19c80110a8e0414845811a83a7082457983231ea2194c31f833903a50a766f28691053904ae474812b11a50b76471825d118d09ce2c78f5f0495094e2a482cf0c5108f646288c3060a2332062c0c5113609ac4624187830e23141378830830f097412f8834818b097412c889e80ef01dc062867882bb02c44cc86c50e3a0f044834077818a23fc48a85b91dfe03141298077202e225448a88ff1f4e08f2062c07702ba061c2ea80c5116e09cc134883884e716ec592876704e6095446442739dca3bb4897888d05ba403a062c07702ba061c2ea82730b72031216ec8651df617cc5c58db084e716e48af834f15a202bc3b387711dda3b9476d8b4504b622bc57188b884b71e7407c8237225e220c7ac8b591df218e2062c0c5195202a4058882e830f061c12d883904e6097c464427390723c8c13682dc84b705740c383bf04e6115412d882b062e471485784f7029e20fa22ac25b10610efe13983bf02b9106e2ef876e877f096c11e427382ba061c1398f230f06082419a85b90636096c568882b0146471443a8455045509ce7d3815c830f0c6c0ae818704e623243da888d066e0d1c12c82dd85ae228a139d12f1f4e22320c3c15d030e09cc8af87671dca1c8416e8b0715c6223c482814f23890b764428a2b1196032c27d917084e705740c380f9047b13fc2dc831722be2b4485787670ee202bc3d18eed1dca3b6c7ac8b591df218e45a241878b72000418d8335041244bc79182c91f4e0c5c8af8ad10eda028c3778875047a08ac44381870f9e1834139415d920205742ea88c10a5e0b742d5884285bb0b7412a88d085bb44bc44b82631fe222b20aec90102ba210c1df88971456032c484918309f60eb45b582dd10390efe480864710850576480815d112e44bc51589092306234406583ad0965057648087d1066a082433387190d820c6c7e284ff1202136c4849183075a3be47758b3f0ef21df406586f30d363f6c2e783f505161a740518457049a05742fe83bf122608b4470836508360a543c7890e8c8f191c48447d191a212c4484443b859210ea3abc0f51211136613388b680ef01dc477891504de210c13388c109b2225c897825d11a1136612e88d120be09ac456407780ee13643ab88e489b31f2c185826f150a1d9c7728f8b107501de03b88ed11ca457c1a7876711663b9426c8889225e46dc4628b0711d513667728d451dfa231203bc07711fe099c45b84d9111a44bc12e88c889b30974464905f068309ac451407786160cac2dc8a8504ce1d9c3b8877304ba09ac7728edb0dfa3e2c1a082c900ee1364568815f015e1f4203bc8cb225e039c03b88be8fa33bb407c87d1201e223a3e8c8850f463d6431c8b588f9709bc41c475784b620d23a5c5dd0e3718b423d41a5834a1d2a30dc2d3213912b628384ac88ab0aa43e7442586660a9c17c43f3875a177422a8f2e818f0ffc063431f86160cac278915d063e109437d8ee51de20fcc88344958bba2cfa100c0cb00ed02ae05584f10402022c41c91ad116d08061008a1f09a202ac446875d11f503ae79080eb0ecd02ae8db8495015622242668583887e223a055c4950b06022c4158883015616f430d4583892a08043e58583092a220c2de80b10c37223c27884cd0bba186c38c871b1dca1d143ab8f2f0a1218ec2fb458389e213342c186d30a11160e00880cb0b06177444747cb8402125444b84f1099a14343f38745238e))) (q (q (ReplayFast.packedGroup 6 0x41c084850f199e32b43a280971de204c40e080870092045413b812f071a11c42358d091b2e09e41d783c30052188c2248d6b0c3e06dc0ee41318b5236e409881cf03b635ac0c28d568263166c1054023816e110c283857904fe12c42e58daf00460394098811304320db60a48276826309fc2588579016e110c6d785070116172c01180e50196309457a873709ca106457980a101f20ed409881c1009209dc1c6846b1b2e0f0c0298d87073214da098c50f0e8a3bc43a18eed0b5236e40f38b590a75008e61284e508322bcc57a83c10222042c6df83c707a22f4c23584671b0e11a46958d97004e155c005839900460db205bc50716e5028610780e1076202dc0504049843200741b98131011201222dec0cb15ed16ae6a19111090d07be298853303dd144628885e48b2f3e7c854458f84d6098c42c453b8a76245a2bcc5071dbe1a04382457784d6098c459429d9bca0a74348863d0bd115c613388bc84e709cc45b456983da3c7a0ecc1d9167115263d88b30852f34e422d8e6a82bf0c4c268815e81170a5c045844d0885124e2fa8db8852f141c14b8680878304441eb810a852f0b4c13f84b106323e8a045cedf0115082e4bd8f1512a5022e04582970782141c10543c184fe287c2584297811609fc2588a1f09590836249820d235e1a22045c27f096215ec2838505067a05c40aa82970a0e2bf4055808b09d20f043408b971b4619ac2358daf218a124c132820c8a8f103479d40cd819a444a256c5070d021cdc25644b18dd612c229dc5e7124513f6089810f00c2024226dc10f22ae044a11ec5bb062a08f2263c1e71b71060e0c1914889630274442835d89a21f12105c68308850276375809d06ba230c25888c506320cdc2838b21066e0b64283820b1136098c457435d8dd60d72258c0ab11922334266848f0c5a106c23d435d906213c426891ad0a1a22bc3a186851dca106c1a8432188ae237218fcbcd2379082e79385cd041645da109c4c70425027612e809d09a21eea09ec48f0e35027612e809d015604f204ec09d027b0d74466409d867e141c04e84b1063d027619f85070d020c7c3298321027a170404e896a863f134418f88d0896f022408944b389da15da1aec48f09da0d72258c4e90b9a0f0222bd1491dd21d0a221c50714ba12846d744258bce24221f2c72b039a079c65843bf83aa33421d6c29518d90af6172868c852b1c4404d41cb80d23ddc0e5429198de30bc1cd8c5e845701141bc42118ca6004478980e50259082e14a82f8816302c41088015064602f42e68f2d04150846058914f0029062617282bc829708641df40b1917e02c476f822a816302c427483e504560c740aa865303123f1450f80e71012454c212814b028a0ad44e682b104220864005918f051a179441385850cc212841488f251b69062611580b109d217ac18e89cd11be0c748c789e31aa606241d6440f83120b3c2ce878a87cb22fc1f2840f04c62482207c22b063a27321f2c22b07ca3fc413188aa87cb08ac18e89cd04c60eb2115c22b11d90f36108891c87830c845b743bf87c60f941b983b100390eb612a896283df171c0f74367867219ba11cc72504710d3e3169139160d05f627e80d9210505ee0bd817d0de10d062bc8778819b033446580cf11090bfe19887c885bf1774412429b89c619dc293428f8bbe1d52139cf151201096e1d68484847b177c412423989ea0eb453942358c5a2332118c62d1225074e26f8444821b043446241b5862e1fc20cac1951e361cbc389829a82bb429c8de407789660e2a00ac01511fe074c03b884102ba06d44678231112a2e4c46f91b7122218b44838f2f0ef21b0c3704231866a08245c988df0cce1b0437041b5802a01dc42088ff079a241a0aec015016301dc5eb884080ef01dc0e9831d002a23fc0ae8907016222fc11a820a82bb005403b81d3063a23fc44a815d117e08c419a8f2304122c342eb84b7025a26b40da8039218508c618e820b919e09644e688aa8163136c2de80b1133244a41e0415d8b7a05720e9c01503a62e1c420415d89b605720e9c01511da01dc10586810462074c11ac0e7002108c600a822b84ce22fa105c01511da23fc44a89070962233c13388bf04d6417c45541fb84ea0a8a00ac077101e00520b0c67722a5005600a816103f622cc12a88c483f70584133825d115d05860b088e5116616f426d899901621b1438e83c111cd058626c81ad225e0314133826b1132058449983591161058618486f90df63bb477286c309b626644f881610052096a0d6c26704de20ba08dc26704d62262062c26711050056062801511920974472410d925e239a082c70f1069031606280150f962392062c0c5002a0d0447240c5a25e005482f888c802b01dc00a811a807b002c7928dab0c7636d201cc3230b92158c33640158072005416e80c50382166c6cd803d0b1616242ba85870b0a357c6c4800b1b3e1abc02f81ad0be223143748239016b18b437a401580720b740c3851f0a2e0c8c27186530bd602d42d4803d0b16162429d8587001600543dc8f6f0e7a3e0417a82fb041608d421782a3047a177c147825d11d500561918653021a0eec084810703fa07ec04380890d3e19cc11586bb002a08f205ac59b1b66177c2f888c50472232a04dce491d260e8c637403d8646168478285c90771) (ReplayFast.packedGroup 6 0xde0558555107d005e00b86b30006040404e84d1087e007e13388b8802f1acc00984d1091e04044758a1f11121d744734013803e040411b801301f213c4268830f0a161d0c3a286c30bfa3fdc8a38129024e005c778850700aa35c444b401f8026000c2748101013a08dc07c84f109a20c3c28587430e8a1b0c2fe8ff7228e04a4093801701461d1c3ac80a10a0e05dc00f80e7143e0d4c4858809021612e4250803703d105de441888f111617742cd821d0bed005e7728eed06622d647ac8efb12be05ec00b40c5817a21d202aca1f0cf2110a009c013018a015209ec1010d0a0c6c2a98814818b134406284d102020ce4278850b0e861d1477286c30bfa210c05180a7015223044808685046a0d440de854c818b13c41f540558202004c27884d10a16031419581770fc2015488f82c9059618ac2ed91a51159031626884f10a161d1477880131ae223ba009c4f1002605e4268830f0a161d1436185fd228e00a409380c5057213c48d8831d027a22d42cd81010a0e2f14121413d89a20404342812b027a177447d40c589e2142c3a1872109ce194c0808237018a20ac0aa82b1107e1034282896b099620ec06583ab07f105e6278817909a2142c3a686fd042e0994149421789a213c428587450d86451c2fe871f061e20bc41a832b02ee0a0410b82e082f313c48aa84d10a161d14361817904de0a9a0bcc4d1106a05dc3f090f904d60b2431585db078104ae18e8256802705e4268810109e2142c3a2874d0d861bf418785fd228e3fdc05182c507ba004c5ed8a830b6e006c45d8875025505e627881790d0a134428587450d86451c7fb83dd236222ea0bcc30509e20d740bc883d11d246c445d831d0202095e10489cd04ad0f0608091a504de20b21aec0ab0a0e12743864357887e21ba190c757112d0996132893311610c4e20988f885f31d7441d42b18c5a20ec2d2915082031bac08082b1236e2332080c6eb09a20402176c5dd13a50b167fb890e85630ac444282b1065e1344162888e85631bac1ae42af97463fda153c6e111c90a4e8d888b284f323048d78908846b082418d887522821ca2107c2790525076e2bc8832836f162c161418384be09a4136894c82f31024247842682db3da488b806d02d9050e25583f4822b1734858410d803e008c26881b711b1007e1ab801e8203113408a409d817a17341918f2c803f123c04e84d1003d0276247830511ce13443a5401f89da14243a187451dca3bc434b801f06360c74460810106a1007e1a885db0ede20247e282b10519004608688888007000c04e801109e602ac00f8313099a26843a188031dda3b9445e886504c606cc454409d855e050c04e8010828700442668182803f076c0084003803e000c01188d701560c1447e40af8eba2362001c4cd00220cc401180ab064200441988002813b1ed4464401f80222394266818307810046008888d0156224c27689a10e8a1d0c3908ee5099a05e2008c011015e027400f801189a200442c188888023134401182a70022234c13388b1050e176c87c401181ce083c47283c109da15740a188ef002222ca107c0ab041e15c410784d909a202ac8a487450d86266411a420f850e176c10742a7854e0bb2157c0ab119a1f0c18942a789a2106c87c4235860a22f2107c4d121f105e61f9888e815f141c057880901ce0cd4063c67905f21fec89a40af866a141c17c815501ce004418e8353097a0a9c10780c6803f007c26880ab063a05e40578259139a22a2057c4d1015d05e605588cd022b232c11a8114814b038c82280630221007e26880ab096602940578905003e244a057c48f065e02ac25985090e863b9420190990ce1029605588d102f2233204ec2af013a221a02ac30f0e8a2a4c3a6401787da005a001c4d108ae0c2427882cd12662e0c39686b921a21be405280af024e015481e817b00050fb61f680d701aa1c9c2d884590bf6102a209c30b099e13cc2308a44878302ac475414b89ca052a1b6c339234109e65e88278862702ac47e42b789ee117a14ac489052903760aa80dc855f09fc2584299855e18ba13cc2f5056d09de175829883b713440c1415f8bce076c0af42739e4227ba121c5a9080a366a109c33305f1084650b8a55232a3fac848420b841624da0edc1db0ecd082e4a384d51289057e27984d10a161efc056c7431dda3d643a286c309a20c4c0af910f015a045c062ceed066205ec06241db9dda3b942a08f58836f123c3a541659a7a3a6c2288e748263086c714412f8bba090a08ac48f0bba11ea084c48d11d504062ee842481a3132410940c58eba3d6400b8b58816f0c2435c4023804609fc25885790a0e0844210867d08422bf454a408b912612344454087837a0b1a026c75d1171012606288888047008c02480d1011601348a487451de2175428382730a5e3b7c080404d8156224c47e88bd122613cc3f34049804602ac76f84ac804702dc221857904fe12c4050802309121ecc2a3840d08260134084808706da0122084c5a921e6024403285aa809b15e401180b70f66134404586d304fe12c461281091b46070420c80a1009a032c0728165009204fc13b404d984a03e41da8ccf021601341e88d87074614da084c5a9098e43ca011c0b71b46008c05b84430a0e15e413f84b10b96103457a873709ca36bc57980a1046e)) (q (ReplayFast.packedGroup 6 0x38c2cd814a81c706fc4e6831b236e0cdc16c88210026038c0a5c32f04aa26a44d59005132d038e0098821066e06fc16c89cd0636177c8db816d225e17ac1818a2b238a051407180cb065e052c12a89b7137640144cd414b865e05e4571825b0ef21df4778875904aa17dc4d7819f0b6e052a0dfc821002644bc8db81bf042e177c0f642178b3616744bd832f200a3b7c4b341eda25e17ac2d48db2837f17ac2d487991b66166c2ce8976833f270489f89bc833b0104089417982f203961fe8014802746dc009912f0bd620848e2801507fa0404244819d01ca27a44ed87990b363b7c75089cb0d42183475640e58c5a039479789dd0ef23bc47908edf138906764f289e113b2166c0ce8f210f250676316876d0d321924306879282af46dc24f4013802646dc897832b119a232c04188c68267147c6cb4013a25e273c8db89d50c5a004c4e889d30bba08e47974013a25e273c8db89d507fa17ac00989d302f2020c192816c81cb17742f5911702f1030e10680b1042d030639982b6810718b4061407d8a62304a035cf630a2100fe01f82e9139900fe0ab803f01ca01f410c8014807f0ba419a8347000216dc17d815705d20cd40608783228208b405f81ed1f5e020c39f806b007e06743af89ac807f450405f80010b6e0bec174822d02ae131401f8fc302660a9c52484a7000217d455540c1800216dc16985ed000a01ac03080c1033e472c0df91c110990a9e8e582a7000a020a153d1cb2052073e3048a39039e28920cac60b0419036615880d9058900de14082cd048600dc16582c9002a02c4112819504ce0af20cac0bd032900de01b8199059a049c1214037806e0a9a182c0b10d050bf60e1826703c905ee2dc817a810f0ce4318808682970ff40a5400380060c9a17cc00313c502c600180b0802b000c00a42ed800615aa175c00312750b8600189b08597000c56042c58006225215ec003117d0ae600189928563000c46742af800627aa153c00310ed0a56001890c8527000c501428380062502140c00311d909e60018a0684cb000c4ff42578006267a121c00311bd08d60018910844b000c48a4221800623da10bc00310c1083600189c28417000c4944205800626e2101c0031349080600188aa83ef000c4b141e5800625620efc0031241070e0018970836b000c4c4419b800625fa0ccc003108105ee00189de8243000c4eb411d8006241a070d0e51e09030e2ee83810922050a02ac0e1024100b6061905b0386416c50780c3045e3dbc82d802d00aa082440d811d0226206c104905b018605ec0168055045e3dbc08e80e105ca06cc19c81f71fc20afc090c6a31f11047619c811d16ce023208ed0ff0d4a2a84876887880ab416c061819703bd00b6061905b103606cc2008107005a065c0cd822e805b206c82d8401020e039c1ff80c302f60bac8a082091e3616d40d9879504020794101820503323dbc01682bd05fa048402a811d212a176208ec447036901560ed85130a3210ac224402d856a3f940168137023a137c02a8440805b163420a802d0c65080682d81c38b0a070c2d041e59036416c2da81b321fe0ffc20081070406065c7b78795053a076c2898519082210ac216844883bf283c11741db826e00b424f41b5a0be082a061c81b20b6030c11281b3036a080c8e78764836b026408190528187416c40d81b304120ce406180e5025a079413d8301051640c438540c38132030c7a18fcf20a60a0c0cb819ba0621584101417b8412284c7964179870239c20bbcd25071a36220afc3310bba18b40a141479cd6445c69c414389ea19d43bd877d1e7e1a6c0a1845c827b195432b81dc82530b8c838412780062e4a086c2af1f1504262c2836c820313841f440e98b5e0d8c00540c585920b4410040af8922193a056c489069d02ae27f8a8c81530f44877409b875a0a54847809a8117022c4c1860d12d1022e305860f12d9015628984ca809b18b4198864c806f000c5c340238006280200bc06d00e24112009c5df05d9000e01180170026000c080810d143e237200bc003110e000c26880ae8027005c009805500062a0445840178026015400b8685009a04f2009c00311c213c400180550026015400b831d09e213440808685006e1734247862d1e5a142c0cd80a30f1100de26880032292235c3a280a9006d015600181da806f1b0c3818456802f000c00b826f11a5005e268800306ae21aa009d1ad1161000e05584d1006e000c00b801309120154272808b081a06d43a283608117000c08084b3011612348e483d5090222f42db80c50211022e07c810111ea0434045831302be238c7d388b480ab02ac26a8037120613c42688003020213bc21f83d51176015447440ab806e005c00984d1020223e4246891312121d7450f889680ab16dc062404d891a1344278810104de238c35a850c806f005c009848f09321a1401b860d08662b0c45a403784f2210a00bc013002e000c2688101013a00dc50f84f1009a1b4c26880f9020208dc056850c809b0134441403794ba004a00bc01702020cd4009848f0d0a0834278868500aa103401b84e909a2194c24481010156055428284cb075e0ec428687450d86451c0928221088a0dcc0ef83f101d205340a3859308fd02ae278868509a202ac36986cb235a22e2055c2f91055015641f91ad2175) (ReplayFast.packedGroup 6 0x18044f7417b83023b2c0bd8ed48303060431a86411d85060676686371d7505ee31d8ec082e31fd44998307132d05ae3bc86cd15ad0516873911c827b0de48e98376825b44bc00b4127824e066208cc17b055d034e18c861a8143137411e80d281070c2c18a820280fb0b5c04a82bb1399015619d8a8702e20514177403d8a6a4352015c083066a466c897803d0c56015400a84e107fa00ac03e82b3055604d4065803f027a0f4c0508a6304c6248a050ca63125501f6015808300aa046419a919b1dbe3c8c460840f1159015608c860d01060cd48cd803d00aa13841fe802b01420acc1558135007e04f41e9816b025a161c03e801882d7020c08c860d00aa02841fe8ff502d504f619a858d1f120a2c34e9189027a0d143db4135848e0f3412540a1866a020c1a382e71e4600ac1fe919b007a02847c48249037a04b631985350bde168c00c40a1866a020c1a382e703d20b9479183fd01420464897803d0c563b7c2808ff522fa076c00e82190226043c06585690b6e3e3c3b38eed1dca35640d0402b807a0cd40154055866a00f4096802b83660b5c4e6904305ce1fb48c9805505163e34015412d807a0cd40c0831b04123c8c0f482b3025a092409a828b0531060608c860d010644bc01e862b03020b3c1028f8f0ece3b940f24181810600f4315912f023206040f2c95f03433cbc12241818c1a0c443bc877b1de21a64542830d0c96255209ac33504920d5483541199dbe04d4041912f02320cd401e82d712320aac1598181068a098c49287750e920a2c34e858d007e04f43db41819dbe0cd48b2834d05ce06041244135807a020c19a919b0c563b7c09a895f0ef23bc478a88e0826b3b7c09a8209116104d601e811905660cd42de824682333b7c04183351e46466c897803d0c56046449e89251e2a1d9c7728f2f1271046676f80831e460cd48cd803d0c56238408c88b0810704d41088082826b04d4041803d0c5608b40f2831709ba005c2dd865f07de077a09ac0b313e5048e059809482330fbc78a40af8cb6073429c40838162089201ec03d0162068409a82d7036a3b7c19a80af041a0c6c10481e9010502be13181b4810704b404187751e720a2c6a19025090d020e10485c504ee0ab201ec13505ae00f41648edf066a466c057912f002a225c47088f907fa0cc44848f4b01061dec48986991fea197448740af8b36467201ec13505ae3b7c01e801507fa3fd489782c90232227444388dd0c5a45fc3bd8699015e235208cc01507fa3fd426e8317225e048c08c890506623c848c687668233183408c41239fea048c44941e189c602c20d0c135007a3b7c16b86590cf208440f0820083033ce414581a10301084632c89ec83c3005412182bd0422423201ec03d1dbe00540f083fd09c2462c29441e18cb2176409b82eb0486348414a403d8cb219e409a8edf0cb217640b5851f223600f20b5cedf09ba0b5c164816b225e224446d8d710ba6240a0b5d12f0c1644f43b3876d1dca1a6400a84e102d6167432884890916148c28088931df224120b5c8811df2229209ac21703c23f14173913301960ce417282c1027e04d418e8f2306d63b7c11c82411e1e05aa120c241048b247c13189268483177412089170b3a18341678e31200638d2120c263110108e612082391246098c49542419376103c4c0421783c23f14173913301960ce417282c1027e04d418e8edf042e24f411c89f4842f3b7c0f08fc505ce04d4791836b042e24641318924842f3b7c0f08fc505ce44cc065833905ca0b0409f8f23042e266c11cc24f1df1085e0f08fc505ce44cc065833905ca3c543b38eed1dca35620f0c1e103d20ce47e282e506360afc0d98245002a085c100822d84c60af210bc3fd02223ea408742058b7616e44aa41e9867245ba0f0c24120ed07160e284c2839315f483141c58f1e0114779419f838207120c2c2d5148d052e1428b2481a7177c77e8b3f187e034c3bc40eb81d62fcc66d81c719a903ae0758bf103922fba075c1e1077d039e6a5910b213630ea06fc291185e0e9c1ce8e6c819310e406440db8ed23c9a01cc4e30071031e0e1825d03ed030637b83771e06020205dc82901d50086060916a802f008400b880901ce0cdc05880c6816702c433c4017816219e42f582f9004202c40099017012a005c74780b322363b22059c3970bea0e7c7348eb11d9e2c2464a4017802e3d9c36f807d1d9217d4767402180420be40a5405984f209741574021816219fc11b833d01ce0814145869d01760824123824d1ebe00841ff8eab0bea3a940168f3880430854009816301f20ed405e9177030a3dfc0cf8cf91d0e32e46458059012e008406d80b2817702c433f820501be0284058828b1346039c1a98809077a07a405d810b09760224301420580260a347af828d050e02c433f82171d1e287c0d9820505fa0e041358292842f1774102c02304ce08120f6c67912f106fe0df81ec829717ac0a541ed8572097410141bf84aa099c09040db81b61ab20cfc5f51d1a17d41cf8c90829702c433f8dc281bf0b842ea83ff1d55004e110814b037e08840718013065e0cec0a2876b13fa032c0cf822106761dac06f80e3077a004c1fe8219096e09644b741bf955208820cfc25b13f505e62948fe30a45052e12e801281c706fc4e6831b236e0cdc16c88210026)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc26d8f4b068241ba093c063002a01f42ee83fd00aa47142708efb0ef23bc40af88bd075200ac05e891309b62c9406cc5b720dd02b616480ac80fb018c02a91c5002a01f41d4813901b2038e0af882a81b3018c02a91c5002a0ea409c831b0bba03d444b83510ef21df434d81531e82033203ec82f01ea220a031cedf0486018c06c8225057a04747998ae3056200ac0cc826100fa080206cc063057a02c4134819880c7018c00a822501620664093812b04be0ac2031c23500c600ac158832f1dbe4014121406383321964176405580aa08d406c811c80ab005402a890500c60ea409c80e307fa00ac0a3406382e20ccc015919b00c505c609c883f104203d44494063827222f448988cd01c6137411e889280ab05dc06c883b00c6055413488b900aa1d9c77281711e460aa403a81a082e32c1c46540559042242418d84dd0a0628ac0aa8d71164a23642db82ab00ea2f3402a406381b205dc41d8597002a018c30b8be7222e0f440b8829480c705dc0314171911e20ec1968ff11195018e031808d0126002416b833714560d1c5e682e702e23b8a0bbc0d901c60ccc0158edf23360bfc484900511b102be3d080ae828f02f40e5810e81b3086408f9117027e0ab406c814709422084515851f0196177473881db1f123f543918e7502ee39b20a3c0e3028e10144108a2b0196177473e81db1f123f543918e811cf205de77882310bea2c9206cc11f222e05dc01581cb055e03642508ce6855f00541fe85eb083639c20bbc2ad023e445c09f8597055e05dc162840514ee06620bbc11f0a3e05da157c11f222e362a156c11f222e365a153c0150dfe0ab48b282af020a0a9c1908842854f0a9c137882a854f0c2c27f8c3f167e3b74065813f05923cc415342af8bba20ec13788e6855b03cc0668cce852b024c14a42ab9e461c2c15481a0854f0a9c41a826b1059037e16b81b301bd0a5e0d6883504d222ca0b2c165052e114c2278d34854f09b422a429d982a07ac6354299991608b462e4273845a305212dc25b045e1e1413942958b520942149c2190af50a466418c8b041e31aa146cc1703d63052143c07918490a167288e75041231da128c251182a30741028c1684ef09a4137820284e703e4137823884b709b4134826f12a109461288d7f04123632128c217046635e20b4c50117a503c607980f100d24712059c0b30809058e002837a820341fc3e681108177144c215401180220cc40808b5501750046008816311b224bc461905f04d622720b1c015066213fc05e83fd02c6469c0b441638d9a3bb44ad86f90875004626e83170202058c00a80bd0022234c47390b30b6e0b7a080c015017a0ff4015810f0196106c61f40bb817223bc79084d50ece23a477280bb093623ac8bf8b07111204b446240bb802a02e447787ab020202ec444424f8db6424c3a88f54849b3bf40ef415f8432047c0af41438bba050a124c0d7001509161228d8d1b4a07ac6bf4245848a083c1168d78848b362c1028d7c8483331466081eb197d08e611c885104b2218a11cc26d04be2572009c3a3002508ce1d28012845b0e84009407980f2004a110c497002508662488012842f0e7c0094211873a004a107c39b002508261cc8012840b0e5c00941eb872a004a0f4c3a7002507962cf801283930bdc10740218656008202bc0570391038e071801682c3058405841e1a0fe456c04d41db87f612a41fb418b9ea2062c33241bd8c8a15ec8cf813881d303a43d441a184120c6c19a8300830301843c8417b8bba066a0a9c80d00250456031877702a502e605c80e50161036e1b480128173005405c80b114de036c08a417183660ce430a416b8776004a05cc0b9022a00520adc0b10cee025205cc11301720c8c0f08fad0cd902e62b78113017a02e41bc409b8136004a093c0b1024d053600986cf1b0d047e1c0801281bf0ce481940dd8b36004a06ac62d107d030606f8012817f0f6480040a78aa22abc050c6930025013614e8012803713e402640138036238c76f88d5014e08840508503002a07ac244860d00263c8441b8a810eda22d434c831b0b7e273445040a7814e0882050c88b014220dc07a88f081431ebc11080f90056231c05080a7901e23e204ed0e502f5006e135809d003609bc429401b8656005406a801b0df21bec77286c31e9602fc1848075013a0cac110833f128621ec4d3894f2356029c50484a502b619c4092862b0182035e316857a8183140c0aa8bd3081a126c07683b11eb60dcc0a640bf817e0cac00d86f91dca3d2c37d8ef10d86282c39d8b45164a3c1c05181250b6e181c1198272817f0cac00d86f91dca3d2c37d86c301aa027419f83230b9a45ac2bd80c1000a02fc0cb8f711fb225ac4a140c184421bfc08f85cd064601d44a180d71412030426b8fcb07c5035e0aa85011e4e0c8c5e986190c260ec41d781dd029a18c4076401b81aa027400d826f1aea3c34164884b10f63e2c06b887d01ba17343c38f0881af1de404e832b0f02256c43640d5813a35d482f84ff06560ce41ac81b301aa05c437c8eed1dca09440b3895f05ea2c0a06ac2cd04ce265a04ec0150026222c184832b02d63e2c3bc868f0bba099c07c833f1dd62cfc06b80d506b623e416e809d116905ae13380750026269c4a180bd228209744ec809d1a8a3c4c0b58a0b0df2) (ReplayFast.packedGroup 6 0x12e07f80312196012c0098cc5006204ac86581f3197a17c4028412ba196158466440518062012c07f90cb0ace28cc1598fdf19ae33ec10d855e809703fc01890cb03e607f42b385610ac614c42a781c117e22fbc5fa8bf70066169c36a86dd127e1c1c7b3829500960dbc808841d0566014207fc0310aca15842998d810be23efc6c140818442224203fc025160a1ac2018c0810aca00c40fe8c4d0ac2159c03f8e3f0382376401286b10daa24fc3cb8fd51c8103b61558270810315842b281fd0062020462a85f11faa315a040c21101da159401780310afe00bc2b0856301fe0204058831d064609dc0cc40ff8cf203b601881fd0aca317472285610aca00c473380310ace15946ee85610aca00c403f81c1004a1ac436a893f14ae1e5c11b8fdf1cd101fe0f98df503e617c47ea8df6806307cc2b08031041201fc6ff85f11faa380203fc07f006208240178fd5026600c403f80270412159c2b081c101fe1b8c3cb8e8901da1b74383807a81ff01fc01880271e9e01ea076c5a70be2378203fc0310412004c0f981fd0ace15840e081711bf6377c2d386d5127e1e5c7ea8e7c806307f42b385610ac6153c0e08031185631a463280330b4e1b74383807f18c2107415d407f83fa159c0188c2b0382158463285a70dba1c1c019802f00f6147c635407b8a9e01fa018c1f303fa159c2b0854f038207ac018807b187a309c62080330b4e1b74383807f03fa07cc017851f188901fe2518419057500c638086d50062159c2b0854f03820a5403f803303220dbc13f8419026d01fe0fe8c310be23f54619407b8382159c0fe805f03d624fc52b9011046e3f7c6198051806600bc0fe85610a9e07047ef8c7f191a169c36e8707052a0dbc20c84a30a3e3252018c1f303fa159c2b08563038201ec018805104c231a46218c8f0d623eec36a893f14ae404411b8fdf192501ee5fe8bfb17f2300402f80330d621b5449f8a57202208dc7ef8c0280a3014421181fd0ace15846158c650512086c14a819280a3108c01881f303fa159c2a781c1052a0dbc3808709127e1a541c18c2700be295c80882371fbe30ca027c05f070d00be0f981fd0ace15942b081c11a96058401782730d621b5449f82a9038215940fe81f30ace352c15680ed005e158c11e81610ac209cc35886d5127e013c36e87070412343c14a855a809f313c6f98e390f2e295c1558e4c805f0ab407685671a9607cc0fe85650ac2158c2a781c12076013c7258c4f1be6393c6868d330436045c3ad802f1ca21064236849e809f0ab41bf80ed0912159c6a585610ac614c40e0804f1d5204ac03f8d12809f07cc156903b056e013c076856703fa15940b08d4b0ac6070435886dd0d521c1c07f807a809f01440278d2e81ff14c42a780ff002a0ed41b782a51976108c3b042b7855a03b42b381fd1a96158c0e08c7517fe01fc60342ad8ace07f42b281611a9607cc2b085630a9e070415c82ad056e31c463686b1083a0af636e870705770a541b742b785720adc0098e031d2a1ac436a893f0f2e3a5c87f81ab19d10ae615b8e4b189e37cc35886d50dba24fc35487971c9a43fc8868ce0856f0adc7238c4f042238e215bc2b70026082473542b798be07ac636427384e6392a076c1f301da07f42b085650ace05846a581c1056e31c43cd82a8856f35ec13982090be23f54738425f84be3932154cc4f18be30ec1548a57055708dc7ef40ed856e40ec2b381fd0aca05846a581f30a62070415583b522b63d9c51980ed0a62153c2518419057209a40d7819885733e5c36e870706de313c6f9875b1ca103b60768f7c855701d456d85330a620aaa15bc4350946146c6d1407f884601fa059c51f01650ace86581f31faa092a040c0b10102101a157c47322990ab663a80131d310aae8ad8f6723ae119a154c2a918be30ec8558c728553082412f87971bf10a561da801484f3147429f42739cde0824638417182e231940f58c7c84c3378c1048c3484572b3489e4147845610c42988147001a3d9a0fdc1fb05b5097e1048e70807b00f436342559a5a302c0e38d30847b39cc63a82091c9d08d61198c7084633964720821118ad080660f8d810412363a0e5cc251b0e06861048d9682fb05f463e8c55045a32120bec17d1cae07a472f417d8466004c75b417782ee319463e81eb18a905de0b88e57042238fa0b8c013041239ea0b0cd4b224200cc6274153842e30620a3c53306e20eca09cc0dd1b7104ae74a8e6f072234ea093cc1b041e305a071ce9d1ca6004c63c40d9983a09cc60d4087810e03da04ec6df013a3d9a011c0b104f2457c3b3872102fa008a03ec0b10331018e6c48d7b040a366a02acc79041239da00dc063002a138402a91c50036223c03e88b90752242418b84dd01c620ec1fe802b017a106c26d80d91049038e19680ad9f4e232a03ec01b00fa02b44848f1509ba1dc476d91ab005620ea056c01b00fa0584134883a80fb0954465401b80c601f400d817100aa471413480e2803701f42ee80ad1df61de47788255003600ac78a88d08037018c00a83fd034e19dc0b0815b0c0e14a446682c90912006a056c063002a0ff403e8055238a224c0938897034e19dc0b0815b0c0e14a40568884824f3c543b3802b1dca2b8c442407d80c601548e2801509c201f41fe812711060ea401580bd112e)) (q (ReplayFast.packedGroup 6 0x42c3ca827b0f190466058807d178230e407cc5b30c21009e109802f0b5a02c403e867f033202ac0ff80f90452065c089810b2072432c17c8026820f38dc11d8df081f3084c0df40ab805e16dc0478599002e02c40cc81070ea2042c05580f91e4607dc147824c8157032c00b81df016201f40da85b703862c943b38eed0155041e017808f04260bf400b81df03860ca4058807d036a16dc0cc85ff15a21b34051810b01962a5c0cd40f981f200be1f082130162066418285670b4216140178dbe81ff02c403e811881f302c403e8c36811f02c403e8679011d03b6031803b03390226044819c81cb047c2bd40b1823a005c07a82c4813f3e240e4408583d2004c730407f8532320a03dc3050c8501be23680a080c3009402b81b70b41015e2d480250d8d015669b84531d21005e02a80170c8501568db801a80a704cc72e80ff1905014613582388097138483740338b5200942d040279cd23a3c1048c94804b15942b08025004e07d47af82731faa17c4018c25f18e5009e2b380251a96009c2b285610ac614c40e080311c52392c7548e070066433c36a893f00960e3c1528ceb05160142025c027004a15840188e290ac63aa42b38d4b038215947258033219e1b5449f8e071cde017c52b90110095014602b8c731c5602140098eaf14663a5a018c1c10a9e158c2b08565004e00942b38d4b043600c436a893f0a6207fc1c7828b0d5e17c47388a571c1100c6018818d232e3872025c2371fbe3a9a01cc0551ca500c6019806f0262433c10d8ea8804b009401c8fd5005f17c46e14025805e014c0cc8401004a07d401385670aca15842b1851f00c2012c02885630ac215942b38027005e00940fa80530802066428f80610062012e0cc84e10096027c7ea812b0a56066442e8857108e057c88c81bd04421e3c42f4061805e014c0cc851f0802138401c802503ea009c2b285610ac608542dd806100f6069c025809f1faa4464434407b842a07d4028c051033101860cc8221043206f43c7887f0cee014602881a480a7014c013806102b6039433c406180a603941824053804a041c01c8531071e07d401385670aca025407280371c46389c6f88dd70b22337a01cc531004a0e3c01780270ac2158c02980391d16294c0f58ebf0a3e3b4201cc5610aca009c017802503ea14c41c780530072039404a851f00963f540978ebd1d1207ac73140398ac61584013802f004a07d40298061212e00e402880e5034901862b08565004e00bc0128531071e014c0308e251c3e07ac717851f1c6501862b0802503ea19ec0308e19046e08ec7ef8ece80c315842b28567004a07d4298838f038238647338e8d1bda05c452b4053833202c40918683006e38ca012c5650ac205cc7af8201005e01ec0cc85610ace0ffc8bb81731ebe009c2b285630382018401280f91c8631646ed805300fd00960cc80b11c46311c6e98683004a1ac42f8821b067e1b6471086ed01d903e605885670aca03e4106821b0cf2377207cc0270ace158c2dd860d04ae00dc33c834a80c300bc03d81990ac2159c1ff9177076a02c40b98f5f004e15942b1854f038206440ab8061032603e46164193843606540c9415782e602cc0ab41939e7a169a0abcf5f032501ee03d851f02e63d7c2b281570327068461241578912165203dc1731ebe159403d40f98412377a04fc04b013d00be2b2802f032606a407c84051ad63d7c09981568353064c01781f51ad5064e01780f9080a1594298851f032607d41c78d611aba07ac6ad41938a3e064c6b08c110026356a0c9c51f1ebe01ea0c8c013091201840f5841d185645d4624407b80f6306c2ca82091b1501ee1468013042235e2030c07b00c105ce01385310e69027e27080f1013e02641f341718066297a0b0c0091f29055e61281a10b2904ce14e82110026391203dc07b18b207ac63440ff84123a0a03dc2110026390a030ce5b1cfe0824640402f8352009c2b385650ac2158c01780ff035207fc66780f9080a1004270806100f6140c2928791089613040ab40ff8a62009c2b381ff071e03e420285650a3e03fc120412b945605cc1dc867a81ff009c2b381ff01f20c7c07c80270ac210142b1804b00a101ee7e48f6b07cd01467ea867b07720b8c794404b866a0d1c7ea8f28806300e433d402f805e159c2b281c11faa06ac37185f11eda360c2d38d52805f14c40d480270ace07fc1c785650ac209a46c08d8f23b63542013c0270ac200bc0f98d64804f158c2b0802f1b7603fc0e0854f0ac615842b381fd006200bc869829503e6012c028807b004e04ac1b78701127e296c2c081328257158401880ff005e434c2988f670832108c0958f7d19fd04ae07f8423083207042a785630ac2159c0fe8031005e434c14a81f3009614c47b3805100f605840958f7d1a15058636a893f00b604ce6de8a331b4d04ae013854f0f4d01ee6188c0d191e31f40198a331b7a016c3718f4f1eda1e9c1b740518a9e004c6188c41191e00cc20e836f0e0224fc0d5402f809603fc0f981fd0ace07040178c0f1822169c78081aa805f0144017856700f602cc6ab407b81fe009c02881c10b4e1b5436e893f0e0e012c07f802f03e607040d58d6b0a3e01ea028c0ff006214cc02880130be23efc6d4405181fe07f42b385630a9e07046078c1b1842107401982bd0b4d) (ReplayFast.packedGroup 6 0x1041bd85351f6243bc088807500d21f7c1ed80ab1f5a064a013c38d00c5000601a808f004e000400580d500f218b44544001800200d4049808f204628cc128400181ba00042d480b31b35009e01a85a90126037460e4001811e006c00a800103620254579827c8003000416d82531c5900062d4808f006a10e421b809304ea011414f82a300ba1b6c048843d004e16dc7d68223000215243a784fb0f9a152c0bf884e808b00d404982e3008a02467528e77042e31e2022c08f087a28cc88b82c6806b01cc08080a7002a04b40878075006a1e7c052403580e6029c0878111006a02440328015017a0bc417482fb09920004123815b0b6e0f7c7a48437008a07ec88d817a814f040400a8073011e03b417484c9000204ec2db811307be3d2405e80a7086e011400d81fa81db00540398075020216a408180ed0261040e096807302061e7c050410180e6023c080414780e6044408780671f51029603985a900c5011609680a506e610e4214843700ea04c42a883db017a0a840008253153a2d2457d80450512086c4ca413180e613f2052c373025a01cc21487ef005601d41ed815909b6044c0528090825b01cc0d24045867e0b6c0398d6e805f00bc04a90e308720f0c022819a8173307c05c812d1b1e08446d3412d816636fa022c04521f902e60038365010a05f405c80b3192208cc0598ec68173021400382351d3d001e00380dd036a06ac7af812d0172384c0e6813115ce064474f41319ebe384c0118ae700223adc74f83c3034e36f40989117037a114c6a0413195ce113405884cb08ea350402d86e70d7e1fa431b8d1721023b1205cc12d000e03740da8ae722b61b7c002901d02ae0f0c05c412d81ba021472f400781ba06d45738d8109a602c40a38131000e00147b386250a620dd4217812c836b2eec5b1856503e106ae06e8c55190a15942c481ab040e0de20d5c565147e2b9c8ad86df000a0dec0ab83c318e106a623c81a70b2645340a38f67000a04c20d3c02307860aba0a3c1470d15058e7b4838b0a62058a0c8c02f012a0f0c0c8819b08c63da41c5800f082d06960558da2832714c401981928343085c5ff419d858e0b6a0cbce9d18f2084473b417182e23ae20c9c28b032e064c0ce419181060254214819a82ef05dc2f88190833b17cc76741979d8e064e2fa85f11d910536059814c81b302cc0cb401381b2004c11981e91af9014e02980858b1200ca03fc07f010a3aec1198e5c8323064411881eb0325047608e805e832f365c0cb8205042e3172039c0730029066e0b484cb0362017a0ccc2111b19065e64582091cc1004e00980d8823b036400981e904660472009cda5002635fa093c12703d2085c6c541958162020c39c4193841231fa0c8ce7d0462004c633418d86920ccc770417b8bd600620acc02302b23caa0bcc0b10066015c23e41738066015c37241719d0a0844643401f803e3662025c219023e079473c40038096000a0b4c2790005057e7a98002817702ec001415b849e000a0abc169000503c60788002827b0ea40014115822a000a09ad093000504ce0e98002826304f4001412d838a000a095c1790005048e14d800282431654001411d8afe000a08dc543000504662a2800282170edc00141098f4a000a083cef3000503fe8e2800281f3069c00140c79456000a062ca1d0005030e8ac800281733fd400140b586fa000a058c501000502ae28a8002812b144c001408f8936000a041c4df000501f6281800280f719dc001407387fa000a035c5270005017e292800280b3148c00140378a42000a017c519000500b628b8002804b138c001402389c2000a00fcd8903d635ea008c003004604b4016802f004a223c4738011003d0096001802f005a008c0968025002a0ff401b80498bea366a01bc5dd062e13744128b250fee2222017c02b004500b6011802b004604b401680490172225a016c023005a00bc08d8577113d00be01788e7092a3bac09f80cb06720d9c0d98134805f0c2400f84ff0bba12547758edd027e032c1648f30805b13fc01180b9121223bc2ee8eeb0612031476e40278e2a3a92012c003004a00541fe8d9f0066015c2d485750b12162c00581c11b12357c02f90110bba02d43744025800600541fe85851fde000c270858500d5008e001841b0bd600541fe8d9e802f394463b82331d45000e00b80b100fa089416280030046090c79087671dca3be408e4003802e0b14058807d044a000c0cc8281006e0c14194849300e5008e19980b100fa07b2001c0030b1600ca001c5a9000602c40fe802500fa16842c2867900460ac40838095006d008e001802503fa168402b8108800716a400182d7004d000e01681bf005a02c403e8059004e00b4164808f002e008c2db8b250ece3b9400181211dfa0a0a001c017000601ca011c07b01620664011917703f2031a011c0231b7e097407f4023802e02c40cc81210506008c132402d804e023c058819900fa00bc2d481f9010645dc0164083816201f404180c30156099c47740ab816200ac0cc4083804e02ac16480b1033200ac00b820b010612d410140ab811e00bc2dd8dbf016201f433c402f802e02c403e85b7005e06d40ef817b23223bea017c561016201f401789f701f21742017c76320b5009e0588199005e02ac0ff805d004e04641148227032e))) (q (q (ReplayFast.packedGroup 6 0x2c400c849f00fa15ec014801f01b640742b280090d8e03a2014c0b102c6078200cc029016201f4558907f003200a401580b115620442015c011005202c403e80ab02c20002014c02f005202ac0004029805200aa01cc0110162035a015c01101620922014c02b016200a48a680c0805302c48a680b1005a00ac03e8028805700bc05884af097200e4042802b0d6e161c7f784408057004401680b1005615ea01cc0b1007a004401780b10af602140b2402f802202c4017402b9a560154228802b1d8500de008883c805f0ad412440259ed6132a00cc02d0051001600880f2800304e400080c9012607f403040019a5600dc0028073012a00e429e8531004a00bc3a08015000203746dc86a7010a015c2c5804308361774516883b054e0062021cd1f1c363a3c7698753192900960128db9010a072a012c037000a12240128c24807300cc09c402584660482002c037000a1664048802518f208cc7298a331d6a18d40f18eb2804b00142cc8091006e01d42c98c790466394c5d58eb50f5a14c429e8437236a188424f8375004a057c1e48466800b31e401b8d2b1d4a00e48108d15002a001473b80571d6a3fbc29e858b00861d4c7054039810a00e201bc045032e038c01b8e9d1d4a07a463c4037a2b602c4084803700463e02022c0751a56011403f8049176e320c75d82171d06012c76180ef07860f3c1e88f5f017232dc70881d500b61b8c3748f6d0d52063c2fc8de719ea439c0ab87cc8097320c10b8e83176e013a024c0450092012c14881e904223a1a025c04b00fe013e03a81a8809729340f48bc88093011403f80111a56012422980470162120c80490e7070a02a405c8f5f009618ec645404b83d237ac65c8e170ab2087c3ad4049992e07a47664045808a00440248173008e00ac02b8ec2809301140088d2b08a205cc023c01b0af50116008804502e6006c2bd805700a901160dc80530022159484383cf016a02140b9805700aa06f2002c6df22b60014084901c8057116c2278d3e801b00340814029801a00442bd800f01860f441538d97023e20ec00cc3431171003600c800d001e0114044849f025a01d42148adb017e01246ce400d80322b6c6d180ab093e006400780750af602f40b0803b011a00340158d25008a070421c84370852252405291bd011a01947c48d891abe34046618ca31b3e045c0148097047e188a015c49f010610a41bc8da315b614cc05591248033127c03a800f00e602540598af304fa1002007c063029a0912003d01f2026013a000c1c10b5200040158007024e012c03c80070056000400780c1009a0f3c1e88019008e0f0c0088a3b147231ec0ab82928097001c0158001001e030402683cf07a2006402383c3002201d40f2883b00a2012c0ab8b7b04222eb2025c011009615ea028ca3918c6055c0724019809a00440e08018808f1af4026400fa18e00ac0008007009a03041e783d100e6011c43a800e808f00ac0008007083607942f58170800300ac00390c7000203640504001a18e0704000802b0046010c1e780b321ce011c7f6813105b607bc0c5404780860f3c062802f038200ac00090e700e6431c00380d30115010e863802b000e02f201ac2c31fc2062404f402b83820044049401984b6163a007c26d04c620ba003cf5f010a070400386ab090d001e04280071ebe0704007803514660e3401580430126067c0ce8019067603cc06680ea8087118c1c68a33038202c47af81d705b606748db82f302b2051c152806d010d00ae0038085001e00d4231838d038202c407f804300e606bc03a81470712056401580f6808700d40428f5f0382024c0738f5f0166050201ac1c10022024c0038085001e026c05880230239006619c819c801f3d7c0e0907f229a445c00d8045002215ec02e8dcd022a114c11681e918b5001e0e0902f002207040338f5f000e0f3c09d8152800f003c00c80350382019c7af8b0f0e82001c8738047034606ec0218785000204a4099810709721f3488b852d02ea0332003c0350e820f0c0e0806706ca001c7af80af0046288411783e5043a014403b824b01622f4c265837b08ea28b485340518382060c12c8856806b3d7c0e080670a6215cc7b382a503a201c4125805101fe0332007c00f0a663efa007d073000a003c83d80b11ebe070403380af06f600d40e78bd280a3070402841539c0a07342b6413b83ce15b2033c0670c0504c633d81d8823718b402b800a822b373412a8453191238540e38de8822701f4516405580aa3a0a045c5d90166022c6da8d93042e3092045c871050e022a088d07f01b5043e01180588217049c60e81991b49040e6d78db9041e365a080c67b00bd03be039840081db01f48de808d02de003c08a40d5811e0652020c40d02f20102064c0731b4501766e6805d03d2095205ecd8902a6366a017ca29005d02de8d28092814f01f430240038216046c00140a58016349422d8d8880bb3024602822d181501060478012806b0ebc1d881dd07120072013c035004e41a460c4035804e41a4022846f00020324020814f006a439c09f805d00f220ac27f83dd01a620d416880b680bb009c022814f02a200d4000882d1102017445280cf198501060208d1080bb0174853837680bb429c7e480ef0dee000a022c001093d01060d08d0e806b009c83480010226) (ReplayFast.packedGroup 5 0xa5a009c0f500250176004812a80b700440ae40598012048a02ac011030d014e00880090e71014600890a6809f00442bd404b80120462024c32d002501164a7801280872a04009403d8022033201dcced002500e60088fc8806f03f4009403581f6004a018c269002500be1378012805b002403540298012017a013c00900b1009600880090bda0092007c0110012008c02c81550216003c1e1803b099646f4076847702dd005e0048016800f1774003401380260052010c01100510076004810e802f1f3488b816e8027002400e8013067e008c0808017005a004c3298155004e00840658009002e0cec77a402180220cac19f8021090a15ec1d58156805b004441d4027804e004c008883d107604344194027805a00240088023003a0164009826b004e20b2016c01304ce004441740278022004c19f8f1d030d008608f8f8b0bba1df434d81da803b00748db8016803b004441f801d002e004c053813f004200da00ec011002e023c41f801d209a0cec0b6811b001d00760088013003a3c9c133882e803b00442448013003a023c41f883b023e18b41958142803b00444218011002600744178027107a2c5c092826b030a20b2013c0110e6100761338012802f004400b8013067e09ac0d6818720be20b200bc0111055000e004849f0ca60cec0538ef500060074013808520fe005a013c011001e0a147ea8ab1016e0c7a00ec0570726003a009c011106a004c00d4003801205541b9842907b2000a009c02d00ea0374009807b0166007401782d700c2023c76f8026805f004404785a90126009c18c827505a60d7c0a2806e804f00441ee8030803b0024059808f02920544238846502b2007401785a9004d00be008807b0f7a00d41ee802f006100d616b8333063209d436b8f73028a034480681348063004443885d9026e3462017c01100f63f540708edf06d621c409b812f1a39004e008808f0f820004238813707ba346c01985a90b16004a016c0090046017c00891b700f6210c41584dd10763be43bc8ef11ae23b7c419402b8022002403d808f01aa103408489c9008100a606a8040803f004407980cd19ed006680e803080270b5c0c6400d836202ea004c0090162006a004c011003e00a401c8013001a0cc4004807d09d6257c082877f0da2059c135813f003206cc41680cf114900a6008807d0199007e006803916260044006833101622a442bd4019816200d2009c0110162032c0068b510af50036006807d04de2222006c01100fa20aa004c0190162127c004915b20fe058c00940098022007c01680b10032127c03e857b001a2ac402b816b01d2002480e401f8022)) (q (ReplayFast.packedGroup 4 0x17ac01d8884800b003400280c70036223c00481790b523f5420688910442177467980df0079002600680dd000a031c00480150046006c00980531122088467880371969004e0068005018e223c06e8009002a006c0098221112200ac44b85dd0062052c44185b710ea17ac00f401398f633c401a8cb4800b006c8db800d01ba002444780050096225c2ee80310296107c44140098012005400e818107a20f5c009804d1faa05da009c0090132005400e8063007e0f5c062801b07a2004c1e3806d097e00e404e80ff08ea019200ec01d002900260638009001a131400a80230036009c06e817907a22eb400980808013003406380a3002a008c00488910052003403d822b112d002600d840d002a008c033804107960022010c0690049004e0478020801b004c006404381ba36e406e8da5016601aa006c00d1212011c02188b8801b011402480f9018a01ec02c804b15e603bc1e2800c808b01bc0238073117201c40224073936a010c50840718d921dcc0388317227e3c544da4071806226ea037c04900f6000409f806f0e2e1b02037c04700de00c44da406f808a22e2035c0dd1b35012602f8047802a011c01788e6808f04f4484804901590026004853e80230044023406780220352032c00902d1018e00880f080c30044153405f8022) (ReplayFast.packedGroup 3 0x2a00140018001000e02cc37f805e800f0014003804f0c5a002c0048007002e01d402b800e800f46dc0044001800a0374011867b005200046dc838d0b52015c0198fd51b2e0704005858b1b8618b40038d6a8007001402e800500aa000c004c005001a00bc4444003800a0054011802d0cf6044c0a780110c5a000a002c01b236e002400d8005002a008c03a80130166000423280208027003444785dd0012014400d800500b6023c00980851faa0062009c0050912010a004c00d018e001400480b300c2004a004c0c7000a1224004801d1faa010a00ec00d066a031c7ae80138062220a004c00d111e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26491 : (runProg 6 (evenMask 217) (s26491,get4 s26491 0) p26491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s26491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4386,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),(R Z5727 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6759,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z7601,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4921 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1310,(R (R Z6110 u16 16) u80 80),Z1310,Z1310⟩,⟨Z2238,Z6866,Z2238,Z2238⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7780,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z5027 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1499 93),Z6368,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5395 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z6584,Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4584 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z5974,Z1127,Z1127⟩,⟨Z2152,(R (R Z6790 u16 16) u80 80),Z2152,Z2152⟩,⟨(R Z2993 u124 124),Z7693,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z244,(R (R (R Z4942 u12 12) u76 76) u100 100),Z244,Z244⟩,⟨Z1357,Z6196,Z1357,Z1357⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z6937 u16 16) u80 80),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3341,(R Z7804 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z447 65),Z5203,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),Z6430,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2482,(R Z7291 u64 64),Z2482,Z2482⟩,Z3680⟩,⟨⟨Z931,Z5441,Z931,Z931⟩,⟨Z1832,(R Z6616 u40 40),Z1832,Z1832⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z7466 u16 16) u40 40) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4746 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z6014,Z1187,Z1187⟩,⟨Z2183,Z6813,Z2183,Z2183⟩,⟨(R u60 Z3066 60),Z7737,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4964 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 Z1409 91),(R Z6262 u40 40),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2322 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R Z7831 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z525,Z5263,Z525,Z525⟩,⟨(R (R Z1629 u16 16) u64 64),Z6512,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z7383,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨Z989,Z5497,Z989,Z989⟩,⟨(R Z1948 u40 40),Z6662,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2768,(R (R Z7484 u16 16) u80 80),Z2768,Z2768⟩,(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4808,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1213 24),Z6064,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2215,Z6849,Z2215,Z2215⟩,⟨Z3195,(R Z7758 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z329,(R (R Z4989 u12 12) u76 76),Z329,Z329⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6324 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2357 109),(R Z7129 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5333,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6550,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩,⟨⟨Z1005,(R Z5560 u103 103),Z1005,Z1005⟩,⟨Z1972,(R Z6708 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2797 56),Z7535,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4392 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R Z5761 u100 100) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),Z6772,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,(R Z7608 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z179,(R (R Z4926 u12 12) u76 76),Z179,Z179⟩,⟨Z1327,Z6134,Z1327,Z1327⟩,⟨Z2242,Z6872,Z2242,Z2242⟩,⟨Z3319,Z7787,Z3319,Z3319⟩⟩,⟨⟨Z392,(R (R (R Z5034 u12 12) u76 76) u103 103),Z392,Z392⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6390,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3641⟩,⟨⟨Z894,Z5410,Z894,Z894⟩,⟨Z1811,Z6592,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5986,Z1140,Z1140⟩,⟨Z2164,Z6795,Z2164,Z2164⟩,⟨(R Z2998 u124 124),(R Z7707 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4946 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u91 Z1389 91),Z6208,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2303 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R Z7809 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z476 14),Z5217,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1556 29),Z6442,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2486 u80 80),(R (R Z7305 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3710⟩,⟨⟨Z936,(R Z5467 u100 100),Z936,Z936⟩,⟨(R Z1839 u40 40),(R Z6624 u40 40),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7470 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z4770,Z87,Z87⟩,⟨(R Z1196 u88 88),Z6022,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2187,Z6830,Z2187,Z2187⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7742 u40 40),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4970 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1413,(R (R Z6294 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,(R Z7839 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u91 Z554 91),(R Z5287 u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1654 u88 88),Z6522,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩,⟨⟨Z993,Z5514,Z993,Z993⟩,⟨Z1956,(R Z6670 u64 64),Z1956,Z1956⟩,⟨Z2778,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2778,Z2778⟩,(R (R Z4115 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6074,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2221,Z6853,Z2221,Z2221⟩,⟨Z3207,(R Z7765 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z340,(R (R Z5005 u12 12) u76 76),Z340,Z340⟩,⟨(R u93 Z1487 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z7145 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3505⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5345,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1734,Z6560,Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3874⟩,⟨⟨Z1009,Z5575,Z1009,Z1009⟩,⟨Z1976,Z6718,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),Z7555,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4514 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z5821 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z7617 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4930 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1344,Z6142,Z1344,Z1344⟩,⟨(R u60 Z2250 60),(R Z6877 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3325,(R Z7796 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5042 u12 12) u76 76),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1507 29),Z6412,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7266 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3649⟩,⟨⟨Z907,Z5424,Z907,Z907⟩,⟨(R Z1815 u100 100),(R Z6600 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4737 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),Z5996,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2171,Z6801,Z2171,Z2171⟩,⟨(R u91 Z3045 91),Z7719,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4953 u12 12) u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u91 Z1394 91),Z6222,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2314 109),Z6965,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z7814 u40 40) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z505,(R Z5227 u103 103),Z505,Z505⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6494,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),Z7326,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R Z962 u27 27),Z5476,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 Z1906 109),Z6640,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R (R Z4083 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4788,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z6030,Z1200,Z1200⟩,⟨Z2198,Z6841,Z2198,Z2198⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7746 u40 40),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z310,(R (R Z4977 u12 12) u76 76),Z310,Z310⟩,⟨(R u60 Z1431 60),(R (R Z6306 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7082,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3465,(R Z7847 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u91 Z558 91),Z5316,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6534,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩,⟨⟨Z997,Z5533,Z997,Z997⟩,⟨Z1963,Z6680,Z1963,Z1963⟩,⟨(R Z2782 u120 120),(R Z7500 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1222 24),Z6086,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2225,(R Z6858 u40 40),Z2225,Z2225⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7772 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R (R Z5013 u12 12) u76 76) u100 100) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1491 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7152,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3589⟩,⟨⟨(R Z773 u80 80),Z5368,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1755,(R Z6568 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3878⟩,⟨⟨Z1023,(R Z5610 u100 100),Z1023,Z1023⟩,⟨Z1995,Z6735,Z1995,Z1995⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7587 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1107 24),Z5960,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2136,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2136,Z2136⟩,⟨Z2989,(R Z7626 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4937 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z6162,Z1353,Z1353⟩,⟨(R u60 Z2259 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3333,(R Z7800 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z434 65),Z5195,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),(R Z6420 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z7280,Z2472,Z2472⟩,Z3671⟩,⟨⟨Z922,Z5434,Z922,Z922⟩,⟨Z1822,(R Z6608 u40 40),Z1822,Z1822⟩,⟨Z2628,(R (R (R Z7461 u16 16) u40 40) u80 80),Z2628,Z2628⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4742 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),Z6006,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2177,Z6807,Z2177,Z2177⟩,⟨(R u60 Z3056 60),(R Z7733 u40 40),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z285,(R (R (R Z4958 u12 12) u76 76) u103 103),Z285,Z285⟩,⟨(R u91 Z1404 91),Z6244,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2318 109),(R Z7026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7819,Z3417,Z3417⟩⟩,⟨⟨(R Z509 u76 76),(R Z5239 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6502 u40 40),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2510 113),(R Z7370 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩,⟨⟨Z972,(R Z5483 u103 103),Z972,Z972⟩,⟨Z1942,Z6654,Z1942,Z1942⟩,⟨(R u56 Z2748 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R (R (R Z4091 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4802,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6046,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2205,Z6845,Z2205,Z2205⟩,⟨Z3158,Z7750,Z3158,Z3158⟩⟩,⟨⟨Z320,(R (R (R Z4983 u12 12) u76 76) u103 103),Z320,Z320⟩,⟨Z1450,(R (R Z6316 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u45 Z2337 45),Z7100,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3491⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6542,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3829⟩,⟨⟨(R u24 Z1001 24),(R (R Z5543 u100 100) u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1967,Z6696,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z7522,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨Z160,(R Z4859 u100 100),Z160,Z160⟩,⟨(R u93 Z1287 93),Z6094,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z6862 u40 40) u64 64),Z2232,Z2232⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7776,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z353,(R (R (R Z5019 u12 12) u76 76) u100 100),Z353,Z353⟩,⟨(R u93 Z1495 93),Z6352,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),(R Z7162 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5377 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u100 100),Z6576,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2579 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩,⟨⟨Z1030,Z5645,Z1030,Z1030⟩,⟨(R Z2001 u40 40),Z6750,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2895 49),(R Z7597 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4388,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5738,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6760,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R Z7605 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4922 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1321,Z6114,Z1321,Z1321⟩,⟨Z2239,(R Z6868 u64 64),Z2239,Z2239⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7781 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z380,(R (R (R Z5029 u12 12) u76 76) u103 103),Z380,Z380⟩,⟨Z1500,Z6378,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5401,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,Z6586,Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z5976,Z1128,Z1128⟩,⟨Z2156,(R (R Z6791 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z2994 u124 124),(R Z7696 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z247,(R (R Z4943 u12 12) u76 76),Z247,Z247⟩,⟨Z1358,Z6198,Z1358,Z1358⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3351,(R Z7806 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z455,Z5206,Z455,Z455⟩,⟨(R u93 Z1535 93),Z6434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2483 u80 80),(R (R Z7298 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3682⟩,⟨⟨Z932,(R Z5454 u100 100),Z932,Z932⟩,⟨Z1833,(R Z6618 u40 40),Z1833,Z1833⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4749 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z6016,Z1192,Z1192⟩,⟨Z2184,Z6815,Z2184,Z2184⟩,⟨(R u60 Z3067 60),Z7738,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4966 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1410 91),Z6270,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2323 109),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7832 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R (R Z5269 u100 100) u103 103),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨Z1639,Z6516,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u24 Z990 24),Z5501,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,⟨Z2769,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2769,Z2769⟩,(R (R Z4103 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4815,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6066,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2217,Z6850,Z2217,Z2217⟩,⟨Z3198,Z7759,Z3198,Z3198⟩⟩,⟨⟨Z331,(R (R (R Z5002 u12 12) u76 76) u100 100),Z331,Z331⟩,⟨(R u93 Z1484 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z7130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩,⟨⟨Z724,Z5335,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6552,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩,⟨⟨(R u24 Z1006 24),(R Z5561 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1973,(R Z6710 u64 64),Z1973,Z1973⟩,⟨(R u63 Z2807 63),Z7536,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4414,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z5766 u100 100) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2107,Z6773,Z2107,Z2107⟩,⟨(R u60 Z2958 60),(R (R Z7611 u40 40) u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z4927 u12 12) u76 76) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1329,Z6136,Z1329,Z1329⟩,⟨(R u60 Z2245 60),(R Z6873 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3320,Z7788,Z3320,Z3320⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5036 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1504 29),Z6394,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7210,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3642⟩,⟨⟨Z904,Z5418,Z904,Z904⟩,⟨(R (R Z1812 u100 100) u103 103),Z6594,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4734 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),Z5990,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2165,Z6797,Z2165,Z2165⟩,⟨Z2999,(R Z7708 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z263,(R (R Z4947 u12 12) u76 76),Z263,Z263⟩,⟨(R u91 Z1390 91),Z6210,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2306 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,(R (R Z7811 u40 40) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z478 14),Z5220,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6444,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2487 u80 80),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3712⟩,⟨⟨(R Z957 u27 27),(R Z5471 u100 100),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1871,(R (R Z6626 u40 40) u64 64),Z1871,Z1871⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7471 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4774 u100 100),Z88,Z88⟩,⟨(R Z1197 u88 88),Z6024,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2188,Z6833,Z2188,Z2188⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7743 u40 40),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z300,(R (R (R Z4971 u12 12) u76 76) u103 103),Z300,Z300⟩,⟨Z1424,(R (R Z6296 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 Z2328 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,(R Z7841 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u91 Z555 91),Z5305,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1655 u80 80),Z6524,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨(R u24 Z994 24),Z5515,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1957,(R Z6672 u64 64),Z1957,Z1957⟩,⟨Z2779,Z7490,Z2779,Z2779⟩,(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6078,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2222,(R Z6855 u64 64),Z2222,Z2222⟩,⟨Z3208,(R Z7769 u40 40),Z3208,Z3208⟩⟩,⟨⟨Z343,(R (R Z5006 u12 12) u76 76),Z343,Z343⟩,⟨(R u93 Z1488 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z7147 u40 40),Z2382,Z2382⟩,Z3506⟩,⟨⟨(R Z750 u13 13),Z5347,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1735,Z6562,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩,⟨⟨Z1017,Z5579,Z1017,Z1017⟩,⟨Z1990,Z6725,Z1990,Z1990⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7556 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4515 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5845,Z1091,Z1091⟩,⟨(R u109 Z2122 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z7618,Z2978,Z2978⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4931 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1347,Z6146,Z1347,Z1347⟩,⟨Z2253,Z6878,Z2253,Z2253⟩,⟨Z3327,(R Z7797 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5045 u12 12) u76 76),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6414,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2466,(R Z7267 u40 40),Z2466,Z2466⟩,Z3651⟩,⟨⟨Z908,Z5426,Z908,Z908⟩,⟨(R Z1817 u103 103),(R Z6602 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4738 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R Z5998 u40 40),Z1146,Z1146⟩,⟨Z2174,Z6802,Z2174,Z2174⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7726 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4955 u12 12) u76 76),Z270,Z270⟩,⟨(R u91 Z1395 91),Z6224,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2315 109),(R (R Z7015 u40 40) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,(R (R Z7816 u40 40) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5230,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6496,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2507 113),(R Z7354 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨(R u91 Z967 91),Z5479,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1920 u103 103),Z6644,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R (R Z4084 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4789 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1204 24),Z6034,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2199,Z6842,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7747 u40 40) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z314,(R (R Z4980 u12 12) u76 76),Z314,Z314⟩,⟨(R u91 Z1440 91),(R (R Z6310 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2334 45),Z7088,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R Z7851 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z560 u76 76),(R Z5317 u100 100),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1659,Z6536,Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨Z998,(R Z5534 u103 103),Z998,Z998⟩,⟨Z1964,Z6690,Z1964,Z1964⟩,⟨(R Z2783 u120 120),Z7512,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4836,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z6088,Z1254,Z1254⟩,⟨Z2229,(R Z6859 u40 40),Z2229,Z2229⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7773 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z5014 u12 12) u76 76) u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1492 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z7154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3591⟩,⟨⟨(R Z774 u80 80),Z5371,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1756,(R Z6570 u40 40),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3879⟩,⟨⟨Z1024,(R Z5627 u103 103),Z1024,Z1024⟩,⟨Z1996,Z6742,Z1996,Z1996⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7589 u40 40),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,(R Z4339 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),Z5962,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2145,(R (R Z6786 u16 16) u80 80),Z2145,Z2145⟩,⟨Z2990,(R Z7629 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4938 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,Z6184,Z1354,Z1354⟩,⟨Z2269,Z6894,Z2269,Z2269⟩,⟨Z3335,(R Z7801 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z440 65),Z5197,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),Z6424,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R Z7282 u64 64),Z2473,Z2473⟩,Z3672⟩,⟨⟨Z923,(R Z5435 u103 103),Z923,Z923⟩,⟨Z1826,(R Z6610 u40 40),Z1826,Z1826⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z6008,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2179,(R Z6810 u40 40),Z2179,Z2179⟩,⟨(R u60 Z3060 60),Z7734,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z286,(R (R Z4959 u12 12) u76 76),Z286,Z286⟩,⟨(R u91 Z1406 91),Z6254,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2319 109),(R Z7045 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R Z7822 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z510 u78 78),Z5242,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6504 u40 40),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2511 113),(R Z7372 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3738⟩,⟨⟨(R u91 Z979 91),(R Z5486 u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1943,Z6656,Z1943,Z1943⟩,⟨(R u56 Z2749 56),(R (R Z7480 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R (R (R Z4092 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4803 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1209 24),Z6050,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2209,Z6846,Z2209,Z2209⟩,⟨(R (R Z3180 u61 61) u64 64),Z7751,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z321,(R (R Z4984 u12 12) u76 76),Z321,Z321⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z6318 u16 16) u40 40) u80 80),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7101,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3493⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5325,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6544,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3830⟩,⟨⟨(R u24 Z1002 24),(R Z5545 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1968,(R Z6698 u64 64),Z1968,Z1968⟩,⟨Z2787,Z7528,Z2787,Z2787⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4860 u100 100) u103 103),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6096,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7777,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z354,(R (R (R Z5021 u12 12) u76 76) u103 103),Z354,Z354⟩,⟨(R u93 Z1496 93),Z6358,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7168,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5380 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1762 u100 100),Z6578,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2587 49),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3883⟩,⟨⟨Z1031,(R Z5708 u100 100),Z1031,Z1031⟩,⟨(R Z2002 u40 40),Z6751,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2907 49),Z7598,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4390 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),Z5741,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6769,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2942,(R Z7606 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4923 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1322,Z6118,Z1322,Z1322⟩,⟨Z2240,Z6869,Z2240,Z2240⟩,⟨Z3317,Z7783,Z3317,Z3317⟩⟩,⟨⟨Z383,(R (R (R Z5030 u12 12) u76 76) u103 103),Z383,Z383⟩,⟨(R u29 Z1501 29),Z6382,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z6588,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,Z5978,Z1138,Z1138⟩,⟨Z2157,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2157,Z2157⟩,⟨(R Z2995 u124 124),Z7700,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 Z256 14),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1359,Z6200,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R (R Z7807 u40 40) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z459,Z5209,Z459,Z459⟩,⟨Z1553,Z6438,Z1553,Z1553⟩,⟨(R Z2484 u80 80),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3684⟩,⟨⟨Z933,Z5459,Z933,Z933⟩,⟨Z1834,(R Z6620 u40 40),Z1834,Z1834⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7468 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4768,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6018,Z1193,Z1193⟩,⟨Z2185,(R Z6817 u64 64),Z2185,Z2185⟩,⟨(R u60 Z3068 60),(R Z7740 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4968 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1411 91),Z6278,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2324 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7834,Z3455,Z3455⟩⟩,⟨⟨(R u91 Z550 91),(R Z5270 u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1645,Z6518,Z1645,Z1645⟩,⟨(R u113 Z2516 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨Z991,(R Z5511 u100 100),Z991,Z991⟩,⟨Z1953,Z6666,Z1953,Z1953⟩,⟨Z2770,(R (R Z7486 u16 16) u80 80),Z2770,Z2770⟩,(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4816 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1215 24),Z6068,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2219,Z6851,Z2219,Z2219⟩,⟨Z3205,Z7760,Z3205,Z3205⟩⟩,⟨⟨Z332,(R (R Z5003 u12 12) u76 76),Z332,Z332⟩,⟨(R u93 Z1485 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z7137 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5341,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1712,Z6554,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨(R u24 Z1007 24),(R Z5564 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1974,(R Z6712 u64 64),Z1974,Z1974⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7546,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4416,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z5772 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),Z6774,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2959 60),Z7612,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4928 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1335,(R Z6138 u40 40),Z1335,Z1335⟩,⟨Z2247,Z6874,Z2247,Z2247⟩,⟨Z3321,(R Z7790 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5037 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1505 29),(R Z6398 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7249 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3644⟩,⟨⟨Z905,Z5420,Z905,Z905⟩,⟨(R (R Z1813 u100 100) u103 103),Z6596,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4735 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),Z5992,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2166,Z6799,Z2166,Z2166⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7711 u40 40) u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4950 u12 12) u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u91 Z1391 91),Z6212,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3372,(R Z7812 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R Z483 u12 12),Z5224,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1567 29),(R Z6446 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z7314,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3715⟩,⟨⟨Z959,Z5474,Z959,Z959⟩,⟨(R u45 Z1873 45),Z6630,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2681,(R (R Z7472 u16 16) u80 80),Z2681,Z2681⟩,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4784,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u88 88),(R Z6026 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7744 u40 40),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z308,(R (R Z4973 u12 12) u76 76),Z308,Z308⟩,⟨(R u60 Z1426 60),(R (R Z6298 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2331 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R Z7842 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z556,Z5313,Z556,Z556⟩,⟨(R (R Z1656 u80 80) u88 88),Z6528,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩,⟨⟨(R u24 Z995 24),Z5516,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1961,Z6674,Z1961,Z1961⟩,⟨Z2780,Z7494,Z2780,Z2780⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4828 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z6080,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2223,(R Z6856 u40 40),Z2223,Z2223⟩,⟨Z3209,(R Z7770 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z347,(R (R Z5007 u12 12) u76 76),Z347,Z347⟩,⟨(R u93 Z1489 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z7148 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨(R Z771 u80 80),Z5350,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,Z6564,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩,⟨⟨Z1018,Z5603,Z1018,Z1018⟩,⟨Z1993,(R (R Z6733 u16 16) u80 80),Z1993,Z1993⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7560 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4516 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5954,Z1095,Z1095⟩,⟨(R u109 Z2128 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,Z7621,Z2979,Z2979⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4932 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1348,Z6154,Z1348,Z1348⟩,⟨(R u60 Z2254 60),(R Z6880 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3328,(R Z7798 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z406,(R (R Z5049 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1509 29),Z6416,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R (R Z7271 u40 40) u64 64),Z2467,Z2467⟩,Z3652⟩,⟨⟨Z920,Z5432,Z920,Z920⟩,⟨Z1820,(R Z6604 u40 40),Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4740 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R Z6000 u40 40),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,Z6803,Z2175,Z2175⟩,⟨(R u60 Z3054 60),Z7727,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z276,(R (R (R Z4956 u12 12) u76 76) u100 100),Z276,Z276⟩,⟨(R u91 Z1396 91),(R Z6232 u64 64),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2316 109),Z7016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R (R Z7817 u40 40) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5233,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1581 93),Z6498,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z7362 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨Z968,(R Z5481 u103 103),Z968,Z968⟩,⟨Z1924,Z6648,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4087 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4791 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6038,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2203,Z6843,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7748,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z315,(R (R (R Z4981 u12 12) u76 76) u100 100),Z315,Z315⟩,⟨(R u91 Z1441 91),(R (R Z6312 u16 16) u80 80),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2335 45),Z7089,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,(R Z7852 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6538 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3826⟩,⟨⟨Z999,Z5536,Z999,Z999⟩,⟨Z1965,Z6692,Z1965,Z1965⟩,⟨(R Z2784 u120 120),Z7516,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4849 u100 100),Z139,Z139⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6090,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2230,(R Z6860 u40 40),Z2230,Z2230⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7774 u40 40),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5015 u12 12) u76 76) u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1493 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),(R Z7157 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3595⟩,⟨⟨Z776,(R Z5375 u100 100),Z776,Z776⟩,⟨(R Z1759 u100 100),(R Z6572 u40 40),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2575,(R (R Z7441 u16 16) u80 80),Z2575,Z2575⟩,Z3880⟩,⟨⟨Z1025,(R Z5630 u103 103),Z1025,Z1025⟩,⟨(R Z1998 u40 40),Z6743,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7592,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4560 u100 100) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1111 24),(R (R Z5970 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2150,(R (R Z6787 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2991,(R Z7689 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4939 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z6190,Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3337,(R (R Z7802 u40 40) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z441 65),(R Z5198 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),Z6426,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2475,Z7287,Z2475,Z2475⟩,Z3675⟩,⟨⟨Z927,Z5436,Z927,Z927⟩,⟨Z1827,(R Z6612 u40 40),Z1827,Z1827⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4744 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),Z6010,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2180,Z6811,Z2180,Z2180⟩,⟨(R u60 Z3061 60),Z7735,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z289,(R (R Z4960 u12 12) u76 76),Z289,Z289⟩,⟨(R u91 Z1407 91),Z6256,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2320 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5245,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1593 93),Z6508,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R Z7375 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3739⟩,⟨⟨(R u91 Z980 91),Z5488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1945 u40 40),Z6658,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2750 56),(R (R Z7481 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4805 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6058,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2210,(R Z6847 u64 64),Z2210,Z2210⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7753 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z323,(R (R Z4985 u12 12) u76 76),Z323,Z323⟩,⟨(R u29 Z1468 29),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7106 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3495⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5329,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3854⟩,⟨⟨Z1003,(R Z5549 u100 100),Z1003,Z1003⟩,⟨Z1969,(R Z6700 u64 64),Z1969,Z1969⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z7530 u64 64),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩,Z4248⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4866 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z6098 u64 64),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2236,Z6864,Z2236,Z2236⟩,⟨(R (R Z3313 u124 124) u127 127),Z7778,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z5023 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1497 93),Z6362,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2397 45),(R Z7169 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5388,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1763,Z6580,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3884⟩,⟨⟨Z1035,(R (R Z5709 u100 100) u103 103),Z1035,Z1035⟩,⟨Z2071,Z6755,Z2071,Z2071⟩,⟨(R u113 Z2921 113),Z7599,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4391 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z5745,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6771 u40 40),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2946,(R Z7607 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z173,(R (R Z4924 u12 12) u76 76),Z173,Z173⟩,⟨Z1323,Z6130,Z1323,Z1323⟩,⟨Z2241,Z6870,Z2241,Z2241⟩,⟨Z3318,(R Z7786 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z386,(R (R (R Z5031 u12 12) u76 76) u103 103),Z386,Z386⟩,⟨(R u29 Z1502 29),Z6386,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z7200 u16 16) u80 80),Z2435,Z2435⟩,Z3639⟩,⟨⟨Z883,Z5406,Z883,Z883⟩,⟨Z1791,Z6590,Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4632 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z5980,Z1139,Z1139⟩,⟨Z2159,Z6793,Z2159,Z2159⟩,⟨(R Z2996 u124 124),(R Z7704 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4945 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u91 Z1388 91),(R Z6202 u40 40),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2298 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3353,(R Z7808 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z465 14),(R Z5214 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1555 29),Z6440,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),(R (R Z7300 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3706⟩,⟨⟨Z934,(R (R Z5465 u100 100) u103 103),Z934,Z934⟩,⟨Z1838,(R Z6622 u40 40),Z1838,Z1838⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7469 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z6020,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2186,Z6829,Z2186,Z2186⟩,⟨(R u60 Z3072 60),(R Z7741 u40 40),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4969 u12 12) u76 76) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1412 91),Z6284,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2325 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R Z7836 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z551,(R Z5275 u100 100),Z551,Z551⟩,⟨(R (R Z1653 u80 80) u88 88),Z6520,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩,⟨⟨Z992,(R Z5513 u103 103),Z992,Z992⟩,⟨Z1954,Z6668,Z1954,Z1954⟩,⟨Z2777,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2777,Z2777⟩,(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4818 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z6070 u40 40),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2220,Z6852,Z2220,Z2220⟩,⟨Z3206,(R Z7762 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z334,(R (R (R Z5004 u12 12) u76 76) u103 103),Z334,Z334⟩,⟨(R u93 Z1486 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z7138,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3503⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5342 u100 100),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1723,Z6558,Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3873⟩,⟨⟨(R u24 Z1008 24),Z5572,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1975,(R (R Z6716 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7551 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5809,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),Z7614,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1343,(R Z6140 u40 40),Z1343,Z1343⟩,⟨(R u60 Z2248 60),Z6875,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R Z7793 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5040 u12 12) u76 76),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6410,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7257 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3645⟩,⟨⟨Z906,(R Z5421 u100 100),Z906,Z906⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6598 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4736 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),Z5994,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2170,Z6800,Z2170,Z2170⟩,⟨(R u91 Z3041 91),Z7713,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4952 u12 12) u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u91 Z1393 91),Z6218,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2313 109),(R Z6951 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z7813 u40 40),Z3373,Z3373⟩⟩,⟨⟨Z495,(R Z5225 u100 100),Z495,Z495⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6448 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),(R Z7324 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3718⟩,⟨⟨(R Z960 u27 27),Z5475,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1905 109),Z6632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R (R Z4081 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4785,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),(R Z6028 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,(R Z6840 u40 40),Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7745 u40 40),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z309,(R (R Z4974 u12 12) u76 76),Z309,Z309⟩,⟨(R u60 Z1428 60),(R (R Z6300 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2332 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,(R Z7845 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u91 Z557 91),Z5314,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6532 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2522,(R (R Z7405 u16 16) u80 80),Z2522,Z2522⟩,Z3765⟩,⟨⟨(R u24 Z996 24),(R Z5532 u100 100),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1962,Z6676,Z1962,Z1962⟩,⟨(R Z2781 u120 120),Z7495,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4830 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6082,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2224,(R Z6857 u40 40),Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7771 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5010 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1490 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),(R Z7149 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3566⟩,⟨⟨(R Z772 u80 80),(R Z5363 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1737,(R Z6566 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3877⟩,⟨⟨Z1019,(R (R Z5609 u100 100) u103 103),Z1019,Z1019⟩,⟨Z1994,Z6734,Z1994,Z1994⟩,⟨(R (R Z2839 u103 103) u127 127),Z7582,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4523 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1098 24),Z5958,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2133,(R (R Z6784 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2982,(R Z7622 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4935 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z6156,Z1349,Z1349⟩,⟨(R u60 Z2256 60),(R Z6883 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3331,(R Z7799 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z408 1),Z5193,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6418 u40 40),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2469,Z7278,Z2469,Z2469⟩,Z3656⟩,⟨⟨Z921,(R Z5433 u100 100),Z921,Z921⟩,⟨Z1821,(R Z6606 u40 40),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4741 u12 12) u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z6004,Z1148,Z1148⟩,⟨Z2176,(R Z6805 u64 64),Z2176,Z2176⟩,⟨(R u60 Z3055 60),(R Z7729 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z277,(R (R Z4957 u12 12) u76 76),Z277,Z277⟩,⟨(R u91 Z1401 91),Z6242,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2317 109),(R Z7021 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z7818,Z3385,Z3385⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5237 u100 100),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1582 93),Z6500,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R Z7369 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩,⟨⟨Z969,(R Z5482 u103 103),Z969,Z969⟩,⟨Z1931,(R Z6650 u64 64),Z1931,Z1931⟩,⟨Z2734,(R (R Z7477 u16 16) u80 80),Z2734,Z2734⟩,(R (R Z4088 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1207 24),(R (R Z6042 u16 16) u80 80),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2204,Z6844,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7749,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z318,(R (R Z4982 u12 12) u76 76),Z318,Z318⟩,⟨(R u91 Z1444 91),(R (R Z6314 u16 16) u80 80),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7091,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5321,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6540 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3827⟩,⟨⟨(R u24 Z1000 24),Z5537,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1966,Z6694,Z1966,Z1966⟩,⟨Z2785,(R Z7521 u64 64),Z2785,Z2785⟩,Z4220⟩⟩,⟨⟨⟨Z141,Z4854,Z141,Z141⟩,⟨(R u93 Z1286 93),Z6092,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R Z6861 u40 40),Z2231,Z2231⟩,⟨Z3306,(R (R Z7775 u40 40) u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5016 u12 12) u76 76) u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1494 93),Z6350,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7159,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5376 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u100 100),Z6574,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2578 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3881⟩,⟨⟨Z1029,Z5633,Z1029,Z1029⟩,⟨(R Z2000 u40 40),Z6745,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7593,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4564 u100 100),Z35,Z35⟩,⟨Z1114,(R (R Z5972 u16 16) u80 80),Z1114,Z1114⟩,⟨Z2151,(R (R Z6788 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2992,Z7692,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4941 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,Z6194,Z1356,Z1356⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z6936 u16 16) u80 80),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3339,(R Z7803 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z446 65),(R Z5200 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),Z6428,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,(R Z7289 u64 64),Z2478,Z2478⟩,Z3677⟩,⟨⟨Z930,Z5438,Z930,Z930⟩,⟨Z1828,(R Z6614 u40 40),Z1828,Z1828⟩,⟨(R u60 Z2648 60),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4745 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z6012,Z1167,Z1167⟩,⟨Z2182,Z6812,Z2182,Z2182⟩,⟨(R u60 Z3062 60),Z7736,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z292,(R (R Z4961 u12 12) u76 76),Z292,Z292⟩,⟨(R u91 Z1408 91),Z6258,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2321 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z7824,Z3427,Z3427⟩⟩,⟨⟨Z512,(R Z5258 u100 100),Z512,Z512⟩,⟨Z1606,Z6510,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z7382 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3741⟩,⟨⟨Z985,Z5494,Z985,Z985⟩,⟨(R Z1946 u40 40),Z6660,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2754,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2754,Z2754⟩,(R (R Z4099 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4806,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6062,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2212,(R Z6848 u40 40),Z2212,Z2212⟩,⟨(R (R Z3182 u61 61) u64 64),Z7754,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z328,(R (R Z4986 u12 12) u76 76),Z328,Z328⟩,⟨(R u29 Z1473 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z7127 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5330 u100 100),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6548,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3860⟩,⟨⟨Z1004,Z5554,Z1004,Z1004⟩,⟨Z1971,Z6704,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7532,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩,Z4256⟩⟩,⟨⟨⟨Z164,Z4887,Z164,Z164⟩,⟨Z1307,Z6106,Z1307,Z1307⟩,⟨Z2237,Z6865,Z2237,Z2237⟩,⟨(R (R Z3314 u120 120) u127 127),Z7779,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z5024 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1498 93),Z6366,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7183,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5392 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6582,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩,⟨⟨(R Z1036 u88 88),Z5720,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6756 u40 40),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z7600,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4384 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26491 ok26491)
