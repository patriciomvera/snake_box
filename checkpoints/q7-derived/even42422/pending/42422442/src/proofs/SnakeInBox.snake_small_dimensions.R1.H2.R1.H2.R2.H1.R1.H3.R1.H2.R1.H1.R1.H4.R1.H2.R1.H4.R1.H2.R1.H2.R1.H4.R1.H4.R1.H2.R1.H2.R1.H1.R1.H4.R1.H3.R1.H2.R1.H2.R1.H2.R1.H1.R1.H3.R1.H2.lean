import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 9445777892120896274470) (lf 57349)) (node (lf 1351717) (lf 1008892084880998428) (lf 1351717) (lf 1351717)) (node (lf 7315529797) (lf 1130504671606538262) (lf 7315529797) (lf 7315529797)) (node (lf 16040960233) (lf 8560172030501967134728) (lf 16040960233) (lf 16040960233))) (node (node (lf 4899020805) (lf 954852741804097566) (lf 9445705852119044259910) (lf 4899020805)) (node (lf 130303739076749) (lf 7084333445201925619756) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 1130533259848810532) (lf 134704470204565) (lf 134704470204565)) (node (lf 15638143161) (lf 7969876222341210996748) (lf 15638143161) (lf 15638143161))) (node (node (lf 1187857) (lf 954862087988478004) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 10402988040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 1153059505665212472) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 7969885233938512265236) (lf 3359007) (lf 3359007))) (node (node (lf 712727) (lf 6641602564839673528336) (lf 712727) (lf 712727)) (node (lf 35738222010417) (lf 1130538755796418572) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 1108013062084804712) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 108863999754296) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 79169669324816) (lf 1071975465952673840) (lf 1597579)) (node (lf 8412526040113556504708) (lf 7895981169550786134046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 183625824387086) (lf 1153059503383511062) (lf 183625824387086) (lf 183625824387086)) (node (lf 7852679251) (lf 9076734907762302648328) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 11275624520) (lf 9445831973799331790956) (lf 13624500363)) (node (lf 11142328842871013457934) (lf 8265096202707324796972) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12617969311018801217558) (lf 972868789379727398) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 208914994790460) (lf 9529851918) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10035389090457605734408) (lf 963877535526600768) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 466997) (lf 972862740790706184) (lf 466997) (lf 466997)) (node (lf 123710025179345) (lf 1130538759554515012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 7969732112650693017622) (lf 3326247) (lf 3326247))) (node (node (lf 5972877321) (lf 864770298124697616) (lf 5972877321) (lf 5972877321)) (node (lf 581699) (lf 891797947900542990) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375)) (node (lf 3473751) (lf 114362497499206) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10000343173) (lf 774708756574732316) (lf 8707908139066776682552) (lf 10000343173)) (node (lf 128104447402121) (lf 8265006123018195828766) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933395) (lf 13959913552) (lf 5704933395) (lf 5704933395)) (node (lf 16443662549) (lf 7969633027961332547596) (lf 16443662549) (lf 16443662549))) (node (node (lf 95117487743109) (lf 864785690750451747) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842879504) (lf 864790089333997620) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571222) (lf 138001863180336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 7969876223440722624526) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 698139315498287116) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 1107994370387132486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 8560262110191096102934) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 7822131141761518780444) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 698140415546802196) (lf 1630279) (lf 1630279)) (node (lf 197919140249672) (lf 7674521149379438624776) (lf 197919140249672) (lf 197919140249672)) (node (lf 3539297) (lf 130856380121176) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617368583) (lf 963877533110681628) (lf 8560262135479863541828) (lf 2617368583)) (node (lf 11611234443) (lf 954858789789138990) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 17181925504) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896633) (lf 135249326424076) (lf 16577896633) (lf 16577896633))) (node (node (lf 2080497671) (lf 864786790463569966) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593337380) (lf 1008922871206674504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 138005219033136) (lf 15101272279) (lf 15101272279)) (node (lf 3195149) (lf 118757188632596) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 6420178585559972954128) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 891797947766325260) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1130538760359821392) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))) (node (node (lf 157232243359766) (lf 8264916049926136627228) (lf 157232243359766) (lf 157232243359766)) (node (lf 48933166964745) (lf 1130517865612050452) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 135249057988616) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 9445480653445977653284) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 702640711203520528) (lf 891820483057057840) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 774711505488019486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 182526178623556) (lf 1130512368188047382) (lf 182526178623556) (lf 182526178623556)) (node (lf 16040927441) (lf 9445615746041636225032) (lf 16040927441) (lf 16040927441))) (node (node (lf 92918464454789) (lf 1008893184392323102) (lf 8560262142076933308496) (lf 92918464454789)) (node (lf 1062952877763674252) (lf 7084360466799689891884) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9002984002601856041108) (lf 1130538757407031332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1108019664322756792) (lf 7969885229540465754124) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 26939175854089) (lf 1008905283517022260) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623079) (lf 747682759421771784) (lf 3825623079) (lf 3825623079)) (node (lf 15101304989) (lf 936856485035114564) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 9445705824631253565460) (lf 3490079) (lf 3490079))) (node (node (lf 118208171532435) (lf 7895981161854204739600) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441222253865304120) (lf 698140415144149006) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 9003074085041038983332) (lf 1130534364192292972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457359) (lf 129754720993336) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 954852740864573456) (lf 7305793459875714990136) (lf 1089541)) (node (lf 127005338443943) (lf 783713201413275678) (lf 127005338443943) (lf 127005338443943)) (node (lf 663569) (lf 11141341222) (lf 663569) (lf 663569)) (node (lf 16443662515) (lf 9002983960264349253640) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946263563) (lf 117659019796566) (lf 1946263563) (lf 1946263563)) (node (lf 131403384938639) (lf 7822230230848925761582) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 1062940781927301158) (lf 119311441748167) (lf 119311441748167)) (node (lf 25636634734) (lf 114358739402766) (lf 25636634734) (lf 25636634734))) (node (node (lf 114908697043081) (lf 1008913531800387648) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526453) (lf 1062934733338279944) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474265) (lf 936857584546742342) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506477) (lf 7674674279463350894614) (lf 3506477) (lf 3506477))) (node (node (lf 5973155861) (lf 954842291477479440) (lf 5973155861) (lf 5973155861)) (node (lf 1663171) (lf 972862741193359374) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 7305550239107557474312) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 130855172161606) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 878297595318222876) (lf 7969885260326791331908) (lf 11074117765)) (node (lf 128105521160329) (lf 7896161313535881281566) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916691) (lf 16846094424) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 82472767504396) (lf 16443416757) (lf 16443416757))) (node (node (lf 702640716170477700) (lf 94568939323436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170899) (lf 954862082686779444) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 138002668585008) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 8560262105793049591822) (lf 3326211) (lf 3326211))) (node (node (lf 1946329107) (lf 5829873768000938803216) (lf 1946329107) (lf 1946329107)) (node (lf 1466539) (lf 10403020812) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1153059506604736582) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 101166076067876) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 783718704608559132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117661100425350) (lf 16845537300) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908965) (lf 9445408580458776805384) (lf 1908965) (lf 1908965)) (node (lf 3309923) (lf 130857453863016) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 92369916772382) (lf 9076843027138708570180) (lf 4765048839)) (node (lf 1417261) (lf 98967321378868) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 137999715532836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577798361) (lf 8707601870102859120652) (lf 16577798361) (lf 16577798361))) (node (node (lf 96216999387275) (lf 107214061240366) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025331) (lf 137998641618964) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 134150351650836) (lf 3490065) (lf 3490065))) (node (node (lf 810733704834072708) (lf 7822131135164449013776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499741) (lf 972862741059141644) (lf 499741) (lf 499741)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 140748629475366) (lf 3342661) (lf 3342661))) (node (node (lf 999886538786652302) (lf 7895990175650529263644) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120437257) (lf 1062934734143586324) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 828737101985349640) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 9445615761434799013924) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 92368640696336) (lf 1153029265336860720) (lf 1335429)) (node (lf 99517145063557) (lf 954855490583167006) (lf 99517145063557) (lf 99517145063557)) (node (lf 182526178525196) (lf 1044920335768289302) (lf 182526178525196) (lf 182526178525196)) (node (lf 17248919761) (lf 8707754990291166740488) (lf 17248919761) (lf 17248919761))) (node (node (lf 92368171745412) (lf 107213927809068) (lf 9076843033735778336848) (lf 92368171745412)) (node (lf 26941189349415) (lf 8264952087519248678956) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587207) (lf 828753601303609382) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056427) (lf 8560262104693537964044) (lf 2056427) (lf 2056427))) (node (node (lf 44531361882121) (lf 105557948653632) (lf 44531361882121) (lf 44531361882121)) (node (lf 7986372647) (lf 828747552714588168) (lf 7986372647) (lf 7986372647)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 107762206408726) (lf 3227941) (lf 3227941))) (node (node (lf 117658348609682) (lf 783705504831881232) (lf 117658348609682) (lf 117658348609682)) (node (lf 106115624304824) (lf 738675560569667598) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 1130537662861443182) (lf 7047274567) (lf 7047274567)) (node (lf 3375445) (lf 114362363281476) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 963849490866397200) (lf 7674737348549831868472) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 7084360459103108497438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223433) (lf 2056240) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 9445777875628221857800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 123156577935456) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260750) (lf 7822284274044454305838) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 1098969578946330662) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056833) (lf 130851414065166) (lf 1056833) (lf 1056833))) (node (node (lf 114358941237384) (lf 117653516124227) (lf 114358941237384) (lf 114358941237384)) (node (lf 499739) (lf 1098963530357309448) (lf 499739) (lf 499739)) (node (lf 1013431976714764496) (lf 1044943975603830854) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 7674728322658879438870) (lf 3211569) (lf 3211569))) (node (node (lf 1261056277933637652) (lf 8265096187314162008080) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 6778691653) (lf 1062934733740933134) (lf 6778691653) (lf 6778691653)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 118761215164496) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 878307490923020316) (lf 9076689904751377694788) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 810742502201393196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8929188018558074372242) (lf 16846258284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974963) (lf 9395634188) (lf 974963) (lf 974963))) (node (node (lf 774704907479523460) (lf 963864884029186092) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 138004279394352) (lf 6510288983) (lf 6510288983)) (node (lf 3482023) (lf 7674521155976508391444) (lf 3482023) (lf 3482023))) (node (node (lf 5704491029) (lf 6641530507245635469328) (lf 5704491029) (lf 5704491029)) (node (lf 2056363) (lf 747682759690207244) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 1130531063778312272) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 127554355527716) (lf 3522875) (lf 3522875))) (node (node (lf 103914386137229) (lf 963862689703706652) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 1130494775867523092) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 107761266884616) (lf 7449976939) (lf 7449976939)) (node (lf 3228009) (lf 134156257230956) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13355786375) (lf 810737553727979550) (lf 7969930297422576746566) (lf 13355786375)) (node (lf 59926403964941) (lf 954868685393788992) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470319301) (lf 1130511269615927332) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985305) (lf 8707610877302113878028) (lf 17248985305) (lf 17248985305))) (node (node (lf 96217938911371) (lf 1008901980485607470) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 138005084799003) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810587) (lf 1130517868027969592) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 1062930883168043028) (lf 3424537) (lf 3424537))) (node (node (lf 7822230220957683957892) (lf 783718703803252752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058221) (lf 1062926485121359884) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 1130537661385048152) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 13959299120) (lf 3342663) (lf 3342663))) (node (node (lf 303139) (lf 7896017197248293535772) (lf 303139) (lf 303139)) (node (lf 57730333810761) (lf 1130537656821645332) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307833233580) (lf 1044909887320358920) (lf 130307833233580) (lf 130307833233580)) (node (lf 3473789) (lf 9445705833427346587684) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 810737552788455440) (lf 1153030364848504880) (lf 1335431)) (node (lf 6641602578041397330052) (lf 6641602572536254922782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449665551) (lf 1130534358420930582) (lf 7449665551) (lf 7449665551)) (node (lf 140753462198480) (lf 7969930263337716285448) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9597722763) (lf 98967322124340) (lf 9445777919608686968920) (lf 9597722763)) (node (lf 61026184060943) (lf 8265006130714777223212) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426781003847) (lf 891803996086911014) (lf 65426781003847) (lf 65426781003847)) (node (lf 208915800162412) (lf 82472901722126) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 10035389073414974177288) (lf 954870336271843392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1396180759429398550) (lf 891797947497889800) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 193520556769360) (lf 1071964473856475204) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162407) (lf 127553416003606) (lf 3162407) (lf 3162407))) (node (node (lf 1543675913) (lf 810727102596153360) (lf 1543675913) (lf 1543675913)) (node (lf 140750441922744) (lf 85221681004558) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 130855037943876) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 1008913528579162128) (lf 9445624779629170049080) (lf 2483200005)) (node (lf 92919941079177) (lf 8264952079822667284510) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206673) (lf 13154607172) (lf 15101206673) (lf 15101206673)) (node (lf 7852564565) (lf 78074720927756) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321394720907) (lf 783720897659125804) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365777) (lf 1008901980485648430) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804653068487) (lf 1153012772662198299) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105537) (lf 9445480641351349747726) (lf 2105537) (lf 2105537))) (node (node (lf 82814444134824463330082835) (lf 123158389325896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548467) (lf 1152996279987691528) (lf 1548467) (lf 1548467)) (node (lf 1153045214430691536) (lf 1071965573368102982) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375413) (lf 7674737329858134196246) (lf 3375413) (lf 3375413))) (node (node (lf 237595) (lf 6420178592157042720796) (lf 237595) (lf 237595)) (node (lf 116561454579844) (lf 1098963530759962638) (lf 116561454579844) (lf 116561454579844)) (node (lf 197919140266084) (lf 8707529810309797806088) (lf 197919140266084) (lf 197919140266084)) (node (lf 3440993) (lf 135253889826896) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 954852741669879836) (lf 8707800059272789360708) (lf 1543577607)) (node (lf 3154485291) (lf 963864889532268588) (lf 3154485291) (lf 3154485291)) (node (lf 64327135158293) (lf 16509747227) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 114358605185036) (lf 16577781975) (lf 16577781975))) (node (node (lf 25840603766799) (lf 1008913530458210348) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 1008911876090298432) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 138004682096688) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 7895909104260166680592) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 828747552983023628) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1130534362313244752) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 11140464678) (lf 3440961) (lf 3440961))) (node (node (lf 990895282651873420) (lf 7084324429206577840156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933703852103) (lf 1130511268542185492) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 127552476479496) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 135256305746036) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 9076734941847163109446) (lf 11208417415)) (node (lf 59926403915789) (lf 123156577386568) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 1130522264732368932) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443449529) (lf 7305739392490930634764) (lf 16443449529) (lf 16443449529))) (node (node (lf 783705509597364358) (lf 98960878764067) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996881045) (lf 1130481580922486792) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 1130533261190987832) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 7305793440084505690132) (lf 3440925) (lf 3440925))) (node (node (lf 188435) (lf 954855489643642896) (lf 188435) (lf 188435)) (node (lf 12953575583) (lf 1130534357749841932) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1071984265065775208) (lf 15638241477) (lf 15638241477)) (node (lf 3375437) (lf 15972810800) (lf 3375437) (lf 3375437))) (node (node (lf 1351843) (lf 7896071240443822080028) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 738675561106538518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 909359) (lf 8560117987306438590472) (lf 909359) (lf 909359)) (node (lf 3383707) (lf 9445669805729839185958) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 9445804913718660546598) (lf 286725)) (node (lf 10773132750418740527108) (lf 7896161312436369653788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436383245) (lf 882790749182656534) (lf 5436383245) (lf 5436383245)) (node (lf 17248936173) (lf 8707745983091911983112) (lf 17248936173) (lf 17248936173))) (node (node (lf 4899086345) (lf 954849988058832926) (lf 8707908146763358076998) (lf 4899086345)) (node (lf 846771849111306380) (lf 783720897994670124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 1071946881670430756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153056760913527000) (lf 8560172032700990390284) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 9346855575561) (lf 954862082686738484) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 16845438984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 891820488761327684) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 8560181044298291658772) (lf 3408159) (lf 3408159))) (node (node (lf 2080563219) (lf 7084324422609508073488) (lf 2080563219) (lf 2080563219)) (node (lf 70922862534705) (lf 1153006726154289164) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845)) (node (lf 3539277) (lf 114361557975096) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335443) (lf 89619861930000) (lf 1153040260453302320) (lf 1335443)) (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 11006148635) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 9445669789237164769288) (lf 7986896979) (lf 7986896979))) (node (node (lf 7453250302387237781643) (lf 13087604808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 8265105209906579554348) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104419557713788950) (lf 1130522264866586662) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8658018415) (lf 101164599672846) (lf 8658018415) (lf 8658018415))) (node (node (lf 79724190736521) (lf 1008911876090232867) (lf 79724190736521) (lf 79724190736521)) (node (lf 532537) (lf 1130522262853320712) (lf 532537) (lf 532537)) (node (lf 141302345490649) (lf 1153029265336860699) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326251) (lf 828744798566744086) (lf 3326251) (lf 3326251))) (node (node (lf 5973155863) (lf 7822284257551779889168) (lf 5973155863) (lf 5973155863)) (node (lf 680003) (lf 1130512367651176462) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 78074452492296) (lf 15638257863) (lf 15638257863)) (node (lf 3490135) (lf 118760544075846) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 774704902311346204) (lf 8781695115361749106744) (lf 11074084997)) (node (lf 101716168319113) (lf 954849988058873886) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438002440724053245970) (lf 16846028880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 8707502790911056789516) (lf 16443662517) (lf 16443662517))) (node (node (lf 95118293082253) (lf 864785697394393132) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430800) (lf 7822284277342989189172) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076770979996205891734) (lf 108862053597232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 8560172033800502018062) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 1008923970718318627) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 1130484879725854732) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 9445705825730765193238) (lf 3424567) (lf 3424567))) (node (node (lf 1269907) (lf 7895918118056491204636) (lf 1269907) (lf 1269907)) (node (lf 5839069255) (lf 1130485979774369812) (lf 5839069255) (lf 5839069255)) (node (lf 1908967) (lf 7969669054559328321544) (lf 1908967) (lf 1908967)) (node (lf 3162467) (lf 135254426697816) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764852231) (lf 1008895937198424092) (lf 8707836088069808390212) (lf 4764852231)) (node (lf 15772000427) (lf 963865989043896366) (lf 15772000427) (lf 15772000427)) (node (lf 12544308436063486623812) (lf 747687708499165220) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001705) (lf 140746884644876) (lf 17249001705) (lf 17249001705))) (node (node (lf 3154370575) (lf 878307492130979886) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 1008923970718318664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272277) (lf 140746078683163) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 127553281785876) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 6641539514444890226704) (lf 117108525670533) (lf 117108525670533)) (node (lf 499765) (lf 1130512367516958732) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 1153035862406725659) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 129753513033766) (lf 3178821) (lf 3178821))) (node (node (lf 157232243359758) (lf 6641611578635998052380) (lf 157232243359758) (lf 157232243359758)) (node (lf 57729259986953) (lf 1130522263658627092) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 140746616209416) (lf 893035) (lf 893035)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 711647908310794256) (lf 936856480001851440) (lf 1106053)) (node (lf 99517413531813) (lf 783718704742776862) (lf 99517413531813) (lf 99517413531813)) (node (lf 182524299477004) (lf 936833944711200790) (lf 182524299477004) (lf 182524299477004)) (node (lf 17248936145) (lf 7674737322161552801800) (lf 17248936145) (lf 17248936145))) (node (node (lf 756683911430455428) (lf 1008895937332641822) (lf 8707836094666878156880) (lf 756683911430455428)) (node (lf 8707709974640019669132) (lf 810742495758942252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 1153011673150554139) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760108089528) (lf 8560181039900245147660) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 44531361898505) (lf 1008905279020490804) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825524759) (lf 1130494775062216712) (lf 3825524759) (lf 3825524759)) (node (lf 14832803997) (lf 1130517868833275972) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 9445831925420820168724) (lf 3522847) (lf 3522847))) (node (node (lf 118208171532423) (lf 8264916043329066860560) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441222253865304112) (lf 1130485979371716622) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 1892455) (lf 1099008061853302892) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 135252279214136) (lf 3539279) (lf 3539279)))) (node (node (node (lf 872488965) (lf 954842291477438480) (lf 7674728341350577111096) (lf 872488965)) (node (lf 127004935774343) (lf 7822203200455068467230) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223433) (lf 16845684774) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 9445705818034183798792) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740152582149) (lf 117659019165763) (lf 24740152582149) (lf 24740152582149)) (node (lf 855780147877691534) (lf 7896017207143898185774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748119) (lf 1130533259983028262) (lf 119311441748119) (lf 119311441748119)) (node (lf 25636552814) (lf 118756785979406) (lf 25636552814) (lf 25636552814))) (node (node (lf 79724123619464) (lf 116559171977288) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416622761) (lf 1130533257969762312) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474257) (lf 1130517868967493702) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457327) (lf 7969822184643240591382) (lf 3457327) (lf 3457327))) (node (node (lf 5973155849) (lf 963849490866438160) (lf 5973155849) (lf 5973155849)) (node (lf 1728707) (lf 1130522263255973902) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 7969633025762309292040) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 134153707094086) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 810737553593761820) (lf 8560181070686570725444) (lf 13221601413)) (node (lf 828755251310133384) (lf 8265096195010743402526) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309215443) (lf 15570526312) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 7969669056758351577100) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 774698310208405636) (lf 94562832375852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 963869282075738164) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 118757658394672) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 8781623034677966864398) (lf 3350935) (lf 3350935))) (node (node (lf 5704425491) (lf 756690508969115664) (lf 5704425491) (lf 5704425491)) (node (lf 1466523) (lf 16845471756) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 972891879123910736) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 107763145932836) (lf 3391803) (lf 3391803))) (node (node (lf 1279055281468424212) (lf 810740302372831260) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 126457193447558) (lf 738675560972320788) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241449) (lf 90169080578056) (lf 15638241449) (lf 15638241449)) (node (lf 3342691) (lf 134155988795496) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597689991) (lf 774708756708950046) (lf 9445777908613570691140) (lf 9597689991)) (node (lf 26941055131685) (lf 954862088324022324) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 828752501791981604) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577798329) (lf 7231871351402665394188) (lf 16577798329) (lf 16577798329))) (node (node (lf 87420906365063) (lf 954858784151855150) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517816152213) (lf 2056219) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 891813891691561016) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 135249863294996) (lf 3522833) (lf 3522833))) (node (node (lf 954848892909928580) (lf 7895918111459421437968) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559221) (lf 1130522263121756172) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 1130533263338471512) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 12348489776) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552459926) (lf 8264925057125391384604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745221) (lf 1130533258775068692) (lf 57730333745221) (lf 57730333745221)) (node (lf 892973) (lf 882780298319101960) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 8707755005684329529380) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 92369916657680) (lf 972886377069330480) (lf 1597573)) (node (lf 125906229469349) (lf 963862689837924382) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747527) (lf 1130531059885998102) (lf 7449747527) (lf 7449747527)) (node (lf 17248886993) (lf 9002902895471056437256) (lf 17248886993) (lf 17248886993))) (node (node (lf 92368641532038) (lf 95668787241006) (lf 9445804936808404729936) (lf 92368641532038)) (node (lf 61026184060971) (lf 864785691287486508) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426915254343) (lf 1130504672680280102) (lf 65426915254343) (lf 65426915254343)) (node (lf 8658002029) (lf 8707836057283482812428) (lf 8658002029) (lf 8658002029))) (node (node (lf 44533509398541) (lf 107215269199936) (lf 44533509398541) (lf 44533509398541)) (node (lf 7986372631) (lf 1130504670667014152) (lf 7986372631) (lf 7986372631)) (node (lf 14967038111) (lf 1130531062973005892) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 108861718052886) (lf 3260709) (lf 3260709))) (node (node (lf 117657878806662) (lf 7895990169053459496976) (lf 117657878806662) (lf 117657878806662)) (node (lf 1153027620231151800) (lf 1130493675953225742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1130538762373087342) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 118760409858116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 1008885487810928656) (lf 7969885253729721565240) (lf 1409392645)) (node (lf 1035920284480454790) (lf 810734799177547806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416017) (lf 12349300792) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 8781713103371979554824) (lf 2007157) (lf 2007157))) (node (node (lf 1946263557) (lf 123158389915744) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176664227982) (lf 7896071250339426730030) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 1130537658029604902) (lf 119311441649815) (lf 119311441649815)) (node (lf 8657838145) (lf 135249460641806) (lf 8657838145) (lf 8657838145))) (node (node (lf 114358941221000) (lf 117660831105096) (lf 114358941221000) (lf 114358941221000)) (node (lf 417819) (lf 1130537656016338952) (lf 417819) (lf 417819)) (node (lf 1153045214564942040) (lf 1130531063107223622) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244337) (lf 8560172038198548529174) (lf 3244337) (lf 3244337))) (node (node (lf 1261056277933637640) (lf 8265105194513416765456) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 5704818693) (lf 1130533258372415502) (lf 5704818693) (lf 5704818693)) (node (lf 9076870068535266164902) (lf 7305577260705321746440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 127557308317776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 89620667236380) (lf 9445624786226239815748) (lf 7231862348606289805445)) (node (lf 1044936279962468488) (lf 864785697729937452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 15973179502) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 101164465455116) (lf 974951) (lf 974951))) (node (node (lf 1171471) (lf 1008900880973791267) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 8265105214304626065460) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401673) (lf 129752774836272) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 90169885884436) (lf 3514795) (lf 3514795))) (node (node (lf 5704425477) (lf 7084252365015470014480) (lf 5704425477) (lf 5704425477)) (node (lf 2056347) (lf 1130494775330652172) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 1062963871671484496) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 1008898685977493532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964805) (lf 137998641790996) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545496281130) (lf 108860778528776) (lf 1630363545496281130) (lf 1630363545496281130)) (node (lf 3309929) (lf 135255768875116) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134610055) (lf 810734798842003486) (lf 8560226107782356140102) (lf 10134610055)) (node (lf 26941055082509) (lf 1008911880922333248) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985273) (lf 891789696731316236) (lf 17248985273) (lf 17248985273))) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 698134917183275016) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 972878684984377400) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 7231952420594004721684) (lf 3490073) (lf 3490073))) (node (node (lf 954862087519248516) (lf 810740301567524880) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685058205) (lf 1062934733606715404) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 1130538760896692312) (lf 7852564517) (lf 7852564517)) (node (lf 3408201) (lf 14496235568) (lf 3408201) (lf 3408201))) (node (node (lf 319523) (lf 8264952078723155656732) (lf 319523) (lf 319523)) (node (lf 48933703852041) (lf 1130538756333289492) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 972868784883105830) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 864780748316999696) (lf 1153035862406725680) (lf 1597575)) (node (lf 8412526040113757855906) (lf 7084324430306089467934) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 183625824469062) (lf 1098963531296833558) (lf 183625824469062) (lf 183625824469062)) (node (lf 140753462165712) (lf 8560226073697495678984) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 13624254603) (lf 105564391079971) (lf 9445795934007196483672) (lf 13624254603)) (node (lf 25841409253391) (lf 954857684640268332) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 1130512369261789222) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438234930479164) (lf 9445408583757311688718) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 82209907429028706310520840) (lf 963875879145439267) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1396180759026647062) (lf 1130512367248523272) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 193522637217880) (lf 1130534361507938372) (lf 193522637217880) (lf 193522637217880)) (node (lf 3211559) (lf 129752439291926) (lf 3211559) (lf 3211559))) (node (node (lf 3825393685) (lf 7822230214356251344912) (lf 3825393685) (lf 3825393685)) (node (lf 140750441906360) (lf 1130504671069667342) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 7231754255613330292744) (lf 7986798663) (lf 7986798663)) (node (lf 3359063) (lf 134153572876356) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 734173611149213724) (lf 8560226100085774745656) (lf 4630683653)) (node (lf 128104447402149) (lf 864777994706092062) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097808) (lf 16845930564) (lf 15034097808) (lf 15034097808)) (node (lf 7852564533) (lf 6051171644292049518604) (lf 7852564533) (lf 7852564533))) (node (node (lf 95117487743115) (lf 878297596391964716) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622097) (lf 7896161322331974303790) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116066455) (lf 1153059504457252902) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 972855590743572494) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 963886874261880899) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 1153059502443986952) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1130534361642156102) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 7969885235038023893014) (lf 3391797) (lf 3391797))) (node (node (lf 253979) (lf 6641539521041959993372) (lf 253979) (lf 253979)) (node (lf 125357547602052) (lf 1107970730014720014) (lf 125357547602052) (lf 125357547602052)) (node (lf 1621353597059760200) (lf 9445399573259522048008) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473761) (lf 140751448047696) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 954848888547205148) (lf 9002947964452679057476) (lf 2617319431)) (node (lf 7181017131) (lf 1008900885806055468) (lf 7181017131) (lf 7181017131)) (node (lf 64327403610181) (lf 16510050422) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805928259798) (lf 118756651761676) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 2080514063) (lf 810743601377476654) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864341) (lf 7896161332227578953792) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 134150821412912) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 8264843985735028801552) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575901) (lf 1130504670935449612) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 1098992668690514000) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 101166210285606) (lf 3473729) (lf 3473729))) (node (node (lf 8117414155484147122316) (lf 774704902646890524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874311) (lf 891797948303196180) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 129751499767816) (lf 16040943787) (lf 16040943787)) (node (lf 3482023) (lf 140753863966836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 89620801454110) (lf 9445669823322025230406) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 1008922876038611028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 1044925283906158628) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248887001) (lf 8707691942095406694412) (lf 17248887001) (lf 17248887001))) (node (node (lf 783713206245908618) (lf 98966985834548) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 698139315229851656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 7674728321559367811092) (lf 3473693) (lf 3473693))) (node (node (lf 253975) (lf 963862688898400272) (lf 253975) (lf 253975)) (node (lf 12819226783) (lf 1098963530625744908) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 16509747248) (lf 3391821) (lf 3391821))) (node (node (lf 1368227) (lf 8265006121918684200988) (lf 1368227) (lf 1368227)) (node (lf 99135754491495030974873608) (lf 1130493676490096662) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791)) (node (lf 3408255) (lf 8560262118987189125158) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 123158389325859) (lf 891813885987192880) (lf 90119)) (node (lf 10773348927599370608674) (lf 8265096193911231774748) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7315529741) (lf 1130511268676403222) (lf 7315529741) (lf 7315529741)) (node (lf 16040960209) (lf 9002893888271801679880) (lf 16040960209) (lf 16040960209))) (node (node (lf 9740205138888510980100) (lf 963859941058854942) (lf 9445777909713082318918) (lf 9740205138888510980100)) (node (lf 1062952877763674276) (lf 7895990184446622285868) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117540287063797563540) (lf 1130534359360454692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153056760913526968) (lf 8707745985290935238668) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 26939175854093) (lf 963869282075697204) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 738675560167014408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 8560262109091584475156) (lf 3440927) (lf 3440927))) (node (node (lf 47830836371475) (lf 774698305577123856) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187618913452080) (lf 1153059502712422412) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 1153059508886437992) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 118759604551736) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 79169669586960) (lf 1153049056546455600) (lf 1597587)) (node (lf 10847144907794593103878) (lf 6641611579735509680158) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 663625) (lf 11007123492) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 8560262102494514708488) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 116559508168788) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 7084360467899201519662) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104419557713690646) (lf 1044926383417786406) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 210015311806574) (lf 107761669537806) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 114908697059469) (lf 1008911880586788928) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362543157) (lf 1044920334828765192) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490641) (lf 1153029267149291588) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 972859988790083606) (lf 3375405) (lf 3375405))) (node (node (lf 3825377289) (lf 7896071233846752313360) (lf 3825377289) (lf 3825377289)) (node (lf 1614019) (lf 936833944174329870) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 639585917098639368) (lf 15638257831) (lf 15638257831)) (node (lf 3539287) (lf 127556637229126) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221568645) (lf 783715955829489692) (lf 9445777902016500924472) (lf 13221568645)) (node (lf 128105521160357) (lf 963857187447832606) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 14496235547) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 81373255860236) (lf 16443547861) (lf 16443547861))) (node (node (lf 95118293049477) (lf 864785690951942188) (lf 95118293049477) (lf 95118293049477)) (node (lf 434227) (lf 7896071253637961613364) (lf 434227) (lf 434227)) (node (lf 9076798002144061472918) (lf 138001997414448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 7969885230639977381902) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 1008923970718318659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 698140415009931276) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 1153030364848504859) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 9445777883324803252246) (lf 3506487) (lf 3506487))) (node (node (lf 1269899) (lf 8264852999531353325596) (lf 1269899) (lf 1269899)) (node (lf 98531217821732469624815622) (lf 9932333076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 8559964864919107715080) (lf 15638257833) (lf 15638257833)) (node (lf 3195235) (lf 140751984918616) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617434119) (lf 1008892084880957468) (lf 9445705851019532632132) (lf 2617434119)) (node (lf 11745452171) (lf 1008901985317683246) (lf 11745452171) (lf 11745452171)) (node (lf 12544182333624451366932) (lf 1130494776941264932) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249001689) (lf 7305649320498383061004) (lf 17249001689) (lf 17249001689))) (node (node (lf 81604190059559036492267526) (lf 95668450951214) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 8265105231896812109908) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687700) (lf 140754333728816) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162383) (lf 129752305074196) (lf 3162383) (lf 3162383))) (node (node (lf 117110136348821) (lf 7084261372214724771856) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 936833944040112140) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1153059507275825232) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 130853024677926) (lf 3195205) (lf 3195205))) (node (node (lf 105014031999119) (lf 7084333436405832597532) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933703852101) (lf 1044920335634071572) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 8707601867903835865096) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 972867685371478052) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 734173610343907344) (lf 972885277557686320) (lf 1138821)) (node (lf 95119098552453) (lf 864783498035593246) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495254455284170764) (lf 972862741730230294) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 17248919785) (lf 7969885227341442498568) (lf 17248919785) (lf 17248919785))) (node (node (lf 79174032212100) (lf 1008893184392585246) (lf 9445705857616602398800) (lf 79174032212100)) (node (lf 1062952877763625100) (lf 7822230229749414133804) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834291348) (lf 1153011674963247140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153055660596461752) (lf 8707754992490189996044) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 44533509398543) (lf 1008913530995081268) (lf 44533509398543) (lf 44533509398543)) (node (lf 7986421799) (lf 85221278351368) (lf 7986421799) (lf 7986421799)) (node (lf 123160135106716) (lf 972885282054144068) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178789) (lf 10066722838) (lf 3178789) (lf 3178789))) (node (node (lf 86871553228934) (lf 6641611572038928285712) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441222253865271344) (lf 10403037198) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 7449944167) (lf 1130537662727225452) (lf 7449944167) (lf 7449944167)) (node (lf 3277139) (lf 140749837434936) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 963849490866135056) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 783718705347707014) (lf 7895990176750040891422) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416017) (lf 393243) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 8707908112678497615880) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 117660831776854) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 8264952088618760306734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881991) (lf 1071947981182058534) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105473) (lf 127552879132686) (lf 2105473) (lf 2105473))) (node (node (lf 936828446616682632) (lf 116553870278723) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 1071941932593037320) (lf 12953526441) (lf 12953526441)) (node (lf 141302345441489) (lf 972886381565771846) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506479) (lf 9076626829067826954262) (lf 3506479) (lf 3506479))) (node (node (lf 1261038683465875464) (lf 1008885487811231760) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1613893) (lf 1044920335231418382) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 8559928836122088685576) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 135253218738246) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074183301) (lf 864780749122306076) (lf 8707755023276515573828) (lf 11074183301)) (node (lf 1044936279962468516) (lf 8265105202209998159902) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430134419) (lf 16846225512) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 90169349013516) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 107213927022636) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308920467) (lf 1008905279020531764) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 138003205521456) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 9445804900524521013262) (lf 3416479) (lf 3416479))) (node (node (lf 29139004465171) (lf 6346382602065745772560) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 738675560435449868) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 1130522267685158992) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 108862657576996) (lf 3440955) (lf 3440955))) (node (node (lf 1279055281468424204) (lf 92369446305820) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1035945575395639430) (lf 1130493676355878932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 9127198728) (lf 15638241449) (lf 15638241449)) (node (lf 3178857) (lf 135255500439656) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 878296495940796446) (lf 8781713136357328388164) (lf 10134560903)) (node (lf 26941055131661) (lf 1008905283852566580) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 1130504672546062372) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577667257) (lf 7305658327697637818380) (lf 16577667257) (lf 16577667257))) (node (node (lf 96216999387271) (lf 963865983540813870) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 138001057775643) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 1130512370469748792) (lf 1810635) (lf 1810635)) (node (lf 3391763) (lf 140747421515796) (lf 3391763) (lf 3391763))) (node (node (lf 954862087519248530) (lf 8264852992934283558928) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559213) (lf 1044920335097200652) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1071975468972752984) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 13153894448) (lf 3211591) (lf 3211591))) (node (node (lf 999903581552459918) (lf 7084360458003596869660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166948361) (lf 1071941933398343700) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 891787497708060680) (lf 15906726061) (lf 15906726061)) (node (lf 3416479) (lf 9445624768634053771300) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 774698305241579536) (lf 1044943972181000240) (lf 1138823)) (node (lf 99517413499013) (lf 1008898686111711262) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399631) (lf 1130533258909286422) (lf 5436399631) (lf 5436399631)) (node (lf 140753462198504) (lf 9076689871766028861448) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 92368641532036) (lf 95668786454574) (lf 8707908156658962727000) (lf 92368641532036)) (node (lf 26941189316623) (lf 7822284272944942678060) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 882796796832153638) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657936445) (lf 9445705820233207054348) (lf 8657936445) (lf 8657936445))) (node (node (lf 44533509398537) (lf 954868685058244672) (lf 44533509398537) (lf 44533509398537)) (node (lf 7986274327) (lf 882790748243132424) (lf 7986274327) (lf 7986274327)) (node (lf 1843297) (lf 1062957274601717828) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 114359276273686) (lf 3309861) (lf 3309861))) (node (node (lf 117658348609670) (lf 8264925050528321617936) (lf 117658348609670) (lf 117658348609670)) (node (lf 1153027620231151800) (lf 747682759824424974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1153059509289091182) (lf 7986864231) (lf 7986864231)) (node (lf 3424597) (lf 127556503011396) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 8560181064089500958776) (lf 2483134469)) (node (lf 1035923583015338118) (lf 7822230222052832739358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223377) (lf 16845832248) (lf 6510223377) (lf 6510223377)) (node (lf 7852679253) (lf 9003074032256896827400) (lf 7852679253) (lf 7852679253))) (node (node (lf 3020136461) (lf 783720896249823267) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 8265006131814288850990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1107976778201088038) (lf 135804250415255) (lf 135804250415255)) (node (lf 8657838145) (lf 140747018862606) (lf 8657838145) (lf 8657838145))) (node (node (lf 1543675923) (lf 123151745351715) (lf 1543675923) (lf 1543675923)) (node (lf 1414163271698956314) (lf 1107970729612066824) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1153045214564942032) (lf 1062958374113345606) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309873) (lf 8707745990788493377558) (lf 3309873) (lf 3309873))) (node (node (lf 1261056277933621256) (lf 756691609286066204) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 97926681115941660810297348) (lf 1071941932995690510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 7674512142180183867400) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 130855843250256) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 85766739353628) (lf 7969930296323065118788) (lf 1105927)) (node (lf 1044936279962452104) (lf 94569274867756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 64327403610195) (lf 16846274670) (lf 64327403610195) (lf 64327403610195)) (node (lf 974935) (lf 107761535320076) (lf 974935) (lf 974935))) (node (node (lf 1140973579) (lf 1008900885470511148) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 954868679756546112) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287332425) (lf 138004547862576) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 91269397528596) (lf 3547567) (lf 3547567))) (node (node (lf 5704687637) (lf 702640711539064848) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150015983770) (lf 85221546786828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 1130533262801600592) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 135250937036836) (lf 3375425) (lf 3375425))) (node (node (lf 990878240020267148) (lf 6420241642551826022428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 1130504671472320532) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 114358336749576) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 140753327095916) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 8707800060372300988486) (lf 11208351879)) (node (lf 59926672416805) (lf 116559507521608) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237781) (lf 1130512369127571492) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443580633) (lf 972854491231944716) (lf 16443580633) (lf 16443580633))) (node (node (lf 6420178585566483398790) (lf 864790088998453300) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 1130480481410842632) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 1130522266074546232) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 7305739396888977145876) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 864783497096069136) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 1130533258238197772) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549)) (node (lf 3424585) (lf 15570108464) (lf 3424585) (lf 3424585))) (node (node (lf 352291) (lf 864776895194464284) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 10403102742) (lf 57729796874249) (lf 57729796874249)) (node (lf 909419) (lf 7305739390291907379208) (lf 909419) (lf 909419)) (node (lf 3539325) (lf 1153012772662280230) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 864770297789153296) (lf 1044953867785797680) (lf 1204363)) (node (lf 8412490009117514285188) (lf 774706002158518302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 183623811121166) (lf 1130537656955863062) (lf 183623811121166) (lf 183623811121166)) (node (lf 140753327947984) (lf 8707800026287440527368) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 11476787339) (lf 105564391891008) (lf 9445804950002544263272) (lf 11476787339)) (node (lf 61026049777679) (lf 963864884029227052) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495)) (node (lf 208915800162364) (lf 90169483231246) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 10035389090457605750796) (lf 963875884313002048) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515577) (lf 936833943771676680) (lf 1515577) (lf 1515577)) (node (lf 193522637217872) (lf 1130537660042870852) (lf 193522637217872) (lf 193522637217872)) (node (lf 3227943) (lf 135249997512726) (lf 3227943) (lf 3227943))) (node (node (lf 5972877333) (lf 7896017190651223769104) (lf 5972877333) (lf 5972877333)) (node (lf 1597507) (lf 882790748645785614) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 135253084520516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 711654507528044572) (lf 9445669815625443835960) (lf 4630814725)) (node (lf 101716168335497) (lf 7822284265248361283614) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 13288824902) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 7231763265011608305676) (lf 7852433461) (lf 7852433461))) (node (node (lf 95118293049483) (lf 810742501865848876) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 8265096203806836424750) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798002144061571270) (lf 138001057775664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248821441) (lf 1152999578522746894) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 1098987171132375110) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 8560181045397803286550) (lf 3424565) (lf 3424565))) (node (node (lf 221203) (lf 7084261378811794538524) (lf 221203) (lf 221203)) (node (lf 1026937276495052932) (lf 1130538755930636302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059760200) (lf 82472499068936) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490145) (lf 127557845188696) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 963859940924637212) (lf 9076734940747651481668) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 864786797241565230) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 16846340214) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001717) (lf 127552744914956) (lf 17249001717) (lf 17249001717))) (node (node (lf 3154255887) (lf 864786790262095907) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 8265096213702441074752) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509781) (lf 138005084799024) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 756691608480759824) (lf 117108525670547) (lf 117108525670547)) (node (lf 532541) (lf 882790748511567884) (lf 532541) (lf 532541)) (node (lf 1990819) (lf 1130537660848177232) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 1130512368053829652) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 130851011411976) (lf 15772246187) (lf 15772246187)) (node (lf 3195253) (lf 140753998184566) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13356032135) (lf 86866250981406) (lf 8560262136579375169606) (lf 13356032135)) (node (lf 130303739125925) (lf 1008923975550238806) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206597) (lf 1130531060825522212) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248886969) (lf 9445561705045130936332) (lf 17248886969) (lf 17248886969))) (node (node (lf 783713206245908614) (lf 98960878886964) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 698140414741495816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 7969876226739257507860) (lf 3490077) (lf 3490077))) (node (node (lf 5838725143) (lf 1008898685172187152) (lf 5838725143) (lf 5838725143)) (node (lf 105565935485086) (lf 1130537656284774412) (lf 105565935485086) (lf 105565935485086)) (node (lf 16443613413) (lf 1099005862830047336) (lf 16443613413) (lf 16443613413)) (node (lf 3440973) (lf 17180917808) (lf 3440973) (lf 3440973))) (node (node (lf 1400995) (lf 954848888547246108) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 747682760361295894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911023) (lf 7674728314962298044424) (lf 16040911023) (lf 16040911023)) (node (lf 3441023) (lf 8781623047872106397734) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155659) (lf 734172510832263184) (lf 1044936275599491120) (lf 155659)) (node (lf 10773348923200854310916) (lf 8265105201110486532124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315431437) (lf 891797948437413910) (lf 7315431437) (lf 7315431437)) (node (lf 17248936169) (lf 9076680864566774104072) (lf 17248936169) (lf 17248936169))) (node (node (lf 92918464454791) (lf 963857187447791646) (lf 9445795924111591833670) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 8264925065921484406828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1130537657895387172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153056760913395896) (lf 9445615748240659480588) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 44531361898509) (lf 1008905279020367907) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 1130493675550572552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305045) (lf 936856480001851419) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 9002983966861419020308) (lf 3473695) (lf 3473695))) (node (node (lf 5838725143) (lf 7822194185559232315408) (lf 5838725143) (lf 5838725143)) (node (lf 11806492703664571351088) (lf 698139315632504846) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15369543845) (lf 1071986464089030764) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 127555697705016) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7158066364012550996100) (lf 107212047974416) (lf 1153052355081388080) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 7084333437505344225310) (lf 96218610196615) (lf 96218610196615)) (node (lf 794705) (lf 16845668388) (lf 794705) (lf 794705)) (node (lf 16443662547) (lf 8707836055084459556872) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957195) (lf 117659019165731) (lf 1140957195) (lf 1140957195)) (node (lf 131404458746023) (lf 810743595270570030) (lf 131404458746023) (lf 131404458746023)) (node (lf 12618104419007622332438) (lf 1130531060959739942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25636634742) (lf 108861181181966) (lf 25636634742) (lf 25636634742))) (node (node (lf 114908697059465) (lf 1008911876090257472) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288703145) (lf 1130531058946473992) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709890961617) (lf 1153059506470518852) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 7305739397988488773654) (lf 3457325) (lf 3457325))) (node (node (lf 5972860937) (lf 8265006115321614434320) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 1130517865209397262) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 7231763262812585050120) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 129755660517446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 783712101566103580) (lf 7674737355146901635140) (lf 10000375941)) (node (lf 128104447385737) (lf 1008893184392626206) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309199059) (lf 14496784472) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 666609713886167052) (lf 16443547829) (lf 16443547829))) (node (node (lf 6346382602072256233604) (lf 878307491996762156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 942131) (lf 8265006135112823734324) (lf 942131) (lf 942131)) (node (lf 9076798001593970114710) (lf 114359611818032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 8560181040999756775438) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 1130485979237498892) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 1153030366660919366) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 11006246948) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 774711505353801756) (lf 1286173) (lf 1286173)) (node (lf 126458200121538) (lf 10403086356) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257833) (lf 9076473698983914684424) (lf 15638257833) (lf 15638257833)) (node (lf 3260771) (lf 129757942218856) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 8707908145663846449220) (lf 4764917767)) (node (lf 15772016811) (lf 864790095776448564) (lf 15772016811) (lf 15772016811)) (node (lf 12544308436063486623764) (lf 90170355744804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249001657) (lf 7969732107153134878732) (lf 17249001657) (lf 17249001657))) (node (node (lf 87420906365067) (lf 95662344003630) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 137997836312584) (lf 101716973740181) (lf 101716973740181)) (node (lf 23220338714) (lf 882806692436803640) (lf 23220338714) (lf 23220338714)) (node (lf 3457297) (lf 130851816718356) (lf 3457297) (lf 3457297))) (node (node (lf 117110136283269) (lf 711647910793822224) (lf 117110136283269) (lf 117110136283269)) (node (lf 499757) (lf 1130517865075179532) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 1044953871208480856) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 135251071254566) (lf 3293509) (lf 3293509))) (node (node (lf 855771350710796430) (lf 783712101901647900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874309) (lf 1130531059751780372) (lf 57729796874309) (lf 57729796874309)) (node (lf 893029) (lf 9445480638052814864392) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 8781478931584518651940) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 711647910458277904) (lf 1044942872669356080) (lf 1204357)) (node (lf 125905692598437) (lf 92369580523550) (lf 125905692598437) (lf 125905692598437)) (node (lf 182526178623500) (lf 1130522263792844822) (lf 182526178623500) (lf 182526178623500)) (node (lf 15906709713) (lf 8560181037701221892104) (lf 15906709713) (lf 15906709713))) (node (node (lf 756683911430455428) (lf 94569275613228) (lf 8707908152260916215888) (lf 756683911430455428)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 91269867372582) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 9445624755439914237964) (lf 2056435) (lf 2056435))) (node (node (lf 26939175837705) (lf 105564055601216) (lf 26939175837705) (lf 26939175837705)) (node (lf 7986421783) (lf 137997836484616) (lf 7986421783) (lf 7986421783)) (node (lf 15101321431) (lf 1130522266879852612) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 101165136543766) (lf 3195173) (lf 3195173))) (node (node (lf 963857191810515078) (lf 7084333429808762830864) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197744825) (lf 16845488142) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 1153059509154873452) (lf 7986815079) (lf 7986815079)) (node (lf 3293523) (lf 108864805060676) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483101701) (lf 963859940119330832) (lf 9445615772429915291704) (lf 2483101701)) (node (lf 1035923583082487970) (lf 8264925058224903012382) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6510223377) (lf 1269808) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 9076842994153359736840) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 123156577386531) (lf 1946296333) (lf 1946296333)) (node (lf 1071952929991475342) (lf 864786790799114286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881943) (lf 1130534359494672422) (lf 122610110881943) (lf 122610110881943)) (node (lf 1056865) (lf 129751902421006) (lf 1056865) (lf 1056865))) (node (node (lf 114358941237388) (lf 116561319460936) (lf 114358941237388) (lf 114358941237388)) (node (lf 105565532881064) (lf 1130534357481406472) (lf 105565532881064) (lf 105565532881064)) (node (lf 9445746397716005191888) (lf 1130522267014070342) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801))) (node (node (lf 1261056275651919880) (lf 7896161305839299887120) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5704851525) (lf 1130531059349127182) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 81372987424776) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 140750776959046) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 864776894858919964) (lf 9002902928456405270596) (lf 13221666949)) (node (lf 1044928033423917192) (lf 783720904437121068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309182611) (lf 15838961772) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 91268860657676) (lf 7986896983) (lf 7986896983))) (node (node (lf 774704907278172292) (lf 954857689941966892) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089970077883973778) (lf 7896161325630509187124) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287348809) (lf 127553751547952) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251))) (node (node (lf 3557007381) (lf 6420169578360718196752) (lf 3557007381) (lf 3557007381)) (node (lf 1400987) (lf 1130493675819008012) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 1044949473161969744) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 114360215797796) (lf 3506491) (lf 3506491))) (node (node (lf 10478020865789331144716) (lf 954855490448949276) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1035945575395639430) (lf 747682760227078164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908905) (lf 101164197019656) (lf 1908905) (lf 1908905)) (node (lf 3211625) (lf 140753058660456) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 783715955963707422) (lf 9445795923012080205892) (lf 11208302727)) (node (lf 59926672416811) (lf 105564391145536) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307530389) (lf 882795697320525860) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248985321) (lf 7969741114352389636108) (lf 17248985321) (lf 17248985321))) (node (node (lf 96217938927759) (lf 1008901984982138926) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447589) (lf 138001863180315) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 936849887965347896) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 738671705970737172) (lf 3408153) (lf 3408153))) (node (node (lf 954862087049461892) (lf 774711504548495376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559197) (lf 1130531059214909452) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 1130534362850115672) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 13288128560) (lf 3293511) (lf 3293511))) (node (node (lf 8191210140077751713934) (lf 810733699665920028) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 972852292208689160) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 8707836070477622345764) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 1062958370958917680) (lf 1204359)) (node (lf 125906229502117) (lf 6420241643651337650206) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747471) (lf 1071941933532561430) (lf 7449747471) (lf 7449747471)) (node (lf 130857723298000) (lf 9445624753240890982408) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1006739467) (lf 107214062026798) (lf 8781695132953935151192) (lf 1006739467)) (node (lf 61026184060967) (lf 7896071249239915102252) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254295) (lf 1130511269750145062) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852630077) (lf 9445795892225754628108) (lf 7852630077) (lf 7852630077))) (node (node (lf 10035244958226898321416) (lf 954868679756505152) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1396146674166186006) (lf 1130511267736879112) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1585337444088873040) (lf 1130533261996294212) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3326245) (lf 118757322850326) (lf 3326245) (lf 3326245))) (node (node (lf 963857191810515078) (lf 7084360451406527102992) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140750441922748) (lf 1130494775464869902) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 5460866824533992112136) (lf 7449927751) (lf 7449927751)) (node (lf 3490133) (lf 129755526299716) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 1008885487811190800) (lf 9076689898154307928120) (lf 4630618117)) (node (lf 101716168335525) (lf 7896017198347805163550) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750363153) (lf 13153894427) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679221) (lf 9445795890026731372552) (lf 7852679221) (lf 7852679221))) (node (node (lf 80999653353768227677749252) (lf 783720904101576748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 963865983540854830) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116164759) (lf 1130538757541249062) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105569) (lf 7969741115451901263886) (lf 2105569) (lf 2105569))) (node (node (lf 5570207763) (lf 123151745351747) (lf 5570207763) (lf 5570207763)) (node (lf 1564861) (lf 1130538755527983112) (lf 1564861) (lf 1564861)) (node (lf 1153045214564909264) (lf 1130533262130511942) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326257) (lf 9445615753738217619478) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 6346391615862070296604) (lf 1269787) (lf 1269787)) (node (lf 125358554259650) (lf 1130534357884059662) (lf 125358554259650) (lf 125358554259650)) (node (lf 1621353597059760200) (lf 7969660047360073564168) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 134154378182736) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006706695) (lf 107212853280796) (lf 8560226106682844512324) (lf 1006706695)) (node (lf 1400875) (lf 954857690277511212) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 16846323828) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 108861046964236) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 1008900880973979692) (lf 1140973575) (lf 1140973575)) (node (lf 31339638464533) (lf 963875879145504832) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 130852286480432) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 9932505108) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465157) (lf 7822122127965194256400) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575925) (lf 137998104920076) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 1071971070926241872) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 140748495257636) (lf 3408193) (lf 3408193))) (node (node (lf 990895282651873428) (lf 6641602571436743295004) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 40136939708425) (lf 882790749048438804) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 118756383326216) (lf 15906726091) (lf 15906726091)) (node (lf 3506539) (lf 135255903092846) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 9002947965552190685254) (lf 13355835527)) (node (lf 59926672416781) (lf 117659019165768) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704738771141) (lf 972867689868099620) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443580601) (lf 7231952416195958210572) (lf 16443580601) (lf 16443580601))) (node (node (lf 711647915559436422) (lf 878307492533633076) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025301) (lf 698136016694919176) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 7674674278363839266836) (lf 3391773) (lf 3391773))) (node (node (lf 2080563219) (lf 92368640999440) (lf 2080563219) (lf 2080563219)) (node (lf 12953575599) (lf 1071941932861472780) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733)) (node (lf 3457353) (lf 15838576688) (lf 3457353) (lf 3457353))) (node (node (lf 417827) (lf 7822284264148849655836) (lf 417827) (lf 417827)) (node (lf 57730333745161) (lf 16845553686) (lf 57730333745161) (lf 57730333745161)) (node (lf 909415) (lf 7674674271766769500168) (lf 909415) (lf 909415)) (node (lf 3359103) (lf 9445615762534310641702) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335435) (lf 878307490117713936) (lf 1062968266563715120) (lf 1335435)) (node (lf 8412526037914533249156) (lf 7822194193255813709854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 183625824469006) (lf 1130538756467507222) (lf 183625824469006) (lf 183625824469006)) (node (lf 7986913395) (lf 9002947931467330224136) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 107215269986368) (lf 9445840978799563292776) (lf 13624270987)) (node (lf 11142328842871013457958) (lf 1008900880974020652) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12618104419557713788998) (lf 1130517866820010022) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208915800096828) (lf 91268994875406) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 10035389090457605750792) (lf 963875879145463872) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543157) (lf 1130517864806744072) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088873040) (lf 1107993270875504708) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3309863) (lf 140747555733526) (lf 3309863) (lf 3309863))) (node (node (lf 3825393673) (lf 8264952072126085890064) (lf 3825393673) (lf 3825393673)) (node (lf 565315) (lf 1130511268139532302) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 7969624018563054534664) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 140750642741316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 92369916755996) (lf 9076770962947600744504) (lf 9463472261)) (node (lf 128105521160359) (lf 7896071241543333707806) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839167571) (lf 16845946950) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 7305550241306580729868) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321394720901) (lf 878300894926897196) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369129474381430828) (lf 8265105211006091182126) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8191327264458147414166) (lf 107762541953072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1008922871206674499) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 1130481581190922252) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 1130537660177088582) (lf 843843) (lf 843843)) (node (lf 3506485) (lf 8560226081394077073430) (lf 3506485) (lf 3506485))) (node (node (lf 1286299) (lf 711654507863588892) (lf 1286299) (lf 1286299)) (node (lf 1026937276495052932) (lf 1153059502846640142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 197919140266056) (lf 7231799291609604079624) (lf 197919140266056) (lf 197919140266056)) (node (lf 3514795) (lf 129756868477016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 963856087936163868) (lf 9445669822222513602628) (lf 1543626759)) (node (lf 11745468587) (lf 95668786495534) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610133) (lf 17181139072) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896681) (lf 129751768203276) (lf 16577896681) (lf 16577896681))) (node (node (lf 2080497675) (lf 864786796906020910) (lf 2080497675) (lf 2080497675)) (node (lf 93089501971846011145191444) (lf 8265105220901695832128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384981) (lf 135250333057072) (lf 14564384981) (lf 14564384981)) (node (lf 3326217) (lf 114359142055956) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283283) (lf 6346391609265000529936) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 1130511268005314572) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1107999867945271376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 108862791794726) (lf 3522881) (lf 3522881))) (node (node (lf 1288046537603203086) (lf 7895981168451274506268) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 57730333745223) (lf 936833944576983060) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 134149546344456) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277173) (lf 8781397866791225835556) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1122313) (lf 107212987498526) (lf 8707836089169320017990) (lf 1122313)) (node (lf 130304812884133) (lf 6641611587432091074604) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 1062939682415673380) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248755897) (lf 7305793435686459179020) (lf 17248755897) (lf 17248755897))) (node (node (lf 783713206178758790) (lf 107214463893556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1130485978969063432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 7674737328758622568468) (lf 3522845) (lf 3522845))) (node (node (lf 188423) (lf 6420241635954756255760) (lf 188423) (lf 188423)) (node (lf 1581121) (lf 1107970729880502284) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1130537662458789992) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 107764488110136) (lf 3457357) (lf 3457357))) (node (node (lf 1466531) (lf 963856087936204828) (lf 1466531) (lf 1466531)) (node (lf 128656485138570) (lf 85222217875478) (lf 128656485138570) (lf 128656485138570)) (node (lf 131407344877742) (lf 7969876220142187741192) (lf 131407344877742) (lf 131407344877742)) (node (lf 3473791) (lf 9445705834526858215462) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p38253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48de38c82c0a46b03fc919c28f058148c600e80fe8e5f07cc397522f80820242916c579245711e490547498ff21d2419a522986e20c12904c1f324114426020808c891b07ec8844489891213ac246522781d2009a912c36d05050ef61d283bca447142c0ea472f844a0b0c38cc72f0e31485e1d29216a4430bdc0b6521f8b4611f290ec5510aa6009a90dc28f01f148661d38577242f012c1dd521580ba48123e2c7e70f8a1502909c1fb046548461cf80310769482e1d2920aa41f1bdc381518984ce0d523b2d1890ec9483601884c4a417013c1de514f8b4a453a904c2950449481e14780fea40b0e842cd84930789480e3e685ba8fab1f5439052018ac616f28ffc5a70cb612be2aa85fe895712bc2558504a3fb1dac3e651fb852e0892262c39f0ae2116c1da44c3898613cc26251f980fa448a8fbc445098147d631285830abd47ce22e83b4a3e3160c23b9174a1930e9486447d58ea61f542dc51ef8b3612741e251ed8f661b728f5c06d01210f362d68071079947a601f8123237d45a60f89168a3cf003c005818ca3cb002c0c743c7874e0f1a8f1c2490125478603b83ca860f08440b38303860e0ce418151df8a0e143c298510980fa44228eec4b1078d06560ca8ed9034e3e120cac1a503563b820c8c195002e06426e5cdaf1bbe0b746e551db827605a2393c0b122c217ac13d87f10fb61c9a8ecc5910b79475e2c38220a3ab11cc28251d38132031a0f6c33d066e14440f651d18276063a8e7c6b70a6d47363a987d4840f07c401a8279040d472e09d816ea3930cb48e3c6b9012947162ff8616a387026407c51c1813203d28dfc099019508d60fd85af046946f635d8536a3770ddc88b43bf874a141c1df51b9865a025229cc33b06860e5a29bc53909d214da3a8c803066a1d843a851b7889a144c25e51b5863246ce3fe87438fc61d0a8d8c3a50b060efc285848103ad46be28581d683b306fc0ec51ad865a0e428d5c5110a6146a604c80c8a34f07140df80c8888f111c31847dd8f9e1f9c3ee51a5813203da8d1c1fd04c2009a859d0b302d146861bb8390a33f00642af518d805e46328cec3a100d20f128cdc7130fbf1f643ef5199867a0d3c141519783f616ac2af51958f861b5a8c9c143095611428c8c23d0b5601bc118518f80d604ba8c6c1f107ba016c103918b810a1c3e38791898fce1b623f0c7d10e671f8439951878b76461611291838f861f32397c7e50e5d460600b801d01ed45fe1fa83db163545f612f82aaa2f733f416b8bf0a2f3118c8bbc7ef0f2b1f8c3ca5175874a01141de47eb8abe1a3c31585048d9b1fac36687b70a3545ce1ad8388a2e31c343b5c7e50ed545be0f88206a2db01b4046516b849a0954113808c8c4f1a3c3138504a2d30b5c2b480390411459e2b383eb0b79459612f809d01e9034609d816a819b033400680d083c306ec0bd81e0a2c706ec07181e2a2c30d9c2f5869ea2bf0d741cdc51d07160e663de87bf0eb907ae0e081ea83971b3c38241738372146c22f81ca82db05b40078172812b0e6c19b8398812702540058092a2bb013c1dc46c5889a009400b84c1097e16b41e546c380121b14361515b8bb20ffa8acc09b01950f3e03d83cea2af14748aac6a922a71fdc3da46f18fc61bc21e7c3a7097616b41e751518af20eda8a7c1fb047e08ca89ac569040d11f61d3913488e311c423e8504a29b16342df514b8c921a228a4c35d071544c60df9130a28f04ec0c943c9874e0f228a2c3a503f201440135143a27a16f28a0c25f050544fe5db8bb50a0944f689c87cea277161c02883ba8ecf1ecc3b351398fce1c3a1e4c4b3079144de2d1912ca26b12cc1e6513382761c5e02682fb02dd1b2e36587168147071405151318a0a0cfc0ed512f874e0f22896c3a7079544ae2d491298b620ab2891c3a72245446e19d82b08e03446c38051278be60ac2892c41d218b1b443834789a18a1e22891c5b1079544862d78232a23f07ec11a511d82760632854c50921511e163c2911b8ff21ed288cc16302ba009a88bc25f056144561d383cea2270e9c2d883cea22307ec2d88234a21f0dbc1cb46e38fc21b8a880c1bf220144363fc8784a2171f9c3b251098b6208ca3cdc7f90f35441e37b87b68da31b443c45105a17a1eda3d1c7bf0f451b3e367879ea2071e8c3df8744a2030dbc0ec50ff8ece1ecc38a50fd86da439287dc73d0fc61be287cc5bd21ef1d943f387cea1eb07040e280f6a1e71cf43f187eea1e3097c15650efa14e1fca876c0a50bc24392875c7f70fd143a61b68390a1cf07f40ff8354a1cb097c14450e3a19e0e22870c7570def1fb437b46e9a19e0e1a369c6d30dd1437e10590dd86e20a0a86dc0f303d91cee3f6873aa1b30ea41d58504a1af0b1417150d5887e128a869c25f06e20d52868c1b90395433e85e8756a19b038c4b350cb83b207541b9816ea193160c1de50c78e1a1f0e3f2871881fb036475040fb81f6005407e475f90060e1c36ac6d50ebd1b0636087c30a8143163ed87fe8e571f6c39550c38276009a860c1c103d942fe2228486a17b1fb43f550bb8eaa42e63fc8700a16f2004384c7bf0e111fde3fc87f6a16b029414450b3864e42c61b58390a15f0dc414250ad871642ae3fb87f90ea942a61ba81d8a14f1b4c37e41d7837e075a852c1b906b6072a851c1bb03c1) (ReplayFast.packedGroup 6 0x4cba94ed1ed25394ce62b4858d22864bfa8e6d1cd24a700ac02b9252a66f04ec179816ea66b08dc10f5333846e1232889c4b322254cc602883bca65f473404244a9895a12a4282532da3da1f4c8a6532b8ace4c8a994c47922b94c9e2ba916f04d246fa992c579242d12060278480a6470ed421f9321881e4c7e3bf878ca63b08ec96b51fb8b3247ea98dc2450af64c66179821ea62f01f489b53158b321ef2987c2d9261d4c4e03d9136a623168c8f0530b8b3200ac081930aa61f15cc104530d8b32016c085930b853a4c26042919504494c1e2d88230a60b01bc048530387b616ea980c06b0246026490d52ff806a09cc8b752fd8086091c8f552fb89664a1297cc46725ef1e543c752f5a27a16fa972c03d07aa4b9410447e185821f842df52f389d21302978c54322594bbe1b890e4a5db49a430b52eb852a297a974c06f25ad4b9e93491370c2d4b9689c87cf23b14b8e01e857525be0b5c970c7690d96082296fc45d07694b763248488a5b715d48b790ff07694b668a187aea5af169490952d58b0e087a969c9ab02fa259a968c34305114b3e2c3821ca59b01b404552cba2d24b262b49142a58f45a4962d1390f9e16e2961c045011d4b0601e85690b761f3c89c916f257f09a48f452bd8ad216f2931c03d076a08242299262a307164c8c152bba4364ae600e8192a437167403487c32436089295bc2a90fdb16ac88f447585521fb2237c47508dd493e033924ea56b146c3a587b6a567099c2af52b1828a009a957c379072d4ab63248482a557120c0b752a988a605aa953c3770729460e8c1924a8b83170492552a5a2164a8e3e785bea5431f348ec529f8baa1eca94ec7d30b7d17063e185c0a537442c3e79166a53315942de52978ae20ed294ac18102f62912949c18107894a4653b817d141d4a3e2b387d6a51b0114945c57907754a261b781d6a3df0b240a24e9da3de3a722e0c7cd0b7f170429d85bea50f14440f44135826a00cc04b86c2a3df4a148f78f4e89031204864528580e244ba941c0710fc54a066398c750a09460e8c19278a4ff026c8ad527da4f2159c01d87cf22160ed2925c061249549ee2c98224a4f3159c2dd51f58b5244528f9c68d0c4a1a2a8f7c4151e99461e2b285c0a30b15fc1dd515f8b9a19a433a86310abd1f762c7861f0b721f7431f51358172009a86dc5112181432e35d80948ff314240ea47218e4208923f6c5ab04611f9e2b391d88fcb158c2dc47e38b464452313d0d90c4d1f6e35a915e8fb306fc86547d78b26461a3e5c59323091f262c985be8e4f0d9c39347c787be490a3dfc05724951ef602d92088f670e948fa47b1874247ba3d7c1f122691eb6213840a83c706ec0f1420583e20812101c1f1040508260f88208839b06e40e641cf8372073a0e4c1b90391077e0dd81de878b0e841e2422583e608923d5c37b21b51d861f591f28e8f1d843a3470b8ec21c2a37fc7610dfd1bae3b086ea8e9b1efc3a647978f7e1ef23c0c7bf0f2d1d4e3df87808de71efc379425d8ea60972364c7530d911cde3a987368dbf1d4c36f44438f66110a363c7b30d8d1dbe3d9876e8eff1f6c3bf47778fb61dda373c7db0dcd1dd63f187748e7b1f8c39e474b8fda1d2a35fc7ed0d7d04e63f681388ef71fb43bd474f8ff21d3a3a0c7f90e811c8e3ec87228dc31f9c37040098fca00222e9c7d70ba515063e585408f531f242a047a78f8e1502273c7b109cd1e3e3d584e68f1b1eb4273474f8f4e139a3a6c7af09cd1d2e3d484e688871e3c22147238f1a110a19ac74f06691bb63a683348d7f1d2c19a425d8e46097209cc6ed0271002635f80088d8f1b1c00446c98d920022911c1bf244549de2d483c6a35714248d551df89ba477a90ac3e1242947861d391e0a3af07e48eb519183f64642223c68f088d081e2b78206a3270eac8c9515b8752456a8aec3a522b949d61bb90e8879301ec1e45151874a454223ec07b08f942a60df90a8828b070c0a246318d1e18c2118c1fb046108be0fd822e87ff0ea41ff41d3837e074a0eac1bf03a9076e0df81da844307e4110421f83f2087a10dc1f9043508760fc821c845b07ec11643b9874a0ee22efc6910bbd0b3e0ff82ce88a30eac228421983f208620f4c1c103d107be0e081ee83cf07040f3527386d21a721ddc3a507750ede1d283b6a4e301e4890514f80f2453a937c07d222144ee1d2913aa4bb0fac92e526d8a1605ba146c6250cb50a1e143833b051947ce01d91f2a4d701c4934c5a922590f361d384b10799499e2bf92168dfb1bf419a87bf0e9d4996037823383f616ac119526385a205ba390c7530e41498627584bca30b07cc8a682972309461e0f98297230d497e02291eaa4bb00ec8b390f723e51e7e273879f0945496e8c185bca4b3003407c512183f644828eec5ad23b9495e3db87938fda1e4a8f9c39f0ace47ca927c3a1249d495603d91128c4f189c282814308a1475603e911288ff11fc8ea43b5873e0ed2929c1030109494603c8234a49f12541e251fb83e647ea926c4e70f3f1e7c3f187aaa497164c904524981361412923c5670b1a16ea922c10f0109490e2b291d8a48343dc8ec51cd8dbe47342dd523fa39a1b7a36ec6dd05821ecc39a521f80f6487a237c46f0a0948f62d183cb874e01c41e5523b808a024291cc57108c218fa372c7e50dc9)) (q (ReplayFast.packedGroup 6 0x7140e0859d00d22ec245dc33d069e0a24a438ca916e617cc0e281c1074a0e9c68a8d35006e167403488bb18fe09cc2ba916f17d21c3245dcca9074e34d4034859d074a345401b8549038a070410e8221117635d41238b29021e0f5c04286d717d31f0c5d8d209044a481c5d848bb99520e9c69a80690b3a0e9468a8037069e06dc0df834507aa159c5f48d530ece1dbc1da8403078a10fc3a58787083e034c14a82ab109202d445d4d5380d216740e281c10e3e1f4c925822526062ec41478d531b17049c07a4be9874a34541d38d3507aa16d46548069006e2ca4129810f05e60bd40428be91b161b648859296a90f070c0e281fb004e0e941d38549290e2dcc68a8d35006e522c63f821d047208ec5948d75021e0fbca47c05d0b2252362b3932ea9170e9468a82730806354ca3a86091ae952261d28d150aea09cc01b83a71a6a22441208b2907ae5222a3ac3a71a6a0e94a3a8d14a90f0e941d3948304ea15bca438b5d16c200f4a458b6d0b220f5496c548b874a521c5ae84010c122d92a43c3a5006a101c2028d09290e1824688548980ba4d9aa43c275074e0e94681856f0b22521696287aea90715241d383a5290609dc2038c6f1a06087411c823b162a34441f188cca907070c0df8b5d16c22d342b6821d046e08e411d8b5915e62db401883ef0b2216ec3e7910b076a114c0d2816b168151de19e834f05122dcc5aa8b7728ee52065bb8b730ac60cf41a7828916aa070c1a281c516a20ab414b947f04ea2d340fc9145004e2d741d38b6100d20f543eb547f8386071445d88b7004d51de2b181c3038a07ec01383a516ba51eca3b947d84ea2d32a3dc1c5038645145ae858d03f6086c01383a70a922d8410e83d5083208e42dd8b3d15e61f4c018805d23da0214a3cc10121e9086e0e281c3228a2d74021804d15e62d041f7927d08c22dec2c281a516b208dc10d5477874e2d84a3ac3d51199086e17a821aa8e702d40e654718bfa44b2a37c427016a07349ca840ea8db15fc2be8482a8d71ad4a34d0e30d3d519e11485b2a8cb0c5c1c487430eb1518e0fe81fb05554b76285809f0132141419f81d882cf059c96e54618312062c013545f83721d2aa2ec2650561516e2179459a8aa441c28e54578e02146aa2ac365015a0732a29d0571c360f5c83954518c7a1a848bb944aa89f175c1ff544d89c24ff2a25c43f099a119a159d385284d0abe1598343055d512631e8ad4a88f4f5c8b05445887e1d3aa21c6d509cd0a8607185f90541510635b8532a87f1dfc383543d86ee0ab2393c25905721c9aa1dc63d05c550e62268144a85f1954a17541ba8361fbaa1bc73d05c14f8e0a393e2a74f0d949d3863d0dfe1fd4a13543584d60b7aa19c079223950c63169364a85f061c35590b703bd449e0699126a85b1cb4150542b86520e52396c7090e594e76283939ca35f0dbc8d754298846507aa13c5eb0d41509631e93faa847161434454218b9e0952a0fc50f0a6950762f986a8a8371e5423354198bde17b42af541789c64ff2a0ac6b92779504e1b1863d0d3950469c884a2a81f030405d8026a81b10e4099540b8afe0ef2a04c387280f433c34f5405a2060c62a01c69f28034e2c20453ff863246ce8d986a6a7fb1adc9ef53fb86c643cc34e53f98b5608ba9fbc50903ad4fce1ba93f2a7eb11240a247998dfe1e629f9c50927054fc614193ef8b02087a9f6c36927d7178434f53e984160bfa9f3c36d276d4f9622284bea7c718cc18053e18186074a9efc4390a6d4f760a38302a7b701d401353d98d720e5a9ebc7f30f2e145a9eac0e303bd4f4e862841e8ea319541628750a7470dec9d153d18d4e42dc0f153cf8b5a0f1a9e6c5f90d514f2e89281dea7834f0420d53c9829e4342879d0f305c54f1e3548789083d4f161a48284a7871aec9de53c18f121aaa9dfc16503ad4ef61948094a7771d3440053b98a1e138429947518ea21aaa9dbc377072d4ed61bb82b0a7670f0c25253b18a124a229d7c6550d4d4eb635d93a4a757141c9d284e309e6120a9cec50f27394ea69ca840aa74f0d7c05a8159039d4e9627193a0a74703bc86d53a18a0e14ca9cfd395039d4e7626e8532a7371aec8dc53998b4a08ba9cbd38103594e563bf86faa727010c04853918f4620029c7c5ad07954e3632686a6a7171d4c3f9538987fe14129c3c5eb22c202d49c2c7f10efe103a9c1c0c303b14e0637b86eea6ff121c241937d809e46129b0c04d26c14dee0268218a6f3142488053778a1207629bac07b225d4dce3738706a6e315d497f536f8af64db6021821ca1ff00f498790ff0989430e03990c2a6d704ec8a253698b3a08929b3d2ff021e462a9b2c13d059d4d8e03a92b68e2f11ec38b523180e648c40cb5361827e05a29afc02f021e462c9a1535d8b264af29adc08523da1f4c8ec535987060254537535780ee49a294bc461252d1e3620f86d10f194d562c3921688eb01d423a47258b2616f214dc569005e015c36c86d722721f0c3d782090f7e49ec162835f05361d24392827aa5bf00b41f692dea6a70b5c1015351a3da021298dc04d2635498e2ba9262a69f144c860534d82620332314c629059d4d2e03c9212a69301342c282fb043d4d1e3ce849ea68b012c1dc53438ad24bfa998c58726614d0694e8084a67f1d5c1c4533d8b220f8c017933b8ad2) (q (ReplayFast.packedGroup 6 0x2cc458282f7009a05c2a4cc567038606fca4c85bd24ba1f3c885913903562bcc57d803726e20ed42628b0508a62cc402682fb02e1526695185930b22070c0e2910b22721d840d58af316322c2457d937103f62c140269495874e009aa48c1c3038212cc0c754898ace15a465f805118cd52062c785bca43b070c0e2921ca8f32e6420c8cd6a8ef10645cc46e38dc6330aa3ac54d0be1354e307821a8d971b2c2a0486d9986104c66346e3998e10545cc421b985e313c436821b0dc62c046a9804528e951c62d5947104614d6e61e83d51895354e0148af3008a010c5ae947d169a354ca3b8b6c9aa715b43d791390f9e49a45b083d523b11b8e3718b48902b01740e281c101fe0aa45a8859d29151b8e10d886d0052043c40a8d5300ba1b8c8e68bad19a60a3c1548ca50b3a0894a45871b07ae44e4688820700a231ea8e6c05d0ac60f8c9ad46e380ba0e8408782770052025c8e684071a2201440278c7b17ca07c4103870d0e2200243718149016d47362b183e30b2247326a9d269021e09dc6988d530e361cc4160828f19a62e8492587ed1931354e28181c309f213c427f81c52272081c9409145080e340a6a3cd11192a016c2c9948a902b09dc10d886d00520cf41a78289037e0d2c6a9820103e215bc97f870d2902522440a83a100ba4d9c1eb83dd1a12356c027830517be0b744eb80a90292002240ad4810ade4bfc38681f1021e09dc03f833d069e0a24a3c8815025a4d5c69e86070d26351a40ac029037e253440a8405292a02a4027800902922f7aa3cc057080a51e2a44c6090435520ea418d2907e634b2a41c3dd07c2352aa40d477009e10148a884770c122f7c0d38d4aa8f32e949ab8d288ecb1d940424d538436354c10d81c3038a4514a3bc6092929362e0e281c11b0f0aa407f4d538c1210147a7421b869e0d1410d82b1051e21b40e281c11aa6362c0148d8715e601140218b5d28fa2d342b682c122de4b7e89c87309b0f09dc16087312272101c1038d8700a201145824d87962a010c6374d5384360a3c43680291b0e51f46a9856f22de1c4439982c1069e0d14a3c82b09b0f0d3c1a2821b055a0ac4436833d051207140e08d871b17040407b4d87809a07140e19145051e00a40e08d8728ee4b7c6c5840728f72f5c0cc91e71805362e5ae83d71b154b7e0e281c3228a021436c86db22161ccc160827716ba2d042b692df252e2da45bd947b0cea2db2a3bcb77080e34626c3c1c50386451402e8d871b1735d45b04d87880e340c6bac5b123c1354e5a6840718de013c5e58d35838607040cc8b29831a2fe210dc21b16523092654d23f01092ca6594821b18a651f410387110e662dcc0e281c101fe2e32594cb2910da086c629947d00522d34579856f22de1c343e18ca916a2345602d91fa99532d342b7802922de44e43e78ca916da169488f4ca98b1a16ec1f1926f16c12ca65948b4898ff07140e08d8a965321b4022821b18a651f40e281c11652081c3888733080e52545b98d8b17392dce14c810505812ca6022840718dd22ee0a486c68437314c0e281c3228a21b40268043067a0d3c1448b2916e62d745798b410ada22ec5a882310b16169410d8b6c96e7101c13b8b1516e6325411885b10b4a340c68883e314a92dce14b8a4e9653013402181c5038645145948277080e2c545eb810f16e632545f4c2970b32016c160871904492dce0e281c3228a08dc0d28ce69653013402181c5038645145ae8af3168215b445d8b5104762db42c6821a917707140e082970b32016c112871b22164b7c5b480ff167a10645b0819907922d12436c33d069e0a240e18345038a21b45f481f90402451445d8d53004e0e9c63f8b2904ee520c5bb8b5d16c22d44a4082ad052e2db41238af307ae23a2594c3a7069e06fc1a28b731b0e345469a8b29055a32a414b80b510912ca62cb8037047208ec5948d75021e0f5c02e948c98ff313c19e834f051207140e18be903f2009c6a9820110da0d14a4182ad29212fa6436833d069e0a240e18345038a2fa4a4482ad03f6009c1d28c7f292a52645bb947716da184c5c186a30d262dfc32f8b7aa9330e94a3ac407187131fea3e8b7328ea31faa44d47d03860714a3f94992922361c63f8297195207ec0139475a8ea52246ba5491a8fe07140e080ff03860714a4b81fb004e0e94a485499a8fe07140e08b77053203fc59e547da93251f45b9549984e609dc63f5497a92e0a6414a8caca92f140c27c84f109fe2e5414b913e99a707140e080fe90db21b45f4ccd316aa070c0e2840717d232fa6a9cb5519a6070c0e29145080e32fa45dc1c3038a354a436c8bb0bd621b2a45c1c5038203fc87a828f02024c22a43d1950109354e10e81f90a92009a436c33d069e0a24a4388bb1aa6522ca4a842301a617cc0e181c50382524ca4b81f9004e21b420f878b0e16078aa4bc1c3038a526401394971121526644794978c12093aa4ad495080a10045ae549596ca101c6845493838607145d89495004e524c46654959192524e2128c40a9170d3c0e18345038a0704155947f2922009ca45886aa9230704436948b81c62e742038b3c9aa707140e18be9874a009c2a583ba9763049c87a48bb867a0d3c14494870386071445d80270a962ec41dd8d14976332a40fc8c7f16e6154c9b8870d0f862ec48968d349763) (ReplayFast.packedGroup 6 0x9cc69481fb038613e427f81c51122009c40a914f2242131c6058d5f093a296240acf4f04e634a402e833d069633bc39894830cea356c17f873585b22942398c273010a4d9c36c8575227234249a991128dbb30bc5e5805326662c942d29499069e0d1411d823116620ac2101cb19165a30bc0298bcb26662c9410d8425040651bc2018b61102a523a101cb19165a10946178bcb1952014c9998b250436140c1a781c309f20d1427884ff038a07041d291450c02523c36e92811a7209cca4a84170e621cd45d086e1227247b407f8203010a0ab400281fb016e009c0a7804f17b51b7628184f909e213fc0e281c100ba104c20a8c83227e09cc07f8085051e1b72a47d48f16c12cb60e181c5116a45145904b19a6662c64a4c841316595266617821b00a62f2c9998601164952560e281c116e60b049038ba0a91f104c5bb4815882a205459e546f9a06180491a533d9a322e7423a8c94a46b104c68c4b2596da2c946a78d31195201741ee802b038607140e084031a22451463d8273010a1b6c3998415246a2eb2999c053226e312a673cce703563432996c085232a47ea97ac6010435444e0278bde9adb2f7c0d28cee9a3f355c1f48d1898ef04ac4b84bcb80a6354c6254ba9838606fc02682f302d12d066568c9908322e5259ac2ad19a52c86015803116b92c5661c83d718792bce2ba9366916b00bc0158b4c80a7086c45a8605043622d42ea8053069e070c19e81c5160a15fc8a282830be122d602981c3038a22d45799145160b2c141f783f51a112c1658e83e716292bce45a8053185e07140e08b2115e62cb45828b1d04e64d0c08987110e662dcc1608af7051e04cc07a4b21838607141fb83ef07ea0f8c6548d091a962d946ab8f4f1a520e9413993430e221ccc1608297193a07ec88980271816013c57ec19917bd22d60298c2f04360d3c19e8afd05062c841fb83ef07c622d45b48b5d16c24df45a048b59612314c8948bcb116a31dc59a8ba8979731bc59a8b9c916b44a419e834b0afe461402783b708ee0c1445a8bcb170e2cd6139934325be2dca45ac34f068a44a415885b5037e22d41398b91053202d46b689c8916b043c0158b350dc244e49a18b91012e015c14c80b7116a22e453f814d0d852cd6087873103322dcc1608b892226525a584c50309f213c427f9281161234e2590cafd185e2bcc5968b05161316342b492c526852bf602981c3038a451468f8b1507aa0fac58c8b21074e47741e4912d166a2bf42d883151611349605a897e9a3f07140e1914504360fdc1f783e31a1a346468186111a4a0e9c8ee86a31a3d44a61a78345038a070407f912923c14ade20c8b9ca54b015c02c8ba908fa2e226b6d123049d351ea488c02979f4d5c0964053985e2c0402981c503822f3c65492a5005635b46a392b70b2201746588f4f082610546418b91291603fc1548c62a56f140c27c84f109fe4a049af933900b6015c69c8c99256e2e826c3cd03196231ba6a3c02b195216d40e181c50382451497a8d031a12104c20a8d19173a361c6a352f58056100ca478d289adb2c046178053179e4a940e181c525ea352c6b68c77228a100c6864d6da6be4ce402d80571ada32846c58ba8a5eb30bc0298b01179e4a9465492f5184a2f3c6178b0100a64a9465492f5074e070c0e281f9228a009c026933317ae0664a48932ca6670e9c9998403033252446055333838607140fc9145004e01345ef840317ad4cb60e181c517f2302c8a2840318054bd6139934326be1c4402b80590e660b04147949119a62e22952cca916d24a949968b4d005e4a74042805925e94cb695283a7038607140fc8027009a2d065a0819925eb52445a252a5838607145b091110b2201748a28b5d244300c4a464ca9822a043c5b24bcf960230bc5e78ca9021e2d22654c21b0c0a30bc28184f909e213fc654911124424a0499c8d38a44300ac02e8cb1010a4cb46415111969a2d84658c05d267932a610d8605038607148a28cb116ba2ddc5b08031248e01746544cb1838a070c8a291111a3234e42c88cb0a22307140e191450b1a30e4658c02b24f21f4c8f68c1b810a017461e4bcf960216d410d8605185e17845e790f5185e0d3c1a282b1183626448889496983704240878b3c979f07041a781bf068a071421c912d243a16c415680ff292e279c52f8ab9049e08441068aa715060d84a374b31826643d2588cb19165a104c58e4afb80d21f5a029cc2f038607140298b1115e62c548a28afb16092c466178b1116ba16fc087802b0f9e1f4c89c91ed2686021463781ab00ba016c6738d0326663252588cc2f038606fc0e2914516222d342b4802f0b7e1f3c89c820905a206840d38b4516822ca602791da96232bec0e281c3228a070c0e081a116512bee97a934280a7014c617417180ba0f12029d29d02e2526495280310ace0eb43b083b5098a114c6198b31021e0214029805b037e32c49108bce80a72cc4087808500ba06840e181c503f62bec11b8b1117b6014ca4a4b11837e07045884b31837e2d049108b7a95f706fc0e0810f010a068402e8afb162350cc0b682f718352bee2468bda82e352645798b1102e2162c2c6858f0b262cb459a8b092242447c9b18237051e2bdc582810504e61f820b8c0370ace070c0df85bd24ba1f3c57d910b22720ed4262937108a6)))) (q (q (ReplayFast.packedGroup 6 0x47b42ea85a90fa6100c18a8cbf19be1ecc94c8cdaa95f52c46678b5500a601dc5cc807d191e015403f94b3261652bc66b54b387de44ec65f54b180a60d1403b834f00fa0aac101807f295e525c63b54af80a601dca56cc4f0c0a04b46ad4d4f883210546bc86051a9d52ae3028cc6a94f0124a534b1da5be2c72a54cd532501529e2c08281043948d688892350832355aa52d0f52947048c0294d41862a3502a50c00b007e014aa4fc06b198e48d45cc549d80a601ac03886e2a9371a0418054998056494c04b800980121b5aa4ac04b234d524e1a7833d037e071406480cd00920a12a47c129291b00fc047518b838607140fd807d004d14fe2ba803d0307462c8b7400983e61b943e1822501ca14fc0c18008a907105461e4cd380ee334aa3fcb05291a3422a38ccc71aae47ec64e546f86d21a7aa28d0bb07114d6e09980faa67b333c1f18cc2a60f0fbc1fb8d0ca5eb297c0718a0ea5bf48d4888523780fa4c1a91ac4172247105469c51118a0613e427884ff174a44fc2098ba09abf134c0be8c0c9ab7180c101833d068a356c4be8c5f072e1ad44ba4d5b8c0613e4278853499df07044ae8503069e13e41a284f109fe0ac44b880e317322e9489f9497082601f45d04c8da2222db263fd34325be0b02635c0e314112ec614a8a4e90930a5c91b91fa84371d243da420380a630bc5a48105021e2e340358b0080a7080c10d833d069e014c4248043050618145928bb1185e0d145a48c5318fe0ac415691290482359c6354c7f808630941398c7f171a041414c8d5e98d7312c5a48c252672314a5c1cc6b17060f541f58d2c98d7340c68883df1a192e0e6ad8d309093086c101860f169207140e18b83004e0e9c10d805304062c945d88c2f067a0d1467786050c22212411e82390726448c5798b1904e631ec6358c8d07aa0e0c48951238dba231a6a9cc8308322e42424c34f037e0d141568c7f292e212405a947e99df2d240e281c31706009c1d3821b00a6080c5928bb1185e0d3c19e834504d20a0c11c8d5319de340c30282ad1a3231fc95b4d538c0a0e9c698834f068a0ab46bc8c7f08322eb2677c3a7069e0d1430282ad18fe525c47483d519322e8469c924b0e322dca5c1c21b00a6080c5928c2f069e0cf40df834503f207ec14186050c1e18441568c7f292e51fc472884515e602d45b68b7717060f541f586a316c22da41e68b7e9763354c1018053185e0d3c19e8cef03f20a0c4478af3224609cc5d881fb16a20d14a318b3d052a224a891c55303f244b491a88a099df0cf41a780532246010c1418d5319de30bc97a8b49187209cc9a187110e6629549ad92692252314c5b98b8ca5eb010c6125123838a070c8918026a46b0f546395123874e33bc4518d67a6b630e26adc3d31acd354e6258cef9aa6080e10d9123246a080c3008d4e8407080c89185ab2426014c10181fb1ab648d4684856716ca30bc1a781c3067a071411e823905064bd47a792ff22721f3c6778027074e34a43f3c3d50fcd33be7a78cef067a06fc1a5804101122f7c17e82d713ae02bc4c0523580a6080c0fd8d5b185e0d3c0e1833d037e0d2c0e28b4902264cf4120823d04720a0ca2883a7004e010404482fd179648d41f38af317ae25340a78980a8a348d49ae84031a0631bc2c892c9a5924d0a9aec3db07ce340a99ed35d0406448c2f9805303f6356c11194511a06105499e545188062d229aec20328e2448a91ac4031a21448e6208053040607ec6ad9123291e100c91a8d02a6a715242ab85f0a6672db41398c7aa5eb2d941398f4e95e72bcc5ae5207988230f4889c41318a535b60aa9450995305445e346dd98be0e0c619420384062cb410186dd26ae30f258cc50309f213c427f8b6104e64a02101cc4100a630bc10d8ca904062c64592c57f008a0eea45bcbad052a3292398cc63052a2e42101cc2f19520d141a782ab0dba0cf439882830406154c45b8273225a31ca101cc41185e32a40898345069e0aac36e8053038607141018b25004d357e4bf8089149d356e0e181c5074a01140134ca9868a0d3c15586dd1882014c6178b6116a22cf40868295164a2cc690e912c964b2c942128990964b02242128a5e8dbb1b7462084151719205620a8b908dbb205419e834f0e620a0c6208053185e086c5928b2d25ea2cc436e4bcb92aa02d44c24b35929602d44b74b31838607140228027166223241398c2496630cf41a583db07b2502c63d8d6708ee11e41398d7d17ca0c1416e88bc965b0d3c1a28b34964b0f045a88b4d164a2db4300948e964b167403481c503820f6c9ae87cd0f86481c1124815867a1cc46208c2f043613e41a284f1074a20545ae8b51169a0f44034859d007a104c5bb86010c062db493c87cf0f9a44e43e187af044a0adc21383970a6a24a240ac815067a0d3c3988283074a004c6208053185e524c2018af384e631ba40ac3a518822bcc40a4b199632100c64a4b19852a100c5ce4af3880610545ce4815882a2cf2398cc41169207140e191450dbb100c61c4203874e30f2029c34f068a07140e08bcb2666080c69494991aae014c15680ff08322e92029cbcb04062c749998d2900ba2cb46178ca916ca014c592834f03860cf40e281fb0dba0a0c7a78815047e33bc6b68731004e0e9468483d715e51cc602e8731009e0f5c68448159e9e) (q (ReplayFast.packedGroup 6 0x1b64042805d00b2479c6034afd9b0e442c45b8bdb034a4a5c3b08ceb1a7a19e469648b7836e01742c880850dae47b43b587d3167a0f1245acc4f037e0714661805d116a1e3404286d923da44e43e988b7019e52248ec48b7989e09a414087af18cd1e360df81c50f1922d602e81bf038a040445a8029019122d608081bf038a03240808591014a06dc0df804b009232fc63380cd04d21ebc38687150ed61d9c1e28429265506160728185020222d46618cd700ba469c0148591014a06dc0df804b009232fc6338413019a09a43d7870d0e2a1dac3b388b6916b040428184f909e213fc0848115116a2bf489f91a71613002c87a4afd8b2206fc57e91a7019a00a4025804904d231bc2b492d895fb164402e80a5036e00c492387cf0f9a442c3b588b7a6560f1245ac1bf1a72469ca4a80cd00520124681826918e6491c89e87ae830b03940e181c1030a07ec57e88b51a72163445b92470fa647b4042805500b2063460348b7989e070c0e28d03074a012c01388b700aa4cea45acc4f037e071402e8591010a1b6436b91ed221644e43b587d3078a2c245a288b50f5e2d3613480ce967b164459e4b458b2202940db804b1a322cf62b3930326452c2662784190826491c6588b09009601246c34b09837e071443680c9019e04941408f4e95fb07ec62781c3037e07140148031005e22d445b841910da01d401383a50dca361a45bc503037e13e427884ff038a1b9494048b5837e07143728c8290db06fc0e286e517211e36014878c8937049487a418581ca0d3c1a282ad030a330c66b841909362e623c6c02f18ce1b9614080ce89370704436812501f506160c280e518a6016c0df81c523f6212438f826923da021401480ce830b039462781bf038a32646588c630502012406740e5989e014c101800b00aa22dc0728075030a1b9424d8b51005602148f687d3230a2ee224dc05301ca01d40c28c4f116e1b9445a8073093600ac5aa8b61168a2bf45bb8afb061615945ac866116f5126e2c9805300aa002c1018c4f010a1b5c8f687c30fa649ec24d8297230a49e465f449b80a601542c98203010a1b5c3b5834f068a01d4156807301a601fc0db81c11a72305c1e2849b01f604cc211878c916b014c02a8203199e2db46528d7900564cb2372c05300162c243728c031a611b961f186e4830b313c2ea805301ca01cc03a88b700aa002c1018605167a2d340c288b5051e300c101805300aa22dc072807500e606145bf8b6d16a22bf42c8927b0c4a1f0c5bd87cd25312dfe0298055040600ac04286d70f86014c072807500aa312c93d8c28969b014c0728075116e006400d820300fe313c0df855f0b0217bc584824f191a273405a8a54967b169c59e8c991a82301a59ecafd00562cf46528c11062a360259ec3e326812bf65a28b51062a2dfa45ac0e5189e181403f81c126b506166988b611a5200ac1fa934081cb22dc07281851a622e845b086e5253a494a40ad0cd12ee089c4c846e587de44ec6814185830a313c372802b167a106420a8b770c0a2d92372c05307c6015410193408d8716743de4185975a353c62740e5916e014c02a8203189e0d3c1a281c1233222d458480850db21b5c89c876b15fa0e8440a828f055601e411380e5199e31ec5b68bad182207c49b38273012e1b0c29d8a09030a0f12072c20300a6015445a80850dae1b943b58591078a2f945c88b4d17f2025c0c380e497cb080c6584afd9a62330c58c87af18e5205657e820317ca20546588d52902b313c3028cb1102a3d3a5f2c05300fe093c11580790406015445a8c4f116e2c2404286d70ed61b6489c8019199e31ec5b68bad18224dc49b384190f6234442b98d791b024a7c6be4b0980a6002c99e8c031a622d841fa8d290c0a2c2257ed199116e014c0058c4f03822bf45da8be518062c645d08c6b149d300e1f183d7230a34425f2c203116e2bf428184f900fe13c427f8c7729522ed48cc805300aa080c0e08c8d26be09cc6358bac976b51e46614afd80fe52b2579c605189d22de101805300fe313c03e8077116e093c579812d1ab633ba579c07f00a601f445b824f068a01dc1a782ab00aa002c6278605230a2bcc6528c63191e2d4457e8c9495e7014c02a8af319ae35e46418b771a322bf61f7935e95e722d48cc805300aa080c5da871f23da021457e829d149e2eec57983ef26652eee66783ef197d2ed62cc91fb044a2ea614e8b98916f014c03b807d00f6015403f8c4f295e094c45b860522762ea466b8cbf191e2e646678b5507de4c2a5d4cba917762ed45d68b95251e2e725ddccdf0dae47b43e187d317721efc98a8d7897733294656924719292ea689d8bb907de300c5d4819917ad2bf65d683ef173922de03f805300fa52bc129834500ee0d3c155807b0016080c0968cdb116e01fc6278bb907ea2c141fb8c0b2816352c23c8afc977330445d4819917c922de03b807b00fa01545dc8b6d18222eb465288b729312ee603e80771772525c4c84009974a302c5b28c9d19be00ac04b829500112ee600c8c4f0baa160400d85a90abe01dc03d807d00aa4c345ca8b89167a164c015808523da1f4c18a85bb177615943128bb8a61b01f466f86d70f86492c6144cdfa4a62d2266dc05300ee01f403d8019189e323c5cc8ccf16aa2ffc663859300560fd4986925319ae) (ReplayFast.packedGroup 6 0xd1404383970d021b7452e40e5989e18041a2860f00120d3c1018b0100d601bc155949d292e463c4c88503084a355a004cc4f01ca0614004812d0c1e461424d4503838203ec96f9111083234a20dbc101234e080a096c3a7030a462c0968053189e039403d8009230a06dc64a8bfd07da32843348681196a0c3c64841b781ca30bc00483a7030a462c096805300f601dc6278345069e0aac30091850b46525c27c84ff036e140c33584c1078d140e28183ed19cd140e606830b19e506de101807f067a0d1433d8681072604ac36e898e825b03949888c4f01ca18040048c4f24ce1efc68f8c4107d2105c5ce4009989e039430781b7187a0024617818501ca313c1d3918b2432140c09690f5020221b461c81c5037e00c404286db0e66334c14780cf04d20b02096c3a7030a462c096805b00ae2e52096c3a7030a462c61781c50386140c01381f90012039462792190c0204b2281c00901ca313c90c83a7030a462c61781bf038a015403b86010dca04b640a812d037e07146418d19169a14fa096c1bf038a2d344248c630a7e3252004c185185e06dc0298203025a015400d8d29231601ec03b8008825b014c00d8203185e061462780e500fe0d3c1a28503231601dc155812d13221804a4b450380a6015410181b7185e03946278b610056021436b87c30c02015469c91fb193201d496f41b7830a313c0db802f006206fc0e2918516421b9463741b780ba061462781bf038a1e342e081b7230a469c09280cf020209a41408d530a7e1c3a0dbc5c10f1a0f04617818501ca140c91a8c4f0e6207ec05281c3038a070403a91a5004e04041d2911300ba021436b876b0db2442c0db8d571a123d3c2cb857526460f12398c23b294d140e02e834f068a0704156850301f6040404286d70f861cc2281c3c122224b7c2818c9c902b045445a47bd8036467a3c6c05d0406021436b87c300a630bc072807f189e18043df878d0782080c02981c1025a1ef440a91108f7f313c30780e48f7b0f045a0949726d11e3603a873198a647ec614470fa56e34620c2cc4f01ca06142e0860f240d17060728601189d140e02d82230212021436b87c323f6448ca38449b89360f5c1f48d288937340c1ee8d08853705540a88950830b002c89b80e580fe313c072818524ce2eec62583e307de2c149838d030536002c0238bd70332351a14dc3a7189e06fc0e2918b234e033c64a812504d20a042c98b9d18de1ef401790c70f5d061662580e500fe313c0c283a7053600a4018802f005a462c933870e853717040c280e5189e126c14d850315e6313c1d3918b00961814684450381ca061424d83a70a06462c025804715f9140e07281850b82126c14d8c4f24ce32543c6805b197e2e740848085197e525c5a2429b989e02940db81bf038a002c02a807d00ee033c8d38281020246146378085192a0a6c5ce449b8b8206140728c4f037e07141d685030936002c02a80770f7e18148d380cf020209a414080850a7e319c3988b448f7f331c3df8c9c8937140c2e08c4f09362bce3028c9d00b62d542c98af329161efe5d28109290e1efa5aad4ab189d126e2818567075a17040c283a701ca01fc1a78345055a126c6478cd700b62d54024824f22522ea452f4b55838606fc0e291a7004e033c08081f904d214fc633449b8f1a525c24d8057168a2d460848084968b1b5c8f687c30fa649ec5dc449b972a126c45bc05b0fad1e3603f80d321ea126c08081250b1a327402d947e8a0717040c283a701ca01f48c580470f1a040461781090a0643d45c34503967a0e9c8c5804900fa159c084849b0a0616343e7927d227222da59ec07d24d122d60848ba48f1b03940c283a72316012402385670b82313c59e878d17be491c3028bec8f1b06141d3918b01ca011c0248567167a01f42e0807f037e1e3436c9139116a362c5798f4f0f5e09a49a648b580fa0d3c1a288b5056249ba45ac0d30a051e361d3918b008e01242b38b3d0b6201f40428057034e4a946c58503a48e126e28184f909e213fc89f849b1aad170607285c10f1a002c0258047009222d457e85670b7e2cf600581c10f9e1f4c885913923da0ed40428059116e479c5e048b7916e34d257ec1c128f522de0aa8208916b07040808115021646945cc478d830a0e9c8c585c101ca06fc0e280cf234e09a4080878d0f5e1c548f6808510db016c614478da34e040462781c5037e033c14083a72316319c631805b010a1b5c3e187bf10da49ea2e0c185074e039462781bf038a00a4017878d2316045406782690502318c2e087e110db21b41478cd28e1f31bc5eb8581294e0a0411082f304a506160728c4f030a22d43878029006200bc0df81c5019e0a049338c6e8e1f06fc0e28afd0e1e0404064470f916e2bf4387805d010a1b6489c8c4f037e0714067826905021ebc3028f4e8e1f313c0df81c51a52469c09280cf174209a4140805718e6021438787ae916f2bf408a88b70db2306a45bc115014a313c28181bf09f213c427f81c5221644e459e8c39019e09a414087af116e4a0259ed267189d2bf657e8049008e002c13480c1167a44e43d78c24967b2cf40e181c10db21db40428109187a16441e2848f21ea063c5c3819917112cf60e281c100ba016c02b8c9917420aa407a4afd8092011c02580a5037e0704066810115fa))) (q (ReplayFast.packedGroup 6 0x51840f54d8b86e20d2417582829b0f0d2419d834f1a6936061a4833b05fd35f607880269af306047874d6d859618c26b3c8d511b2157a6afc6f30eb9356e319869c9aaf097c1b890f105624bbc14281fb013201d4a49820b042a484c86985511aa70b240134d4f8c8e1a126a5c37121a6439c165855e9a831c0c6a089fa9a8f50b48b14729857209ee12c83670bd602c413d87290ea632726a0c6f728a934f611380f3055d34e615e8a5a8da71b4c3ae4d2d855a34b41584d2983ae34a40ec4d35a1ce4acc1aa4af381b62bca698c2bb057a2a1a696c075242534a602380ca9a3f07640eb8047237d346652d8d11857a3232686c32b14e53426105824e9a0745948e090de822304447284cf38132437a677c2cb06a933ae06c81e298c7318c1824ce786aa439c131855e99bf1e344e94217842e0a1a66dd45103c1335e13080f899a707ac860807301f1333e3e791390409332e15d8a64998f18ac2af4cc380de08b265fc2e506a932d60b281da995b0aec8a44ca581ba10a408f4b778a162dda650c0b1193b10a4207427b8bd609ea64cc6d50711325606d81e299231bdc647c757071532361ae916119071fd436a838a98f7098c2ef4c778e16139a5cac373172931ce1b8820b116a0c12637c3231ed531ae109825498cf097c8574c6386920a2a625c6350f8909ee058827a988f150c32d4c2f84260932614cc110c2930961b981d698370dc410b8c1784be0a12608c5fb0bfa157a314c3d50c5114fe1fb853e981b164c9004c0b837e4b72603c35d28d5300e2ba92e497ff16449814bfd87ce460a5fcc583076d2cc62858b3097db1594a404be586c635b25efc427081d2f6e1b093c897af0dc49f44bc1807a4b6a5ddc0612411110e1d184428e470e8c3914139837a04e212ec1f504b92ee61b29472976b0da40e64bad80e2523a5d4c06926d12e9603d949097430fb4906403b80764a5a5cec367284d2e661ba9382972b142c9df4b91874e47723d8c0670f611eae1bc90da8dbb07043d542ed8b021b7209ec2ed02792e2602892ce970f091c9b74b8380a2475a5bfd0b90fee1a9c851864d02ea13025bdd13b24ce0a0a5bbc1d703b2026488c4b6582c6076a5b0c3690dee42f486893e324e52d660a88b5586d243425a6c359057a0e125a2d0b90fee428c18786a696831acc28d4b3182ca2cb632484869643097c1ba8283050a031405e8027163b089c126824b0c0201ac1574b19961a157c34782cb21a52c461648896961b08a42fe90f08e63173c3984b0596d62da42824afd86860cdc1424af383c64dcc08f48e582fa428a471c51b11bf454c35348b586920ce41058284912f0ab4158809927b521b61b893c505fd20561b8832b04164f149f447bf815e27d23c6c0af03991cc6061837504160cac86f82550692021c04482fd02b6468a387c20b04a91b962fc8ab68dbb012414082208c5316442b391d900621f3c3e6910b0ed60ed42668170827b04f431445c180b649ea29fc56721f24832281d10b2272498a27fc06f048248ea24dc03d0aea0ed21a5c06d228d065e92d8224825b01cc0cb40e58ace0fac3eb400980122c0409680e5036f01aca5140e5989e03940db834b00e22c941a2434ba942014c90e849b24ce44b41a58d2d1a520f94681434b869634341ec8d0886970f4c1e88d4a868b30e462383d3187906de09694a101ca070c0e281b700a6126c5c68c41068a009c1d39482868b30bc5c6834503f6518c4728295185106de1a784f9068a13fc0e0807100de01b404382ab097e297c948853f17fd04b60728c4f09f213fc0db8053040601c403684bf025a0d2c6618bff1996140c24a89aa869703940db805304060d14037834f00d60aac1a5812d00e213e427f806d097e313c0e0850325a614fe5fe82951711140e5928b82869701c427c84ff00da12fc0e089911326357c4b0412d836e014c03884f909fe039403684bf068a01bc1a7806b0556080c6278601025a525c1a5824712e104b6038812c8697014c038806b068a01bc1a782ab0406525c281899113260f0c58c41b7a942469a09ac575007a1702072c53f01ca01c4a508b3081cb002458080e5026a30f46208415294a2e3209ac0e529421b74627834f067a0d141a581c100de01ac15581b7026a32646948ba124960a54086871d0dca1ccc9ae82c10afe47c48ba926704d22c6423c821d0442090c180413580d62e3436e80e5036e0d14037834f00d60aac0368055294206fc0e281c1026a4bd437280870192080a09ac3a1189e0f541ed8d09193a302c2bf917524ce07cc925847916ca1c6c09a8bde8dcb4bd404386e3a19a26420dbc06b0dc50396a5080e5189e0d3c1a28b25093606dc029806f00d60aac38786e5185d1c3e0358b8c8dcb01bc6b38c2925d60a5404389908dbb039462545c1a52e0b74970453f80122c02281c203069e0cf44bf8971048e0a0a24dc129234d061601e857522dd04b66618cd700d651da072c5c3189e1804306860f001203940298185025a469c01f8b10830b2cb45da8b2d069e0d14156805303860cf40e28b11292e00fc1cb818504921b7446f88e3004d06160e181c51126225c013412d9622014c1a7834502460904158823081cb313c300860f0c1a002400580e5234e04b40378075163904b6096949f161904b61a78345055a2c440359497067a) (q (ReplayFast.packedGroup 6 0x2a64a52835d297b1ac4a5dd2910d5146268c4855f1a6a249415e8323197952e63588928a96f1ac449252f583fa07ec156421d85fa4bd410e54b580d64692a59c229055d52c632a86aaa3131a448c454af8fee50740dd90b90fee078ca3580d30e92095c15854ad8846185a96dc23300f20aaa323c5cf0c66191c32192db0d4152ae2f9945ca8d71a9c18990a299df1a3c677513f808e01241814233856208cc155427b8d3609eca35832b227d4c0e00580f8a27f040489f9302a953140c3e7546ba8d60c9c69852a586e6058495254a586462a62a51d0ab2939528618781aea93b0d641c554998e0a1c9e37881b084f709eca4e87272931527e32a93af099a10fc0c09410a92f19242859496a933527434d827b0d5a1ae469894991531527634d827b0d7234c46378ab4a5eb0bf42c2830084f74bd434d80951a624ccc13d5499a65a452213dc69b012a34c413d8a98a9070dcc0b083030092074a97ac69b012a34c497a8ab49a6334c4a418ab4a92f0594a3c54918be6186aa45c7050de206b2a44c8010d55521e126825500de447a3a9c753081d520e15d82b9153151fe358838aa8f701cc0c6547989be42faa3bd0cf24e51c9e3568726a1630de48585153a2a65152a39c5cf0c3951c627e84ef090951ae53282b914b5459605e9165004d0476214811ca8c743841c4411d81ba0472a16c5e11939509ea1389faa7034e040da542782a22b729f5c35b278b05448684ccb999629ca172c37105ca4f129f4c15128954efe1b8821521a94d061b88215268149d6009802502d534361bc83949643144c0c581ee963302bc0e4469b8d360cac93a469b963234341bb869b06f62904492892906860d041b8927504160bf414180a503c21c0c37b8bb513f6056c590521986d21e326e3d3bf0e09343634d94151a1a0dc458c834124ea082c17e834321be011c1428bd70c66371c34d9415156a2494494921913f6056c05e802700ea01bc12a860101ba17e475852758d3650545394dc78d365054686869b282a46a45394d6d8896195c3218d6c99af19540c08dc6963349d434d89251252335c58c8a72a7c73da41868f8c9633097c1b8820b050a17840048b18a7b70f547055275865249d290ec369243949d693a8cd6a77f1bc40d94cd78d364efc539832b19ad4f2685c81e0a78b09f41aa53bf8652335a9cbc0c905054e0e0f5807321814da61b88161018a074a99dc08b291a01040e952e58fd23de63fb93ae9eb33d64750829d1ef1470e036818c9a0717142af4cf386920a0a66bc69b26d2082c9c1837107222ad49378cd704aa169488f807500f2079c52080d91b463a84753810f1c724c9475283d715b1335e1b8839126d2082c9c18ab5124a24a4080806f19ae290468180d902f63a64972818c99af33cc0f391c319ae437a679d33b04160dc4972935b0a2633cc860533b84160dc4020803f267533cea3091a319e54e0e8d49368a6df00fc046536986e20e44539525ba3ce4b320c3d3af030e496a9afc369272e434290cc3690bc24864350535d81062b629adc06d03254d363568396a68300fc141529784be0aac87880d30be6356e6ad81e28ddf1e4c37751b7801e064a8b5c3790721434e03792129633306c2f68b18846b01bc11a47ed80de1fb26add0b70d51337e1bd90d2983717bc60d469ba52e097c66f81010d36082c86f80c50656173c8b5469ba52e0c8c358835d07121d543ab875921721fdc85e86f1283a22c4459825f02024ebc0f08a7d142a0dec15882ad1a5a12342a785430b8619646ad8a792382020c33f869a9ab7097c1b891b7268208546be469b9ab622c434484c9036a024c0a38b130d354d069f58284a1ab0314141414b899a435209cc179029604e299ec17b06314a5e94b820b19be0dc4080832b0b9e46a412a806f011a0314020933ba1be0d2417e533386ba4cca65ac50b19694cce358838b265b1d54995c7f727994c56202869ea61b194432986c124054a5e665832306ba0e143aa87f70d624f34532513f810629e266fd13f04be337c1b8835d0d624c2c142820b252e0c8c99f530b86ba178434f87f50daa4c1e1918388a27f337c15d83230d620d741c487570dee44fa981c0931b99337e66f92f58d623df2975c18b03d1337e637832b0d5a45243ab86f706ba337a8cdd19b0c7d4b96164813b05f94b861a48304a5bf0d7434e52dd84460aba96dc5e118514b4e1058286a59f191c1098302a56f32443c652b3a41e1e32952c21105f94a7e1a1828aa52f0d7469c921d13a54a4664c8802a51f173c30d527b8eaa498e85c8c9496230d04588525ba16e428a929c35d0f1948ee2e78614a24f07fc6a94d578d52449c0f1469b8d3622cc34f8c110bc2355a91ad0ef1769487685e86f7176a1a7c05285e125dd48663f990a70f194836348826306a948262f986168da71b4c08f52078fd21fd45a28c98a3e301ac047469b86e2082c34d51dd992243428ebc42d078610728e0c43b0c3521b610585e10c6621b234dc2fd060622d431985e10d3546a62e7820b0499467e85e869ea333070c16490d2a31f0da48a990d09afb03cc6be518ba2c2460e9c58ca0a2cb0934037825496230d245885153a1de49ca89fc78d13d544a610a91a899a7430404c8cd2846301e4118512382b605840135113a176078a650c5eb1941444621f84e6a19b) (ReplayFast.packedGroup 6 0x4db62c0936ca8eb150ca3a554785e6551aab0c647021204346ea546da8da17c2aafc97714be0aec5374ce786e2339aaaec893056e223aaadc1fb049555660678132a0e341c484483e31c31555e00880ceaaab15fc1db5553821204146cc555180e254ba380c7012145191e75086471ee1515ea2b90a2997f010c8f842ef85de32fa810c3710096013c6314fe59fca4082aa4d5491cb2043c6ea5549822604546cc41119ee204446e64c838862511a52ecc8314b9551e89d82f50911354e1b981bf21ce354c1aa4f6585320a547b255418f2e1472810ca1b144e0ae44b24a5d94ba55245294ffd85320a547fe4c83aa8e550214ec29d204128361ae8c8325bd282e4ae8a0d0576282a7f2cfe5142e0aec4af4fe5856e0af44b04e759cea09e47f2554f8a3a1c040f1554d813200fc065554b8056043c8e65549857225d2aa0d54112e1551e15e82bb149d551626b89a8aa87136c041843707f11b4e369838ca573005495c42b38bd60d9c1595541856e25baa9fc50b173134663208d18aa7b0a2402693eea9ef0da437b90bd176a1a7c05294f6aa7705f4a4c88e496ff11145bf5539858a54425e0c3d5178104b628581d881eb03d4096553781ea51eaa9aca6d063e29ca967c32b259d435610690d4aa67142c24241039ca237340818ea0a60700349815531801a002c07b552f8086022a07ac01d002e03d2663d0d9198e1412a86c0dd2a1954b62be864a8ebf1d7c9d750cd8a264332a62c5f9236952fe0bd94be835b06b4a6281dea84f0db41bb942696cb142c1ba80c516c9539e0a794e6aa57144c8fb552982f6522ea4590a29feb0a747fa552785da0952a92c35d0d3d548e02591bea1e743cca8555218c9a1a0aa8fc657089612f2a8ec6570cb25062a8dc1af26dd54661488316aa2f137c32547eb8b5a1faaa8ac1552895544e38287432679544612c835f0d7d543e1b792aea67b0b14190933caa1b17e4184550b86c61a82a84c5430b02521a257c54f095d541e381873b05c5541619082e2aa07003400e816ea5674acc64a5501841e0a1a681c5cb1a0553fe2e78252a9fb053c0b48ed6a9f7007c00c80f4a9f30c8418c54f78bc20a1a87dd0fb17b51bf65ed82c50df944fe1b0814f227e2f6aa7ac04702d147061b091a121f64702317c62f089a0b3a16fc14705bd0b8616282e0a9e7181414354f1889e18c28dad4b10caa06048da5465858a5192146c68b051a1a32a77c485090e19141dd4c9999321aa2a32c31f28c953b634782cd06a953ae00e800f0191355e85c87f71aad4fee31e815527f553a61bb94dca56f0d6c95b54e782aa2812a72c1551dd9538e8d090ef282532661b48c98a9c30c94a318bda99331fec40192d51931537e0fc81fb04990c26214841e853f0c2414f54dd86da46b2a6dc18102ad53661bc94d786da0e5aa1bc3150d4d1bb6a1b86eca9ab168c2af54cd8d5a46e2a65c5f30bc21852a5fc74121720c5c0ef822301a60aaa393c7270df14b561b492d482af19548da93ae829b05340ab86c8a1af1a4c86b54ab8c661a12a1dc2830b0250eaa52c25f21ca01261428049290715ec10f44478c82111aa1dc043043d509e12f91830ff61c0c6ab535d829e4d7a96ac6f7217a434416d9272a3830564a1d51b7828e51e28d0c36102b243428c4c1592849460e1b486f7217a2ed4876869ea2a7014496a513f8df21cf416f4d41802e05a268cc6450abd31be00f8011019130be1d583a509051b2e02680d08d3712ac7b9464782163732164c1af236e032a152c00b02d50876068821c84f70ac41568075234906be00a800b019500a60d7869b00520cac3588d18835f00a41958a73065200a68d0864704f61a6ca6a8029035e462c1b9837b03821ab4a5c86b10b9e1b2c2fe8c6f054a0b241548cef185e4622637c37306f643040f384e90a26075c1a5815b04a6089c0c946cb8b9e04048e041afa34209eca6a869b0c8e00a436591a118de173c0d74c6fa34209ec323837b0d3604047b582bd13f602b4a2a91531ca61bd4319913f0fee031c8e994ab0d5106be19189fb28aa454c37a86f90c661fdc37893af0d4e2b7c326830f0d12132426f935d284e06ba365c69b04f6191c8d094d5005246843588b4d13f500a61bd88d911ae234c46a8a99294a5334a5f835d071217d42fb87550b9e1fdc7c393af0d4e2a8c3288513218207ac0789461005208447a487af0ad21b2a5a6d4550df61dfc65042c9924a24a416491831afa18cca4146478c8e0c74637869b0656532c6a08b4d148249ee3588c8c969b0c74539927b1699350634d8a9914460d7493d838498df0ca4323440d881a4e2c8b046478d3646843238a2318de2902323c69b234253546a094d70c8e1a6ca6b81e10e062c4685e91608c8f0d9ca5b94b902f6173c356827b0d62078438187050e1242f437888010c8e1a14346864d09921aac2f98b11028e4d740d74b11a9060dcc0e98b1106013506a6b94d929b63dac15e8d4103c1536e5a286f528aa0c8c4fd4c6f857a31baa6cc1e10d623502a6bca99294a53341ae8cdaa17742ec0f054d58d364684a658f6b29a70c8c53951a184f60dac8d054d18242105c08b54cf89a62b7a9eec63327b953363588a98a99734e453954c9830205ec52654c78be6034c15754c58de21c12a61c6b12315460e54c91831739530603c82aea97f))))) (q (q (q (ReplayFast.packedGroup 6 0x164c71f4e3b8b220f541ef8e551c7639bc71fc7d5249538f671f83d507be38f47208e3b808a138c1dc4b71887203342118b710ad238ec2c98b690b76390c3e782752272399a71dc5691ce239b413a85912286399a5b8cb711ce2390c7348b692276159c7424b718ac62dc47368e3f16d301845b44b719c72158c0318e4f16d30a540cb4b5da4d610e40668e510c0a182c9b18b6916ba38ec7268591019a108c2b485bb0f9e1f3488591390ed6399c13a8b711c86018c1e28e79007a4c8a73cc06f1cef0ae47424e6793b608148b7818506c200e49cf840a9c772da47478e8d1c7e399413a85bf130a29543e880dd047a1ccc73c8383057d2d7672b83d516b92db613a8e6696d301bc0218239011d2d765ae80451ca92d76037808c8573011404641cf887203347288e3b087203343048605084617cc5ae805d16d22db42c881cf0212397c15c8e4e839f164402e807f019a26144aa897706ca093c89d922108163a143c191cd0dfe00b40e742b98ac630340cb87cd05721dac74b919c96db10e43048b6b819a39725b4c3e31cb92d7621c80cd0c1239dc72b85a924d20f1c00a800b0a1e456c5ae8b6f16da12a474883ed2b723a0a254c52709512d761f783f716d2149c26e83b916be2d742544b698a1e3a045b58b692b730ee41dd847f2913160c85f4e77887203342118e77130a25542f5840f0f061bfc5dc4e778212395c9ab8e389c7710e406691f91cae10e40668e510872182c3028609019a39741f18591084617cc73b81091c76397c2b185bb0f9a1dac0b88e97057a0ae471c82a921962aba71dce5f02120f8c2c885f30ac616ec3e6876b02e23a5c71d823708ea38e274bc9db061206e43c386f70ef61d2c58c840b087e49f271dc27526c638ea73bc3e3196225dc4c28e77046e17ac7344e7787c601fc12a913b2196268474b91cd00623a1c1c18e769d2f3a5c1c18e7aa62f1acc35350238d720ca4953501986de074a808c59f0b56093a0cbc593032d3fde8b185f90e1252227f8c6b31fdb2d041cc83889fd30db48c14f4381b610bcaa741738eae1d7437b90bd0f2e05cc9394f378a220de40f54f0b82f6078419094989e1300c42b683b49bcf01b4917465f8b9e197a25cc4b9279d14f629e863e8cbf198c33495bd1e6e197c02780451bce38ac0d48dba9bcf06ac0d28f088cbf3cdc00585a10cd2198c32f912d1b933fc483d905307ca420232fcf371b9200fc3078043050e197c3358041060619a4244800b2b7a198c6f38fe91e863fb416b82d91e153fb65358a5104ea3fb27a1d02320320f4c8084de78b4244b26e4c5a11e6e002c33486632b8e37248968de69e6f172433186692b724a2cade95c91b92379c24683cf1e863fdc1858f369e870fb47a14de7a0a60fb48404dc98cc6385c98b86631bce56f41e7830b1b9157261dd95c7ab8e38ac1eb9064ab8f0f4c1f08e08ab7319a4331928b2b8e3f14846c3d31f3d1c66034829723f61c6415f4ff19fe241941e8908c9fe30f041ec95b89fd33fa47f855c78b42198c1e58faeab8b227418f8898ab8701ac046524580564912ae0c02f010956fe02d8084a33b16748ce55bd8cc619ac7c655bba0620f4c81555b9a0be0f4c83d4fff84ea08127a1cf4306163ffa850c507090504b61b7812ca13713cc2974fed9fda4282152c01705493fb684d845b20dd38a67138e2b0d2638a27f4cfed07a63fa2adbd44b24ae1462866c379219956d60bd9456ab6714240ed50bf8a0e137485f4c6386e2082c631520f96aa483c85155b197b6483c47254db858a536aad7d113071956b61ae851d0f6a1edc3e087f7217a1b54353869d07121934319831d0d1156ae18f8386ab47168c1e354f181c64f4aa0dd4130c7a506a8d4c32b235134361b78d0ca64f0b34a78434f869e00242f0833d05114aee03992baa2bf00f49934897a5ea225a2e3c5c722bd53b626d84d715a945561ad95a29ffb070ca764c839906231a7f9d1550a353b2e6ff83e71c493aee17f8eb789020bf214ec29d1d6e3b2c14b8eba853b3ff414e8ff2ab530d9c34e55a786ca0732ad2d20722c1467e8b089d8927b0d748cf44cf899e135449e55a3a8c6073285ad0ef22c12d865b08bb5069242d2ad0c7b70a39567e2408d80ab3b005400580c68e031c0428e559b8b62157aaa9c6f50dee42e43db81e3021a1472081c1032aa6368c0878e38aac3136c26889aaaa8b136caa246478c8e55846d181151d5156666f983d51be9565e81683d72069408681083b8ab034124ac0559586b60e6aac0cdff2b023892ac9c07b03d1237e46f851cab2302c4159558f803a003c065558d8c92122a09fc13f02d5560e0fc9582a2530dc414291290511562e89d8488813b02741aa4cb586e632d2ac4c083036541561f79054ab0f448c0eb472f852e1cbaac2c35b03994126824906107ae41f2ac1c1fd050956061ea8e0ca0930f8c1f79048a8ff0d74a3f557f8b0217c2abec4d7134555ee2f08008aaf345844af5577a2760edc8ae858306051cbe2cc872eaaeb55241dc51b38af20ef218dd1b3063555ce26b84d115b540860289020aae3223c15e889caa930dcc0b0804b03a50446aa48110aadf0dcc893830105fe07e4891556d86ba0e22ab5cdd51f663e846588f4eaab707e4aad5569815e26daab3c5e10c2d55961dd80110abd558e50d8bb91379) (ReplayFast.packedGroup 6 0x1f343e9876b23da05c40428429186a16cc11b823b18622bae0cf810f02122bac2b286330f1e1d3c3a586cf0ef21ed43c3814b081e1464184864d0c3e174434286c10d6e00a431e89068f9315941f192408ba7013499b45b3985633dc58185b30f861f3438d910b2b8e360c5c1913b0ba61a3c17a85850c96114c3e48e6d8ace0fbc90847c99a1e0fdc3e44b83a276360c33c85b30f861f34ae385d38b262dc42dc45b380b6571c6c185b307de0f8c19585d28ea7332492591fb0ea5174e5c185d319812e0e8fd85d31a0a572c68d45d38ba62e0a3a9cd591a564d5c5d345d380a20d4419f95c88b67571c6c185b30ba61d4c3e445d3806245122d9d5c70b66461c3a985d318ad1d4e02d95c70b6630c43e991ed248a1f343b591fb249617041478d1b173e2d7c04c8753062a30140398c4b1a0a467490d848f0202451c042802d17b1312e3488e708ea7346c3488e6d1a41174eae385b3230e1f3c8858b710b2607cc1cf92111896571c2d98c31230e1f4c8f680312b7e045402d92450b820a448fd85e30ea6174a8c3cb710e4945162b3868f05ea16143258453076a43dc39245b39862016cae385931b0609148fd95cd230e356408a85b305ea0bcc6c88bef0aca00b45dbc5bb247e56fa2d9c05b23f6492c5db8587074a1a44280835309ee13bc0fc85b31b261fac69d929d248a2de41768d89181a1f343b5919d0302306403991448b67016c8fd924b176e39ac32683150b66306403b914516f24a74922514580b60bb404c8d89228a303409d87d317de47b40168084a30f571c2df95c71b06016c92595cd1cd6169c9b585c1051e4a74ae78315248a1f343b5919d2ba6123c19595c71b0609149189187167e56f45d55231981e56f45a35187848a33dc27b834700e648c48a391870202334c0885187810a00b48c38be32b7b0bb4ade55cf80b649145de8d6117020454042802d17e60bcc1768fd3181a1f343b5919d091e0604ae88c1ea6d739ac2d385a924962e8c6a18d2b062a0454604929d00e6016c922808516c600b404c936b17b9573602d91fb2b9a1f4c8f692452b9e360c1a8833f0c0a4d54144832b1705574e8ce848f0b26493c0d39215183e2fcc5de95d180e6451aae7c587242e2de2ae6c5bf2b8d572e3488351068e16a49ab82ab0bfd57269aa91850511571e6c18245189956f633f861ca9ab1a4434783a729a9461e015802d1685360e67b94fe89630e9c348868f03f239ac2af85610b0a360cae391870cb612c42c9830b0b7a301460e8c0f2b7a1f3aae3c19f182556f68858ba09b071a3cade8d831a26196c1f684b11ad156f634783f707de348468795b98962196aa11c3e307de34129cfcd6907c62c8a8a1d1431a1e0f9c6a6532399ea0f7c67651878616307a8a1c3eb07e2342a67bccf7048608e4737cc3517ee0c2c6154cf7a30e0f248a18cf7230e0f3c73782430472431c1f58c3aa30f33dc8c38e6ea443196425e4e8f9d1e30fa8c3d14318760f5461f514da29a0f6c1f38d04a29b34ac1ea8d0aa287010c2c383baa18f328c67a830d1ae53a5e74b83d507be343a74bcd2f07d63412747c3df189139e65928d8c9cdf091c6264cf7848e431c7378cf71a6539be86382471cde1f0c11c8ca719a21dac0348ba9233a47ec1478e8f091e47fc6bd4cf7a18e091c73787c3048633dc11c8ca719a20c2c609868f1cf22ebc5dd830d0b1648846c14e79848e08e412190c7074e33dc653830b1826010c348850106a613dc27781f91d2e39e48a1830d0fd6360a8a1c5810c2d3a5e1e78e96a18f39bc3b587c304861a4461890c7230e164c925914d22861a3c27b84fd18022e2c1868c1f2556302425f80690cb647ec2d38c18a55716b48f0514da29a3004955830d183d4aae1e68c0900d22ea48ce91fb051e123c8ff8c18a29b164c348914380ca0c2c18a822523f633ec67f828f1cd9431e11c85bf0f9e442c863858b0b26450c72750c79cde30c434790c7230e3a3c8a685ad244312ec32d514d8ed61f0c8fd8225051e1a3c8a6865b0b4e31528a6c691091e0f148a64e8f84863a3a8c3c2391855450e11c83a700861a4434784ef09fa07e4735855f192e16141098cb300762f441a5813b09664aaa863d0c7079e450a8a6ce6d1a75450e11c8c3f00d230aa863c23904863a3c6154e9784864bec1d382470d221a3c0fc85a92846157a747cc351d0b0c3462e4e7980da39de093808c9ce316a42ff4e6f848e1f342df8c4c9cdb169c2ff4e6b8d221a3c0fc83a50b0e157a733c3a70d221a3c0fc8e670abe162c2d49279229a346a734cd89248e345a733c5810b0a399c2c991871965399e90092991b19393e2c88593193539065928d369c7b2c946b54bab994633349258baa9c7734cc68983d7164d2dc62b385651a392dae2ce8bbb218e061215cc06f047a023a0e7c609039e10e45b541cf839e10e406682b91b312d760348196857310e4066860524d62d745b8806b057238ec7208e711d0a159c71e4e418ac6033471d8e4f1c7b164c2dd87cd00d6033472b8e3d243538ee03582b91c76390473683d51cd5390672b85930ac61f547204e4384ea45ba720c06b17520a3c07c8e3d801a023271dce8d07aa39da5b8cb5d24d610e40668e510c0a2dc471e8e41008a0eec71d85611d1a39c42c88e3e9c83395c1ea8e549c77158c9358e3b1cda)) (q (ReplayFast.packedGroup 6 0x13241e083a10d221a3c27b84fd0c9a124c18684bd115a229c5e8919717de17d498640d18932164400184c90b6600ac34784ef09fa07e42418b71171634742de87cd0ed6493c6028b3b08be2f640688b17242a05c4690848f188e2b9a5c5c499000618a426484fd09de120c2c885b31716116c22e8b3317e203448b38c1d0f9a1dac9274b8b80062cee26484fd09de120c2d9802b14e92bbe17a94710c950346036804300560cfc277952f01a204a40ec423380de4b3409382331985000e0018c4895d7123c1a5479f8d624be21cac7cf0f9a442c3b5879e8007000c21185b300560e5429686ad14f2145c3da87f7262e193e35c8a6e872b193c2d9802b067e0d1c1ca8c610d6229ba3cfc5912422067c0b8843f0f3d2b9e3e186910d1e228c2af85af0b4e325c68d85f91751193e0018c5d0cda000c8c38d691ae616443308d711a1e35a42d9864f17c616cc01584ef09fa4d2417984831ae2226e53a863d14d1193e2b38aea8437003c00581928007086c3278c3b0cf2461c44d800308a6174c62b84611791000e5739187113600ac94e86790b360e842d984ef09fa000c920848b14e92bae87c803a8007159c2d9802b0a8616049a5800316663634659921121ee3032001c5670c3e16dc3e7910b1cda0ed40018b2a95cf461c44d802b253a19e42cd83a10b6613bc27e8d7f164e15c430f8ae70ec62bac53a848b2482150c2c0934b1aee329c0f986c10ba235ec3058aed8d263612575c45308c2174c5f34ae78ae216cc01d921117ce114c2e9489b989a16cc2cd85670b6e1f343b587b117ed193e2d9802b09ee0f0432684fd097a195453b421b9892086c24cd1871899086e57791870ace166c21183a10b6600ac93c87cf0f9a1dac3d8821b15da300494e8b1302e212643a787b50a32193c99b8d010c22182c2968cf919f622bc2e887c4843716cc2cd92790f9a1dac3d8830d0fa647b459d86a318c2166c2d992790fa647b43e6876b0f620c3459d86a315ce108c1d0802b0c2214b444d821a95cf00ac94e8bf6843716cc93c87cf0ace00ac5738b2b043619c4599489b8b3649e43e991ed0f9a1dac3e7910b0ace0e8402e803102e239b404281a50932193c2fa87c50d7222bc44d95b715d61f6a59dd3371676182c62a4b3b8b6600ac6ca8c2119764a7423a8ce516762efc5c5803116a14cde2d9802b067e0d1c35686b1072a29ba577c5b300560cfc1a38ce915de349c1c98cc126330e0c53752f98d5e29ca577d1871a26343c577859b08460e842d9802b0d5a1844305852d1a2e346c2b192010f9e086c3388d1c8437174430f87c503ea07dc10d88ae971700ac02e806700c62be494e8b8a997f049c65f529d808647aa920c04d26311a5e19f83470721086e34b821b0a2d48fe6c8934917dd461e015857b0b661a4434781f922a7228c5cd4cf798562e1e14b8a5e8b6733dc91f802b22a64cc45c385b3230e48b461f8b0307c2312291fcb870b6648c661f8b0307ae30ea8c3c33f09de0d3427e86492936121a67bccf7189945fea118b1b07aa2c5a67bc5b3170e304e61f83e316052e268bf8b1f07c634aa5c3ccf700d616cc5c3801b0d221a3c0fc913b229a304c6958ba31a6615ec5c4855e982733dc2d98b872276453400d86910d1e07e48c3857b1737170c2af4b898b3e105c69d4b878b6600ac1a8833f012604a461f8b8707aa30ec5c48b2505112e1e2d98cf700d601bc036802b012604a461f835100361a44347833f03f248c46098b870af60a242af8b250b42167c60283d317361a046075231987e1a4434781f92462329c5cb857b0abe167c20c8caea4631a4434781f924622ebc2bd855f0b420c545de5231987e1a4434781f9189a15ec2af859f083231525cdcb9b183210645c54b9ba4622e5c1858b9aa46348c4649830f196d48c620c830b19f5486e69991879a260f446a84e71a91e049c0514e6b87e20f646994af195e239ac69783d11a9939ae1f283d31a552bc66828d0b07b2343a2d9c5b3227630ea2d9c3a70d2214041a984f709de07e457883ef0b661f243f58e6b00f601c457f8b0b062a2cda735caf107de07e42d987c907d633dc5858691074e13dc277850106a61fac59b8b2307920c5457f4cf780564e4a424c061109116ce57883eb07de4bc403d807d00e22bfc5858b23062a16cc59b4af1989a2ba60fc857b29a916ce34785ad2b7100ae2d991f9005630fa3e4c6910d1e0e9cacd42fb99f23f4c6c685bf0f9e442c5d0819f1ad60bec60a402b99ee00ac58144b58bf22aca17dc4b51b05000e2f180030f8908ae2098b2f0b561a4420a85ff05522be2015c02b0b6608ec626402b87c616fc3e485b305f639ac1158c3107c616443e6876b02e2123c3e991ed00ba2ba4015935516952ba604281a5033e043c9aa8b43228e2d1a3e4c5b305f6014411b8cbd26aa46145ad954b19f10bee1f1805d0b6608dc3e482fb197a33a467e91870422082c3f380310fa647b40428101021e04245ad91bf17350bee3e483e30b2239c431482fb15e2069490d42fba30e0bec31483e30b220694574921b8fce1f3c3e6910b0ed639b40b8843f25f1461e2c2868f0c96114c8a2c7e7226743dc7364e718f9234740d581a5033e343c5ec8c0508f644ca6c1c68f170716bc32d47c9987616cc11b87c907c6164402e83a1006218a473684572486) (q (ReplayFast.packedGroup 6 0x157c2c28d8d0006345c0188ae91aee00142d9802b08ea33545d9811500ae021436c91ed22161f4c5d08bed1ad63f4c33682fa816f039401b8ae9016d039601b8ae9074e000c00285b300561a3c0fc94a70b020bd4a0c87c90b5203942018b6f16f22d5c5a98567116d03960fc80370b021f2457480030b66344c0728cc1192e016c3e540d1a3f232aa001c005000603445748d050932100469b449980062ba468280050056529c2018b6281a3034401b43cd8cfe34ba068c005005612c429f80d116562c5ca53840315e9034606880e518a20e9c002802b0d221a3c0fc94a70b02157c2d4840316f103961d386910d1e07e468b8d1b0b0216a42af40d1800a16cc01581f901a2345ca53858105ea2d7c3e48cc104d2325c08982970fc103462c680050b6600ac2b383cd0b6e1f3c885840309321d840728b432692034224cc02b0a0213dc27784fd0ec903962d9858d000a159c2db87cf2216100c0388043005607e426280010932529c2c087c916ae03945a9449996ea126420b8bb2879b010c01583cd23d612345fb8c2b0fa30c5462e453f896200140158d771a26529c2018b6e896330ec20080048933048c04540b78be652b4002c0b7000600148c38d32800b02dc5748cd1000a35ec2d9802b06a20d1c45387eb194d001605b8ae9188600141d386910d1e07e42d4855f0b0a182c5768d7e816f310c00280030b661a442b180b70932341468d84b10b522c5c2ff828f0dc2229c64b4499816e12640018c3f09622b9c59744b1a4d6315224cc0b71886001400184b11a7614fc24c8d3f0d26182c6a4453f800634ec2d9802b067e0d1c676860b198a0e4c98c8d48896302dc62180050ac616cc01584b109321f446c8839f0ac6123465781f30b2614fc6b7866d1b26178c98647d18d2216a42ff828f114e16cc61586e180b6065a258c0b70dc22b9c2da802b19f61f4423e848d183232bc18784b08fa316c42d68caf061a364a370c0b7188600ac3e885930b1e2bbc88586e119ea328c6b9819f24e2303a577c5b325451f4600285b30fa2442c3e792008fa31b845738d6e8dc32e840d5802b19d233d467e876126922f5224cc02b0d1e16149a484988d970a5c2e0459f851e0a5c91b8b0a816f00ac2d9803706a20d1c2f985f923f20ab452f4037800630fa002c0030b3e341469b802b294e2d8c3078d33198a181469d800516364db413485b3248e1f443998b73197e2e8a002c02b294e2d8c3078d33198a16cc0878005248e181469d40058ace00aca538b63006e16cc3e787d322161b848f682f5076a02141348453000a016405b8c09038e05443658bdc8b3f16cc01586910d1e07e41d38ae90b3e344c6bb94a70b022dbc3e4855f19a200dc653858b0b5235ec14b8aef164e010c038809095df043c02d93088b3f167c573d1f92b9522b694d84c48b3f167c2d9802b06a20d1c0fc8d171a3633042c087c9192e1fae1568b868b3f16cc0fc859f1cd216043e48e668b3f0e9c348850106a613dc27781f90b3e336466a85810fd6338430886a319c9167e3e7910b074e16cc01586910a020d4c27b84ef03f2167c6c494a70b022de43e487eb006e32bc6c9831518320f246b78761098a48fa2cfc59f114f00ac246459f86a20d1c15685b3005633da24cc67915dd0bd6348957e800730ec24c84010b3e126417a80030b6600ac45386750cee35340d48cf0914f051c27784fd09162cec6ae459f8932178417a80030b66167c2c8927d08ba118430e84011a9a19c46ae459f8932000c2bdc4011aa1126617a80030b6600ac19f834703f212646aa8581199215ec6a8859124fa11742308d4d1aba19e4338859f19e115ee348868f22a5126617a81470b6600ac0fc849928e215ec2c288a7115a117453a48ad8d221a3c8a98d68914f00ac28084f709de13f42c8925d08061d966b594a7160915ee17a8147093251c42d9802b14ea11742308d7089330bd42d9802b093215ec2018b4308c229d22bdc5b300560cfc1a386790ce2100c3b28cf91b1e15ec66a47658b6600ac19f8347294e2d6c5c2857b16ad126601585b3084e138c53c42f595ce100c573802b05ea4d2427e84ef0932120c200802b26921d944568691114e490417985430b024dec6bb826919aa2ffc3e887330826362421492330bfd229e015934916861d9422988a7167e2cac8a28d76967f16cc01594a715ea2cfc5b74b4380563634a538b7c915b159c2b88d7e8ecb114c0159349078210045a188ad0eca529c2b88d8c968716cc01584f709fa4bf433484c714ee060432a8c1e8ecb16cc01588ad294e2cac66a805d0062484408a8764967f44cc9214b3b94ea116c3498d4d0cf6359224cc49915cf000c621459f9aca15ee1c9931889330bd42008403093200ac2bd85b30d221a3c0fc88ad294e104c6c4859f1146157a456cb750c02104c5bc44998806100401585b3093229d41d988a7115a2dbc57a805d0fce1f4c2149350915b00ac45648a78056379c4568b5b168e0c2c20988a716a611d45bc48ada94e3142453c415167d126601593490b66490417985811136363217ac00317c200ac200840301a32faca538b42800716cc015868f0006132424c859101a216149a494710c960bd461d856722ce49743e68bd50f861dac9278bc3114e2fcc9388bd100d208948ce828f091e47fc2fc8bee914f) (ReplayFast.packedGroup 6 0x30f440283a71976092466c83d307d63e9266cc3a7074a3e541ef8f8e997732ec61e83a71f5e0e948464cd18a2232fe2848532997730f41d38cbb1f020e941e98f7e99770e0c1d28cbb07a63db265dc3a71edd310661e8c4119670e9c1e983e51f4131061d383a51b9230f44028caf19663104009801b100a30f41d383a523d648bc33b866b0986122429b84ce996732bc1d383a504923106620838320120f648054caf874e0e94657904b07e2411a657c3df07b2415a620c3a7074a56ec1ec9028987b31042e78c3c98c709d40c24c4b875e2462620c013003602444024c3d874a3e4c61e83d51f7930f61d38fa2987309cc7494c05a4ae11925f7d04907c20fdc1f6904a976f0f4c1ef8e0091770db495344cf899e251c2658940900b0e9440288bb07c22cfe1e98dd095d30fac70748bb900a22ec1d383a507da3e3a45dc3a71ba520161d383a50dc33e4c7d183d71bad14a61d383a517dd149632e84bc88f70dec86043a988263f5a001c3450066000c28488568007000c35b8fbb074e3ebc23d8033068a0e741d483ab0a0a148e288887f082a104c6ad447b8d6e3182001c033068a0e741d288570872209c8c588cd06ea42a422e835100063184308828488bb0d1421c88270a122cfc00d83a90756149428286e10a223ad406d887e873b06fc42b4345874e0e941a24033874e0e9422e8033068b0e74291847b068a30f41e88b428a470e9c61f83d507a2317c626447b88f60e741d483ab0a4a201429185290a0920161d38c4118be12c2292c3a907561494295850488f70e741d38faf181a0f4c5a18fc4873b2ba41d383a518763e7c7c78c3907b22edc7c9403388ba0e9c1d28c4b18be318c7c78f911f2a0f8c1ef8dd1195e11ec28f87b70dee2d5401983a5074e3e3c1ce801b0026023404881271eda3a940318097197e22ec0f981f1197511ee6578c63074a0e9c7c7845d1896317c7ca83e31ba23e441ce801b0026201465989cb024e3db47528063012e024465f847b1db600cc45d447b8026006c22e83a518c60e9c7c78c4b18be3e541f18dd107be3e4c6598091121a32bc05281c724ea11ec6024cbf8e3e1c54925934319773d7411c8f4a9967318c1d281c705a232cc0a78eda996700940098168995f318c1d283a71f1e11746258c5f1f2a0f8c6e88f910036004c72a81290119318e22e8c4b18be006c63183d707a60f547d98dd9195e3e1c65980a502522ed488486f70dfe3b8c3db87f50a3e49cc16d89ca9967117463183d51896317c7d98fcf1cba101c3088fc6995f006c009808d012204a40938243047a3dd472e8ead1ea23d841398b6a98c711741d38c4b1f42317c7d28faf07de374c1f58fa3074e006c00986650cfe19c47d68f811f56024430f858f0ace071c1d38c631e9a08e47b78f5f195e0e9c009916d06163c4a657c567074e049c71f8ea698c70e9c0128013007a0b6498787130fbe48e431f92a91db9317e1d38c5f1f42184c7d74c5f98be004c1eb83d318c63f146f1865f0d023f747c68caf23d60c3c78f4caf84824f8a631cc5f07a619ec3098fb098bf0e947cf86131f21312e22e83a7074a3034610867b18823e3c1ec8f9298830f941e88fa298430e9c1d28c211f1e0f6c7ca4c2187a20f9c7d24c0d874e0e947cf83d11f5d30261f793da980b155c2a885490ab630143f990a716aa2ee40a38d6706e2082c97090de980b155c2a885490ab651bc8b085e125a6359a5c2cb8516a9300685a8bb897df40e481783d520892fb65e1921897c30dac8114b43968631046218bb71f752f461bd81ea978702bc9d44ae9977e2ba41d285250a5630ec61c90d8977f0e947c84bb78a52148c86c4ba18df21e542324b7186d60e5a4e5c8390052243247fc3690dee42f498a8bb488bb117449c88ff16e2272c5c5c7b7170f109c28e4b85a1de51ba5b8c8ff074a3e4c5b887b70dee42f45da840728dd2dc622e851b1271117647f93fd08b92d6e3198147231d117641388ff06d2071c00983a5004202bc3c680c90dfe1fd4939863316b624bc35b8e8708ba3a525adc3a5075642825a3cb4b21b123fe5a388ff125e10fc49781b916b21bfc27348ff89c6132447f4b47899224cc27088ff9272146c3db86f7217a2d545da8bb924e651bc0a380a5119a18cc2f08bdb11fe318c4514b438a5a317c59fc52d0a42149c63090d896773de43da4aef8bc20294576d23528dd117622d845d231d2ba61d28f9e94d7078443f49cba17a1bdc1d2927316aa18cc0a3845f091224ba1cac3ef0ace0e5245bc60f050d229e0aa814f139d1fae535815113951f86037922e8f971dac949418380ba00bc0c14765aab622723b0c36f276d1b8628491a50a2214ca2dbcf731bae042475544b189623ef47d883db1f4516ce2d98f13092e3eb22d9c49509263c722c0c5811db6116c774458188be11747cd453f882a3aca262c56f1c8512c62588fb307be3e82258c3f107b23e9224cc5070a610ed601e83b485f716bc34442f5a49e3002072c36921c651ba01bc649060100ae2098cd8800b44ec001c03723f200ac01b8ae9000600142d980e50ac60bd46608c9700b61b843eb828f1896346a17ac005080200aa072c4011a2500ae01b8ae9000600142d980e51a2e35dc0188567005632ac66a80b78b2604545db402b81ca07e43478691006e0e9c05b8d890b52)))) (q (q (ReplayFast.packedGroup 6 0x15242f8903907261af410f861d0d02432a805c17d07863c4a413d0390726004c010852310a2209c064881f015e2d1c2198912968749340a548278a46209c2128912904f40e41c98439043e0e9c1d284e109c6402a291cb430a46209a670c01b00a6436419f8351000a0a0a291d039072610e482086b1068a33842918534a08340e435b83928a470e9c1a285231f5d2d267bb83831f11209e81c8393168610a43588345104d2d0e81c8393043e1ac45a14b47843e3964293852116922d1a81cc6af084e3a52811c4d7125d405e35c8760a017312c6e490469897312c4894fe38d66455a7bacd6717b53d7635989129ea3145421d4f4b8ec217fa74ac5f322ad11ee077847a9d271bdcad34891a88e2242743c005050920e61d383a510712c660a88b189c7745fc71d4e7b86ca09dc0e64e73800a0d4419f8284985f142c6174e67a8a2239272ac1511d9d390e26889329b9337244904c5f874a317c7cf44cf86ea133a6e4c3c312252f061f18dfc962b0e9c1d28fa11f220f5c6ea49cba78a05449c0494187860ebc82949398efe1eea494c519121b1f0446cc6d51b0922ce1e1841a90ff1ad496f486788ae1d3a41ccb1516011e66217881e8ab7063426144cf81864392233d1a10f32119a1c9c8b310fe24a42ad890d0656173c49c8839099e0c8c03f84c910fe24a41ae8393036a1bc43ac94b9071120e61d383a506463724acb8df88ab7236413482d10726009400985cf0ab6114c433894102d254fc41c4941874e0e9476e8edb17823b8a267c4cf1271219e2e7886710730e4c1d383a510723b7476d89cb1dc520e641c83a700360e9488489390106374c6e883d51bb1156e16883930a920094009855b1282192c0b78d958c7a3ba2433c8d905a221fc49483251afe219c162913e9aff009400983751afd23661688549074e004c1d282211b2a173c46c8f4d1e96272c7a848d991b209d42ab8549074e0e942f88fa71f2e272c7e34d9585a2004c2a4822107263b5c7a383a51eda15d41d38f6f004a004c2e78f7507aa52a48ec4d4784b2038c6a34d7f818654fc0b781d29a0b009400d83230caa06040c98f2c8b0316047704947a1d61aa243fc6b9012a0cb4459452986d621fa1c9c52910ce053c48688b3128e24a40a3852910ce34140a783931219272e1ea893890ff0ca48b545298a52142c4a08939075e05544868373139621fc0a385570a920e9c1d2842503a63e3c7c880c307c604a46bf85f11c0514a60a38e43028e4a24494887f0b6a0e941d58e550916365433c86711272243419294b90a5121fe73380130036023443f4e6790fe006c0098e67012139a60dd843f18ee2392733c14712722014733890d029e055443389410a164a24494832507560e94285848b0aae1524a9f85f11afe19e433a90409ccf051c73489291cce219c6828393872600ca733c939028e2e5480c8941075e399a734c939028e251c4338373172a25041d781d31ccf155c2a483a5018617c46bf8f969b2b0e941d5850b2b19251e0a385570a92004c01081c71a0a0cac32483030416033c2f888d91afe02d41918e7a87271ab41b58327006f0e4c1a0803690ff21fc433814f121a22cc01986ad074e0e944a389290656173c49c8d9519c9251e193809490ff051c4a388391cce25040aa890d06e621fc0e985570a92030c6bf85f11bb5390e4a081551c85399e0a383ab074a142c2458e551cd221fe0a383a50756069443f8e671282142c24589390cea0e9c1d286792b2d399e4598155121a06941d383a512720cac2e79596928f051c08089471caa399a4a3c1011cce051c1d383a50756142c26f848b1272251c33a80830786383a734c6751bb1399e4a08155139539561d283ab2a65390e612890c9b9356641f183ef205136567d28bd787ae376245ac8b517ad363e87090d09b0b0d749834d7f8bd623626bdc427288d35a61bc942a98bf0e9c7d78c5f07aa3f3a6b3d1070a3d348642b80b5119934160a889409a030c743424cfb8612443437a4cf78fd2504a43fc8051271124621a851c88bb05d40cc81ef01a6046210fc21f0a6e1ab4001421f843e117440283a70036008430984390a66209c2878511126603dc43f81bb01b632547558ea70e0612443a5421f900a142442b845d0a92006c009802127fa1adc2e78827019214dc307808f015e397c2f588cd050e087c97780f9020513e627c853299e3006c00991a700a5338628488a38066215a22ec6b71146201429b8439104e244c22e8ce1015e02c442b90a91199338629b8439074e006c00983a51cba395c72a8e5b0c5202346cc445d8a6e10e40098021234e0324284853309ee1ac422e48a39146432a66cc64b0d192efe28784be9147201419688a2900b2efc40286b91977006c00991b9012130f61bc934e977f133c61e8bbf09b624a2659c6af00652efe5df88050036004c21c808c995f405c7f182791ce531061bb917c977f30f465983a719b230f41ec8bbe899f133c3568c3d19760f646208ce118be32ba670cc3d19760f7c62084cf074a184c7ca4cd9874a3e3a65dc3a518820e9c7c74c41899e1ab461e83d307d60f941d38c5f1f49133e61e8c4119c233642678cba99cb3dfc1c18f6c99b3339466c44cf900a006c917801323d6023c61e83a7074a19dc33584390912130c2674ce587d60f4c1d38fa499c3) (q (ReplayFast.packedGroup 6 0x1a4495e87cf2272061413485f10afa227c62b49138cfe2c8a474c003007e0d3427e81fb047a1f8403782b923d60514a07456d91b23184002856d11d219cc2c448e99a2615ec0018d13000a31c468b82750ade342c1a8833f050a1a4434788c914aa101430b855f20222d7c8cb91e9192e2da45cf457b8cfe450a2b6c8d918c20014474856d1226162448c857b08023d3c690803d2909246600186910d1e162c2af857b03f6164c2008c9e922719cc63048f78ada00f413a92d891d335546bb83e70ce6000c6bb80050d221a3c2c48d8d11d2162c2c9855f03f632aa474c005190200f4456867f1ad5236633e8c60914709dc5a747d18fa230644518c14805700ac66448c7800a321413a8d88917f29541e18a5891470a5c13a8a4e913f00f48859139076a18f410448918b061f2243cc12926dd218608287ea90af297c0108a0e90a30d6c0e686f72aa6323a41cc3251ccd207e22284dd090507260a881c8900b0d2419d82fc8fd709cc63f4799800602fc89a45519e1e373c0cc8ed8874b02e40b4439d914e1faa019d5730065087e00791e480672b742668ade804b3e5c2308fd080434f3485b916280370af4a4e40138f2a1df2001c003211a000c012801b0026008427784f7011a20e42a886b11225008610f80250036004c01080330a4e228c04684251629008610f802500360084290851101ee3aa2019c02521b206fc7a58cf110723cbc4978ca90739000e0018033074a13244028857074a13243cc8c2f1d0e0e923ccc6330f3221fc46c87f48f330e9426480330aa2214426884d712422464a4b8c2f11ee18cc1b1869d0fe61e5c3cc851c874b00cc28a80250aa2006c00983a5074e214440f879910c2142c04689131896020c21d8dfc8f3300942a8879890c315441d3851b0f6a1fdc43093af124121862a8851b0f6e42f43bd87b5217200cc4288025103e218443c9023118d21e60df90d906ea338465d80a51ec921862a88513192a21e22abc0af1c891526077837b222d148e1ab8393864a0e221a2c5f91fe50886289847a804b0d14012839304421abc29188050992154421385571232312c28b85490f6e0dd40618d7f0ef61e4c0e9814708d618cc20485e1102a227a2abc523004a0e4c35788050757109c2648928868b00941c983450d5e148c40284c90aa221441d3c90d1681088601283930d5e148c6068523100a137c1d3953f0a162e540128393074a0eac338848b028e08842a4c805099215446414221804a0e4c2918805099219ec610851f0f721bc433f80130a9208842ab81b5064a511c45f4557900a132403f825511210e9e1a28523100a15444288861181a19fc3328d04868b00946598392804b148c1a280250a220704291880509c615442ab8549074a0e9c28493f321b2231c62585f10bd6345a1d3c80509c6154448c84e11e5e21440a88c4b0aa20e9c1d28dc91df10096291880509c613842a880250036063c4748921123221e40be89331e5e395442849338aa223a4291880509c2248443c817d004a006c0c784e30aae15241d293f3118e312c2f885eb1e6923a61a285238a460e4c451c5512081148e29185511eba109c28e87b5217229aa291c5230a2615447ae89331c8619544714523838214542a8852308f63d7447488a30bf231547f990d90a163a1a606cc0d18bd3aa685a85231d513fd627784f70a69209e06988269ecb17845ef4ebd9d7a3fd481348cd86ee43c2413cf651eb1154685085508e33030c1414551904e0e4c87b84270036154446686b921de447c134837f0a460e9c83d901b21261c647fc50f7919a1ae4413839329b2108c28e87b52172317c535470182f61c02877d3e71199228e4518392a0471abc8b04e878992201481148cda142209c1c98e8708462334aa087f2919b1ae429185570a9217c430a8095119a1a0440250e1865a50827a5c01b00260232686c6b91a1923368b088cc9d533d2c7da84191d5142d62918f4b0826105475850a1904e42363578392a0731b3434f4e878a464d4c35c86189c771ae4a874d658bf203749e348a38d5e228a690c0051e9e09d466448278d76209a65dc3511d0d209e413821f0a4e38ea5a3c3db07ea37ea413c21f1aca148421c88270042004c0648ce1084632ec5a388391a413d2e29183a71f423a9c20b8fa89acb148c6b2821e90730e9c1d2923110724362797c21f004a004c271816a904f06fc41390d9043e148471dc5231acb186c34080949a4f138c0b7482786de0d1c1cb45238aae154481c8393104e148c35e8f4a8a4740e41c988270a123cbc71d85230d5a14d2291d0390726209c2918509037e3cbc86c800506a20cfc2f98d270c060a1446386a91a9343ac8b04d279c76148c81c8393104e14240df8f2f21b20e9c1d28d271a9235941e889129c77148c81c8393104e14240df8f2f21b238ec489400380060e4a824c1e3021a0e2a797d04920720e4c2878025003614440c7821f074e0e94271908d10f237240be8c4b1e5d423681c8393211a0d163588344a11b40e41c99041a082244a824d0390726143c8208920a08b10fc0aa941aa0831ac40014e3ba0720e4c1d3801b00260e943048439011a38ea678c4e3043d209e413904120720e4c35e821f0872149c2908cf121b20d1c19f8396a08340e41c988270d7a155c2a8904127ce17fa820c8270aae) (ReplayFast.packedGroup 6 0x7c60378241245d060e2d2824121a503d60028c8905ae2fca068c0d111b23132068c1f1186203d463086730cce19fc2b680d107ee0f346b98ca315ce163c6b787d50d95034663081f11862001446c80f500fe093c068860b06a20d1c1568a5f0306193a154c05b2b81060e19f82b714aa184465d40f583e230c406888d918c2060c07a41f3811a01040ed418395ce001433986670ada060c2bd81f3170232dc1548c8883e72b9c2b68351068e0ab4002858f0b721f3c0f99139115a31920f9c58f06a20cfc002828300e215b457387cf0f9a44e43e18611114610140f9934322de2de400091fa83e707cc0028c85190e0a5c2e8861f11721f122bdc07110f110160028c81268621e45ba41838ada0d441a382ad000a2c2c1278b37165e2ccc0f985930b3e187c2dc88950f9e1f1430885d1165503d661881f101a2318407a84050ce619fc2b686e31d2e393c0028045030631d464d85b90f9e1f3489c87c32686492c5b18ba3025246fa0c1ce97008a393c002850109ee13bc27e83df18f216e43e787cd22721f0c9a18bab160a01ac0c14233800a31e413a8232880b15ec3a942339c7a3a5a07acc3103e2034446c8c611c9e001427b834709fa19cc333867f0ada12f420287cf0f9a44e43e1876b04662cdc65b8c891ae6350c9258ba92686493c5de828f1702307c0938cd301e908ce27e84f7097a08cc27e84f7097a001420287cf0f9a44e43e188bf18ea326c9a1924b16c62e8c094803f2b8522fe3b587c30f6222fc6518bab181e049c95d48bf800a124c902919d00aa319443c88ada6862d4a119c005049e2c6c591849314ed07c661880d10846236463080050cce08cc8fc88ad160e2cdc58d81f10ad2163c1d086e30ce619fc8ec8b3316461f3c3e6861f09261dac3e283c500c617d49e348ad98c247e41e68c610cce19fc0028c2718ba30fc6248569242a47f4a4046e38dc62c6a1e6c3f707c60f32371c3df122508ce11e8093047a01bca47823306a20d1c09386e3246e464411587538cfe3a5a371c60b056108ce001823d0fc201bc0fd83510a020d1c1a684fd008a4b0c1198e71256116fea8887568adb00142b48565190d101639285bd0b1e32da068c0d11861065e8a6921a81a315b40688045230a065a154d3430b264b12115c92118aa313499c8b4a832f15b40688045045616fc1548197047a0242154c04509ee0d1c04690c1000601142bd86910d1e13dc1a380ef0246039c45181eb07762324541854328c217e42ff8a9d0cb619546c94197845623642b689210af60d441a38197051e0ab415585f301a64d5c15482751aee34dc655856916b90aa66ad8a1c832f23642b680d1124216fc11580450af610140cb82a925da1b8c14a8415150609d469b46e3882a326a0cbd2ed032d10160c18c51188610145a54197975e2e5c5d98ba30ad209d40348197004228722dfc22b11b20344490835109ee0d1c037806d00d607bc1558857010e2e3c154810d0dc50aa66a88c9f0ad22da2115cc6111b215b406889210af60d4427b8347055201bc038806d00d616fc0f782ab04561d4c14a88ad11d209d420a8d36915b25fc06d8a168ea71d4c5d7422b924201c403785bf06a20d1c03582ab09ee01b42bd84fd010e19fc11584bf149e22fc14a8ba28553318446c867f05511d4e5d383db174516fe6538c9b07b6327a154d2ed096108ae47482751cd635aa0c1c123011903462b6857b11b2318400280d1005a22b40c18f4f18fa2c1c63a83f514aa185c127841505522e4a0c1c00503062e2452a824f0b7e1f3c89c87af005e2c7c1158b1a8ac7164495e41839aa235dc5938d33022a15bc1ee8182805b001401692670c06158c7a78c75082632122b1c27316de2d9c57a8b63022a32c2016c00511d2246408a802d190235dc6588d36805b000c48c81151146012c002827518fa31d41fa856317fe164402e91cd0f9a104c01688c7082a2f345c980990552093c45087cb21862fea154c6910b560aa42ff40d18ada23646308005115a1d4c48c80d118fa09d46bb4919800a2c1c13a8b2a81a3318446c856d115a1d4c474800507ea24646408569005e02dc068491991d20fd4002856304ea47e46328b690c2e4d5c5c948e99a4235523a9c0050ea623a47a78b1f0ad200bc3d791390f9e16e42c7892e91d322b447493570c2d23a63a9857b115a23a48fc8af9000a0d441a3824f05562ec458548e987ea04544c2861726ae04c23a9c753115a001463e8d511aee2c9c2b78115005e45bc38887330582000c025857b067e0eec1dc854b0a8623a45d7807701322ddc06748e9851e0a54653807d223d1d4e45687531aa235dc2028b6e8ea722b4451857b0ea623a448c8af491d30fd408a88e89233228c08988e907ea0fc448948a3800a24644518c80923309d41398b7491d3185c5e789848ea70f040028f4f163e2d9c08793430fd61c3414787c30ea649bc64f475380b61d4a456c57b0d2215fc2f8457b800a0d4419f828324ce32ea2b6c8d9189a15b463080050d2224647a78d0b007a180c6ac858d11d215ec2f8857d1aba22b449448e9800a3d3c685803d06a20cfc13482830f5e1c4489c87330f9e491c8a683ef163e00fc03888e9011a327c0808297058124be3338d60925319fc6a649198ada318461d860318aa2464490c005184d24662c683e70ace))) (q (ReplayFast.packedGroup 6 0x474c1e68205184d0b1e8fc936318c2182c61f8c43082a2e3a119c045077103d62c7858d1b25000622d91f9000101563038c268003000c1da82f50466116c0fd802b0b6a034400286910a021a3c27b84ef09fa0004940859101ea0b1c17d85af0abe1ecc2b0840523b2013c3e6876b249e0f145fd805500c6494409d8b931afa447217dc00309fa140400284f709de4a0407a81fb0d221a3c25e8a770d12160c8cb855f190a08a437242c788b60ed400084fd0a02001427b84ef250203d4068802b05ea08cc2da833f069a0b1c32684bd15963adc34442c78006116c1da800109fa140400284f709de4a0407a802b0b220e8406882f5046607ec11186910d1e0cfc1a68c890b5e157c3d985610afe0bfc8ec8c8111f22b2c3e684bf02ea494460b8a8b0636179416386c081eb001424784931b063222000c00301a200ac22d82f5046607ec00286910d1e0cfc27b834d09fa15a417d85830902157c17e858b0b5e16f425e87cf227200045658209007219545f94001800600ac2b480d108b608cc347869103f60bd417d85830abe162c2de87cd0ed61f3c89c848109fa13dc2d784bd0c660ed407a83a5240a124c0008a770f5e08a4ad48ab70afb4cac3f443a599da0b5c5ee40f581ea33fa17dc0030056034422d82f503f616d4348868f074a15fc17d855e874b0344015856908b608cc2da83a519f234dc6c6859123b20b643e787cd22721dac344820900020f142478d82874b00141a6833f01a20bfc015856908b60ed417a82330afa167c202859123b2013c3e787cd22721dac103924f186a000c0fd82d903562df460e8b3300f204ec01383a5011915f6002834d067e034417f802b046616d4344864d0afa32ec545457d8466318413a86b91582528c35343b585ea08cc01580d1000a140427b84ef09fa31e467a85690dc634bc8ec87cf227245a45f184811ae2193c9878205006a2c14933865c85eb08cc22d802b01a20bd468791f9000a31e42b4868f1a5e300c8ec82d10c9e1f3c8859139076a0614229864b0afa19766b5827519990bd6119802b01a2318437189211876197467685910ad218a48ec925d16261f3c3e68bd50a061dac17a465d8ad243fc34b87c90c5234fc32e803d0ad21a3c8859139076a0614104845305a2192c2be87651a6d1f262b4868f16362ccc60191d905a21f3c8859139076a0614229864b0afa17ac59546978d2e30fa32ec7cf290219746a14697a5c643fc2b4868f0b22300c8ec82d10f9e1f34885876b076a493c22987c917e21974325857d0d2d1f265fb85038276010428146e3a3f2116a34bcbeb17a62fcc2c788f68467116c015889118c20344015845b0d2e18cc00285650dc631e432791f91a5e16449628d2f0b6a4e7c0028c79040a08cc66646e38d2e18cc002856507ee0f7c1f891f918ea1b8c58d8d2b164a34dc3058d3b0b1a1f943e79139040a1d9613a8cc48d2f07ec34b8cf5264633f41f587c90b0633a234bc7650d2e07ec3e883df07d6226c44a88a3115a1f247208e96915b160c2be8d16914739e468e489b87d60f7c0fd889b0f92228c2c18ae71b21228e5738d1a9137000c348868f1d2e34fc69d8583232d22563e883df000a16348fc8e971a7e31d42408bdd0fca44f48b447d19ae21f44448d1f91d2d1f46001800518f215a40fd86910d1e160c240855f17c6162c963476583f60fdc1f183ef1ae234bc4488d0e8d2f07ec5918b3307be0fac58d8891162d116e01580d10eca1a5c3e8845b19ea0fdc58947d196160fdc651445b8fa22c8c1ef845b16360f3c1858afe8fa30fdc1f18d2f218e0f3c1858c0e8d2f00ac2da80d1000a1d94128869714de03441918c348d2f034434b4765805603443b28e6f1d1e30ac61a83cf1d091d961a380d1067e0e44002802b0b6a093453787651bce39ba3b2c35d01a2001419f834d05fa29a4202863325be1fd439ac6d507251b8e32783df0b3d193e67a82d91ae1181e61a82d918ad167e69f82d919d9116e59b8b13061a2c2a015cc4d18c200ac33d868f18c203442cf866f000a1a441a8833f09de13f43e886070af215dc24182850dc6333466e864f161e330422d83ed15911b8e27e84ef0906001439a86e30eca31e46438c7107da226a371c4fd09de120c67e86e311351d963b282751ad6345c6c683ed21fd1d9652a8a5105b234741f68d708e6b00145898b0712321cd459946078d1e1a443e8859f000a0d4419f83470c0e225497a860d0d720a14451955d0ec9228eae28cbc912b000c347869117351f46001955b1a051b8e67a8ce907da2c4a2cfc005067e0d342cf402b989a03446308005067e0d34015859f8cde0bfa015cc6101a23134015867b251a000c19f868f0dc60014348835109de183430985c90b9e170c142859f1bce157c1e681d7003e555a015cc6101a21f44331802a8fa319ec63047bd8646336a371c67b0dc51d4e020806d0276064c8ef816e8dc70b443378405008213bc27e86630dc604ec0b7928d09051b8e168802a8c9f001465e8c6905b23372015c00309fa13dc2609283068e07ac19f8391000a1a441a8868f0c0e183430985c90b9e170c696828521a6157c3de801f01fe3a74327802b1989193e3e895c519251016002840518da321c16d8bcc8b3f2a2c45e94d515e110168bd82d905ba2f521e6c005114631a45ab827919a9) (q (ReplayFast.packedGroup 6 0x440fe81f9003e4e5a370c0250d7615642a9854b002200642ae91b927fa10e4371809109c613844959115114a22640aa8b74804b1b84012881b282e20be479854b0022008c2ae864b02de2f4c48a40258ab2152c00880230aba07e44428509004a20bc325816f03ae0dd42f8888116ee17ac0aa88ce96ef3d4c16e8fd091033b94774863d0bd6233a417c025110a0d7437084e3282e220419286b1071220e43aa882f0a1e2dfa012c8850dc220649f99417117a15642a5801100461574325816f12020ef42f885eb004a3b92442c54b0022008c2ae8169110a192c5bb884b1202054435886b71dd92dde5bb8155029e21625bbcee90c7a2e7a414c819100e20a40a78d94910b1b84a0b8819115a201a440c5090022008c5f584e302de075c1ba84e117e622045bb8870910314240eb833f0aba008c22881bf0ab2007c44085112711220644088850bd62f925f9c86b16ef1adc2888b7697d74ff45f54bf1856e2ec25f5c80d17c71adc6684b778a124ee40df8011004615749d285330a6a05bc2288b77067e075a370c54b00221b8427183bd004605bc2ae864b02020064046892b01062f560fc8dd11b5e372c6ef8461120124ae008802302de152c2ae864b11f624ac5e9c1551b291b860808011003202342ac85530a9615745cd86e3005622840fd81f90b9e093a015c02b0dc12f3e0f5837b01f12f3620c8ea496f32de42c04bbd81b63ad25d9c31f17552ec69968386975f0c745b74baba9ee4cfa5d3cb6f11312e8e41795b1100d2e7e45688589737154c00c912c972f19545994b93811a093a5c4c6b11703504c86785228a5f141c271852e96fb4f2437a4b7982a205544254b778ab2007c290938896eb2dd45bb8eff07d23be25bbc3d707ba3bea5bacdb31b620f446da4b6f8b9e537a5b4c36129c12d9e25e84bf0c9a05d49ff425183f607e4128883e96c70c8419188f296bf004401181ff03f20bfc17e864902d52d76008801f01952d5e89684c296a722f40a7884081fb224c08094fb01fa21a25a8c14f1c892d3e0d18dd6967f2cdc7a982731eed2cde13c82771e8d02b644780ad107d2cce16294f8965f2cbc6e08f29034a3b42597cb2f1b6a067c77b4b2f833606646fb4b29805226b2593cbb71bf52c8e15892f50ad92c6e00a800b01912c5ea2890a2962b08e48694b0f815e4552585d3ad0c9507260e483af27512c1e1bd90da960b33ec3c64aff82fa1344a2b4af186f603bc0f34ae78276075a565c37b00052a3615b838694d743049c1845a94b311340c484c094a305f4792497f89a2146a499d35b001e45b2497c35d280e0e2a366c6af0d9a504a494c6b30a45238e35988e292430f0c250491986b6363c8b94913890e2ca424148f98bc242ba474c1b51abe0e2246cc5110db9231e2fc9156917f0aec99948b9a172428a456c3570d625382001c51121b6000c0f548a3a932428a233c509277109fea78916282b30564233427d84fa09fc1aa489f8132011c001489ba182225e19b81d8912b01848fd48918baa17c202bc05716a1215e03b912e8fa317542d4819682173ee4759810b1bc11f2635b928e8f67036c21493ca8ecb04948df473181360ffa001c00321851b9600190cc8dc7000cab246c18006561a34bc0032add19760018ce68c9f000c89346078006354a2f2c0032245171e0018d188b3f000ca8e458f800645922b6c0031af915860018d4a8abf000c69a453d8006361a22dc00316ed10160018896879b000c39843b5800650621d2c00318210c6e0018c2885f7000ca3042f580064462163c003281d08c600185c68457000c8d141978006157a013c003004d03d6896854d07fd034689b800b2515015609391f0805b159429e9298805700ac59f8dd280570fb41f08f8e80030344015800118c230ac61a830d0cca3172015c02b0b6a034400280f504aa00b40cb82310b56015452f85f918a9065e01585b501a2001407a825500aa00b427b8347045a01d40f7885681eb01bc02a802b23f216d416380f510f230fc62a8413188503d61158c3080ab0014068800118c219c402a802b01ea47e40cb40f598c200ac00086710ada1994305861101ea16e43e79139000a30c46138fff18a1065e61f83db188500b6001800118c219c401591f90d221a3c17a819705f6465c0168c3085f700ac63080010cca03d4068833f0ce215b4002834d05fe16e43e7910b05f645fc5348c57187618f4736889f160d0bee63080d1068e0cfc002834d000219c417f835105f6101423c804f077a150c69642fb8056304c534419780060d1c17a834d0002318433881fb06a213f4037922f24ca0ac40cb925f008a0514913808e832f0cfc277806f245e03442028005069a0bfc630802b23f216d427e848b05f618440cb8a6885f70cfc01585b5000a0d441428617291e0f345468a8b075e30ea016c5b5000a0d4419f86030c160a142c48b89005a295217ac00318c203440158001044e1a3c34881fb0452157c33282c701ea0d441a382b105ea16d40028255069a0cfc33882ff09de0c6c884812303b205b4271805505f50c6e068833f000a0d340008c610ce20bfc20286b705f7000c015800123f21a3c34881fb0abe13242da86170afe50640cb8acd1af62a2a17ac5b5000a0954338856d067e13bc0939109080a075c30885b90b12305c3e780452272) (ReplayFast.packedGroup 6 0x7f40fc888511f6233444c836d188239cc1418603121123ee0fc81fd0e3221ec426887503f607e4a7b87fb0e0623ea442cb6316a200440fc801f16fe071c4428b930dfe1fd4a3785e101920a1a5c9c1fd03f22ed45ed80a521ba23ca5bfcb5103f607f400c81f916fe233444c836d188239cc14191a5110a180ca874b7f96c62d440088019103621341ba958316f3227404681fb03f2093c307860d121e020c2198e2296c72d445bc81c716c600440fe81f9003e2dfc19b939696ff2de40e38b63051e07ec0fe82ad03f231bc14386010c0618147e78f571cc63eec08987ea96f3022c1ba930b2b052d8e0fe81f90e32022c5bc81f903fa1c641bf8b63063a0dc45af4b7986b607e45d54b7786b62eca49ec93d0ead1c661ba871896a3223c04785bf11852cfe0f182990d5124260fd8f6903f23d5c0808019024a048c7dd8de312123f3c3008fd50ade46349ab8fae921300bc2b48909016d2506195802a92130f8c9348fae91ab209c7ac88cf9d620a5c74f48bd909a23cc008802329f9019603291fb062a3f5a1dfc3bf011d041e1ad95950716041c889489986ee0efa440c35b23b9218e1b0878c87371acc1cd485988a24e22420c46d23251b8e30282ae89f313e4479455d8c7618dc2a044f9804a022c48484f9063a2e9a27cc6b506b607e46008bab117905ae3ab8d84804b2104270808b06fe00940b58b5f06e20b4427c86b10b7e216227cc08b0d6230020b5c84101161ac418e835b02d618cc495416b86fe009435b816a88bf18cc440416b8d620c741ad854b0022008c2ae83bd02d613e448c892b0dc6118422f90648dc73004467455d8ab2154c2a5855d0a0e1b8c40f485d83fa07fc6298c5506a9216644c888f10a70dc442944f983fe07e491444f189e213e217ec3050cf20bf2420c3231081214e0ff81f905fe2d6c17e4841811621041bf802510a60cac454485386fe0094045835b03f21ac449593dd12312106358835b04a323541c4408b81160944431835d06463fc426d885284a30d74128883b100f1ac43de42518d6e15642a9854b0032157428893fd274a214c37184e110b21ac442e91151281022e403835d06fe07ec045831d04a20af4420883f2352009443186b50eba0e22128c80700220064429808d01063732045c08b0b9e20fa045c01100320944a6f808a966f0d74871869c91df1784ac148d59ef21d52464c6b70d1921c659f8b371cbd16fe2df832b16dd16fe41488c9011e0094484832511aa21c443582c510f6229c4778389185a16fa464c87111922d425bad5250fea2d7636a8baf071123261928c070bd623245a9c4db1fe12cde59b8e4d04ea39425a8c8bd0b9e537c18e85eb180d2c2e16293fa925751dc1c4490186b6518c9f548fb83c6531c35448a791aa0adc47748a582ea1282440c147217d21ee0fd81fd06f6031a438c35706b222f2435c90911160d5c66d482983f6004400c81f90b9e2e4a411c4d70a351d763ae8797092120367778e4704f23bc2047d415011d092e1968b6e822317e4071942e811f092c35c8111011e1abc1bc801900460634397c17b1e3d1b862f98ebd05320a5c75c424b8d720444047837706f207ec0fc886b10e221bc1b386af058a096412587e90d3e17e435487fb2a22322c13a8ce284971fdc3a486a919c60a5c65c411180561ae48dc88b0811f023c19f93d8811f023c35c93d9012a0dbc1b5832d111e008c008816903f220fc44c814f1dae09d476940c781de0aaa047c00921ce023c08880c70022006404840c786de0dac19681fb002207f40fc801f29be0254411866f0c1a031c0918f771f123d4c7b18fd105563abc16c829511b504461b7836b06fe07ec008802303f2044445e888f1082092c12790b30cee1b82088c1fb03f20444196824a8dc307ec0fc8dcb029e3b5c76a8ee500b618043978ee682230dbc1b5883f17721bfc3fa946f005602b635788b0811f0024873836f06d60044011801f0202031c0b4808f015a20fc5a88898811f023c1b78011003e040406381fb03f2093c406860f0221023e08080110032023c370836f0022007c08080c706d60924411c0950c1a07e472f8f89012a3d4c59f866f117a0b647e8480d86de0dac008802303f242cc72f8ee5167e2d4a370c32d29bd0efe0fe81ff06da560cabd835480570094008802300560efc2849289282e05ba1dfc0250d7646e4008802302d20efc2a580110a0e138c9d684f30b030eec24243bf804600440b4854b0aba192c4528899114e3652015c0250a96004400c80230aba00ac1b78169077e138c325808d12560ef45ea808310510efe0118011004a00ac1b781690dc21aec2ac854b0aba16042888b0b275a14cc1df85f116f2240442c814f1101160600c80250d761b84008801f00560dbc0638095065a022c2c0880d01ee040a2c0c0250d7602541968023002205a42a5855d0a1e4ee49ce8b0b077e229444c88a70b0100ae01286bb0dc2152c0088019004615749db808d0056138c270864b02de0ef4495819317aa2d7479b937901062032015c54b0022006400f8b9b01f2032c1dd87ab26f200ac47d882310a621ec40cc36325651b8601286bb0aa6152c0088019004607e41b686e10a124fcc0eb93b902de138c88a808d0776438401588a08dc30094008802302d21b84442480d90322e8c406488586da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d5414b8fc300a21a0404880b79f1602dc6f0429784923d5414b8de109ff069c775429780a2091c048424980d23d9c27f8de125ae08fc05b8f8a821b09247c540b7835606947e1922d1dd501a67bd803d80d23eb405b8de1247a3f340868eb326ae3f5c14b803d0202048c3f58e60807b00f47ce80b71bc201a47d68135808a2dd2086c0b71bc201a47d6803d1f3a48f47e681351f720a549258861021a1c74730873324ce0b0429dc2751fa504d605b8de100d23eb491e8fcd0b2615a409a8e3f1d6504d605b8de100d23eb401e8f9d008a01c473b403d816e378409a8eb30a763ee4093803c8a7704d475980691f5a14ec9ab8fd68a7704d475980b71bc2166429d84031cc200fc09192c117363f3229dc0691f5a02dc6f0807107ce14ea01ec1351d6600f405b8de100d23eb4988926b1f9a3f5c2b787af0e1a44e43e187cf00ca491c78e83eb25f63f0a2b7c26904e655347304135816e37840348fad00e204d47dc8bfd0a7744dc7e64135816e378409a8e6100d215ec7d6413580c202dc6f080691f5a4dc438687c323f6040e9358fd6816f02dc7e681031f3a00bc0348fad026a11f69888eb2826b042409a40b782063e742ba802f00b6164c1f788f70fae02dc7e98fd7044b18147dc410380b601a47d681031f9a08948fd924b1fae4d5c7594225805e1c6c89c9343098a39849338fd2820700bc02d810308fa3acc14a80570db21b5c89c87c3098a08947e9853b24ce4bfc730447d80d24c447d6410388fa3f0c1f981031f7111f60348fad0b4611f478e82a986161a047c54135852a04d42628fd305523f34300860f1fae3ee41f4858c8553164c1f785c10f862daa124c6811f8504d602d870d0e2a1f0c8f691fb2496015c7eb8fcd07d218247dc410380d23eb49888eb3247a4c940818e6104e6212436140698ade04d40348de107ae0f847ce8fc3245a3bac3408de1040f06947c54069826a15bc2ce8069040e3e7401e83d107a63ee47e1876d23c63e2c124871b22724c3c33a8fd8849308945dd830b051e3acc78e806b24b245b2103d28d0add04d62b78069055237841248fb9026a3e7459293251fa6398410387cb0e1904d62b782a91bc209247dc876d16f204d48f18f8a85530aa45cf8fb8855300bc2b78413022a3f5c15486d922722baa5cfc02f0ade2e7c3868ba3898a183c7e94b9f80d21f2e3e191fb0d8718247eb456f80d23f342b487cb0d86378401780b7103615bc7dc46c39f9a1f2c2ce82491f724b2436147cb9f9a16741f183db07aa37847dc8f9d0eda1b0c022808d268601ac3868eb30f862eea361cfcd1cc215bc1f183d507be37847ce8fc30eda00fc0468b1b035e4d14285837508f2075a2b7ce610b3a01a42b78de116d61f0c36185c11d660a3c092809901f201cc3e58f1c96d715a4901456f8ad24a8420ac7c32602492c75942498b3a105475982491f9a15a45ff92c90f9a4c047304249882a3acc0358b6b1cc200fc98081230e1a457c7ce926725863f4c124856f098a09d47c58039040a3bac16c84811fb12dae201928d1f392bae26286011fa51db62ce8129024e39847598273006a2eec5b5871b1f3a44e494687af1f9904d63b68eeb026a4b8c7ec86751f851db6281876d15d646725cdd16d16f3478c5bc4b7f898616cc53b4b799e3a2dde1858f8a96eb01c40464b639d6601d420991371f59163615491951a2901662c681fb022a0fd4209932f1f5a016478e889f1dd6069c92a84b31f85225611c82811ef63d9c8f488951d652d7e9278f1c96bb3bac28187ce96a3069c0d08eeb113e3c7252cc00b225d10362f5840c912f07a40f384e9112d243e02193049213504c4e0427d800a09f241cc357107123ee1b58d6891b7070466f48cf87c22eda442c3e7181121be02d924490bb0c84a6d47e58b1a1f92429c0412599212e2898a58903f141c40f47e1847a1f8229ec3430a79163e062858e85934ae41644845aaaa4082360c3730d8120ee3588a0c904f0d5ca3245778aee5422172c00505c9206e01a9366902f2e54aba42ef800a0bba29ec3510a791b8635e950e85231af4a6c41ff96a2221414881fe85af1b84766829520050a461b6958303fa07e414182910186505416b44f986c61a7a16bc5e103f60b5c46d83630d3e1fa485c87f70d723da4a87886f286e428a16bc1fb10ba0de4a7d82d70c06209c46742d79ed20a5475a429185220db41948b5e852307f40fc836d05060294ac185e115da212c1b1869f0fd242e435c94d903c220ea0ffcb5103fa07e40ff9583215e0dd414881f92b060dd442681fd215e00ac49294f70f6e23ea169c3ad0f590a4627c808b03f22dda0ffc88516a2206c0ff833703fa07e414180a50bc20a44169835d0d3e1fd45ae889285a70aec409835d16e90a460fe81f90e322bb404541ff8bc207f40fc81ff0e32022c57680a505060dc45bb84f883ff17840ff885d06ea0a420ffc1ff03fa0024000881706aa0dd4422429181160d6c0dc85e103f607e4a3780e50fd21fcc18e90a710a62d5427c82d305ae1d2414882931fc2180c7ef4817902e02bc576481b8bc22d4448480a515da2134061881a90bb178400490e703f630ac63082970c06217240dc01100322de440d49098bc22d440fe81f905060dd41b8884d11e651bc3f990a717b523ee48784310a3922165b18b5103f6) (ReplayFast.packedGroup 6 0x1547d6859100a23d9c0168f9d1f86016411c823d1eaa3e2c97187e71dd61f3c3e685030ed62d7a02ccfc3005e3f3402a8fad0b2200b47ce8b7f1bce49747754055848a01460288fd3005e3f340168f9d0ace3dec02a8fad15f63f5c112802f1f9a00b47ce856717fe1f3420184151cc101560348f551ef6010c0168f9d00c23acc02d805900aa39842018fb880c300b47ce802f1f9a159c03087d70205016e03880691eaa01447e98043005e3f340168f9d26ae3f5c92387cd0f86225473084031cee3ee2028c0691eaa010c0178fcd0b2600b47ce85670b761f343e184071cc201447d6805904863dec7c5924b06163acc78e812322d901660178fcd005a3e74aa88bad02463ee47bd8bfd1d6501460168f9d005e3f342c985670b76101c73087cd082a3dea017c02f1ece161c02c8fc30d0201446f092fd1e3a016c775819b1f15016e0288de125fa3c74017853b1ecd01660178f6700a2378402c806d1e3a067429d8eea80b301446f08043012201446f0802f048e3d9a028c05909fe01447c5802f1ece4c6c2c34059821a01460178f67005a3e7462c80511eaa016c02c871b0e3e442c3b781ab1f8606940cf8eeb1e3a04ec90f87171f5a3f648ce85712422115c5a1405b805a02dc7ce4059805e3d9c02d802d1f3a00c402c87630ed21dac36f81ab010a3f0c0cf810102123c7490f8fad233a123c95d405980b23eb408593131e39042e017848080b301447aa802f1ece016c0168f9d0062316c62e830b17523c74147810b0ee21b7c0d581a5010a3f0c7758101009a04ec38b8fd90ae24844229816f05d60be402c81099d6604247bd405980e60164a9b410b805e3d9c185919d02163f4c3008fd71a2a3dea085c02d1f3a3164784843f0f1e1b3c0d584a280a30aa4017c02d1f3a0144120823f1bc23e2c01780b787ae0fb47d68fc3243e067c78e402f83063bac0168f9d00a208ec7aa857504823784018823f1f163dec0fd80b71f5a017440d8e61005e1b6489c84c502163f4c7dc8601075100be0168f9d0062015c0cf802e821700b47ce805104763d547bd82411bc200c45d140b7805a3e7402882411bc200c411f8f8b1ef608ec7aa81f10db21b6c89c8733098a4c3c7e98fd90cde18047ee8fd7070602dc0288f7b04823ee408a810b05320b0a0f8c02d1f3a01441208de100623dec02b847c830701441208de1047e081a08acfb91bc204547bd4051a5d237840288eeb034a06647c5914f1e3901460288fb9005a3e742008fd30c023f5c20b810b805a3e742008fd30c022d8c7eb405180a23f0c33a8fd90c1e3f4c33d857a80a307c46f08051091e475414b85b2816f00b47ce860f1ef6318c7e94051805a3e749748de100a202dc7dc810b07d204c44bb40b780a23acc05b824880a34ba46f0802d1f3a01d423a931d1ef63f5c7aa80511f724c443078fad1fa60f5c02e859718c645c41e2405188ea3f5c2098248805b08146f0802d1f9a01440c18f6680a33dec028802d1f9a08146f082d91bce3c7401e8f550a774c6c5bb42d9805a3f341028de1048f091c2c3420580a200b47e6922d1f860b647aa931b040912061858f6685b301440168fcd245a3f0c2c680691ece01440168fcd245a3f0c14bd14f040b06ac7c54035809e4a2a017cf1d113e3aca016c051009e12047ec8565052e158c01a8de1040a3d54017930f22721f3c016940b1fa61f947eb853b23b20b6229dc3e305b32cf47d6402d840a3d5414b805109023f6401a8de1005e4c3c89c87cf0e261f7c16c845308f200b41fb8fc2840b01442408297063a16d499884790d1100d62b18051009e01bc01a8f550472024201ac5991f86158c14b805109023f642b2859d00a212047ec82d9261e081401a8e6124ce14ec7bd459da2721f3c3e382488b334ca402845639ece01442b184792662161e0348f548ac70a5c18e85b500a21204344429780a212047ec85651f16158c7aa81f926620a5c23c8243046e3f0c7bd8de11ece0fdc39287cd0fa61f0c8f6924b10de3acc5a88e608ac73e2c02880691ece4ca42b1823d1bc201447e185870b1b068478e4587827650cc03c81930a264574239856fa3f212f22b1c0691ece158c6f0805109023f64027856f08f2502c7e9867f0af71a4c7ee456f80a2013c7e181a11e3a1234a19934b00f2150c8a383bd0a2611cc910456380a21f84154c0691ecd0a5e2c3924080a301447bd4245a3f23d9a04ec7cf0fc9016607c81e501390146028913b1ea901461228eb300a23f347758039007a15a47b382971bc2158c7e9857f05521f3c89c93430f5e3984134804b0eca22447dc80591fad0aa66f08fcd0ade0aa47d6456f807a35d47b345639bc200f47b38fcd0072131489c87cf055235d47d642a987c6158a14bc03d1ece3f3415491390f9e35d414b8fac85534d0c3d792bf1cc1091689d8f55007a3d9c7758039048a3f4c26291390f9e01447e68249052f15a42c885b8848b44ec7aa803d1ece01447e68eeb0072091414c8fd70b560a3c2bf83bb0016447a122c03d1ece21847308245049347e47d642458b2215a49338fd3258a1312028ceeb00a23eb491e8de1226e01ec0cc8f1c80a301447598245016e3ee2122c0510a7d02de30484191fad0146028807300d601d478e8de11ece06841548fc280a309247aa8051048e091405b40518492)) (q (ReplayFast.packedGroup 6 0x45e229fc101073e0e8404184c59bae3e4c09a8fa288af14fc26284d90aa6209435b84a319a214dc42a842308ad131629f84a3098a4ff441544c5925a128c2628be310b514fe29f8559110624b425193fd0a9515662ac83b50a1221f426586b72772221a2acc5530ac61562281c50310f9158e1ad81b907461d3c37a93c48ab30e8c41e880903761d2c3818c948aa7128c9fe454b905610cc20ac0db082914fe35b84a30a771ac47e24503898a203a27fc2f5268d13162198456894f1adc22d44a389c6138435886b7073e0e847d784931f3d126ea21956c83970ea40e588e4892f0e8c9dd93ae892729641dc448b8a120dd485481fb03ad12069dd93cc88fb0bd43ce84a088eb1fc43bf841088b71444284853488af0e7c5e19252882b0e8489281e288274c7c20543bf83760e8c266874b077d10061d183a10caa129a1e2c1bb0746139c38590a2877f1e741d443b58d620d740dd83a30e961fec38187570d4e428c187838887530e8c1d0817d09410e962118536872b144c9f2438f841e172c12a431b8a16019c245430b921226ea17dc6af09210be66b68649015a205217ac3a30e950baea0987f30f2e208a16cc1e30e061c1c3bd86e70da2102c08c83d708390b1e03b87e2858709c41378c9103990aa621788c6852f2d6426b8d6684f30d641cd424b892e124c793424996522b32123c04d290509161ba81d884630b14a12422581de0aba104cf271e5a124c7954207840e053c0aa89fc840f27bc0a88ac8840b0b748cd820883ff048ca4641fd8472243a01dc5690b710046008803a83f7004444f41f980221f420f8c0111595000e0088002832f0044535418580221e620c1c0110dc905c600894d4822b0044360410f8022331a086c0110bc9042e00885c6821300442cf41038022163a07ec0110ad902de008845a815b00441da408f80220e92045c0110635021600882fa80cf004417a406580220b1a015c0110461009e0088196804b004401340238bc2482200fd0bb0709006621c8130802300940088019003e008c12581fd03f21c6428a855303f62dbc2e7831d0656093c03285bf11e60b1442e93fb123a2454289844509be0f2c5b340239052009200fc019004a004412580230056249400f8065011620d200fc1fd03f21c6443d801e805700ac0124023804a0044015802280b7183c14240238496249403281fd03f216fc1ba82850bc224ba00fc8a712490066012801103f607e45b785cf049e01fc00c8023031a092c4a0806506560c7402d801f105e23cc42e850b2a5205ec48e81471e3e19cca3c401f8b7e007c435405b90ea222c2df801f980e0dd44774011804a07ec0fc8011011e0db41349583299a07fc6188f7d077e0e3c306824c8023021400f8011004a0d6c0fc805b07161d5ca7b85be80b707fc13485be803f0094015806480230094015884d03fa07e4008826917261bfc3fa806503fe51bc47c88bc802315642a58011003e230c06780670be217ac72f402b92822dba012c0fd015a2274012805b111d0096056889d01fa0094409808b1919009607e80ad113a00ac0fe81f9004a20fc38c888f016e323202bcb110ead00960e380fd015a227401581f9004a016c458888f016e52747a380570eae09e474940fd815a1ac444e40ad8056023c1bc836d269a023c0158379077e09a40ff8c3081170af40ff402b90d207f40fc802b1162040c44e808f011609a41b680a5050a178405681ff15da30c441f8899018603f440941038d6a016c44786b506ba481c811405b86ba07e413481ff125e0e2c2f087572b0653dc1ba883e805700ac44e805b219500ae434855300320094284802b0d6e309445093b923a2445480588a8816f223c44e9571056e204c43d8892811707f40fc9225011d0216045884c80d349b40e94067918602d442640658d5e52da030d3d7282501762178fba80b70ca401540598d623e7a02bc6b5125d015622284dd098101461078c16807b0d743de403b8a160bd4a3c40318c36175430e402f8d6e4ee2016c02f1f9a00b47ce803107aa3eb402885670faa00bc7e6802d1f3a00c41f78de107aa3eb401d8f551ef649ac1f58fc3007a12cc78e80651ece16c458a403d805e3f340168f9d00620fbc6f083d5250a3eb201dc031005a3e740178fcd07ce3ee41ea8fad07de378403888791cc23dec0178fcd005a3e7401883ef1bc20f547d6926b1fae159c97f803d04e61c447b387330b622dcc8f08eb2806301647bd87d323da1f343e180551f5a00b47ce803b1bc200c40178fcd00ae3acc9ab91e11fae16c43658f6680ab01540168f9d00763784018802f1f9a316402e85910c521f9c7e187cf0f9a1f4c885876b23da39b40b88085087e1d3c33f86790ef23f747ec8693193a043c7bd40559f1600ec6f0802d1f3a00bc7e68059033e3c7462c80551f5a06ac1e48fc280b300b47ce802f1f9a159c8ec85bd00a23eb202ac629072901460178fcd0b26091201dc05900a23d9c037805b245e3bac7bd80551f5a00bc7e6802d1f3a1f9c3e7910b00763f6433c86711f164d647ee405b9ef600bc7e680551f5a16440288f67005a3e7411c823d1eaa3e2c02d87e725962d7202dc2391eaa3c74033802f1f9a16440168f9d11ee31643f387cf0f9a442c89c876b09364d0c0c283c5087e398413491e90a7e4c8202cc02f1f9a) (q (ReplayFast.packedGroup 6 0x6c449f81651e16242a0d8c1bb07464bdc2324197826a144c2c981470b32249c1bc819703d624fc0ba84650dde06c22ccc593028e144c09a86b106ba0e243aa87570eb21fdc3c986f108ca24fc0d8817509be4e348fb4465873e0e8c2324593826a02644938593127e1ac41ae854b0712242c3ab8373005242f40e988370d3e030c2cbc5eb11ad0266289839f074230f41bc9019013207ac0c1804b1f2612cc7c745938a2604d42c98197124d164e2858591a8f218cc3588b3685eb0bd43c384208b1f144c0cb458d889a06240ad91ee893f04d443286af026a2194009885f074616342c78591093e20f22c8c809109e0e842898379218208840698587108d163e09a8865073e0e8428d87bb0eee550c42a458d826a0e9c43245878bf24f343c4842088eb0e7c23a95248aeb10a42054535912e146607580e7004913fe358892689430e8c24fc1bb2569004e0c0801288270d5c1928fec88030e7c21a851b1272102a0e5c6ad2a1d004e0e586af00250ed62f584108397004c1d083a309421b3c3dc851a8027004c09a8865039624fa033c0672445072e09a83b5039622321dfc6550302100419082c528090ed609a8b951216142c1cf8413106e0efc21483b5124e4404052840b0ef2105421d8d06882704d45ca890b06c654fc46b85eb0826249c358832508fb438c8b044138a160e7c1d183a122024a241bc80a501721044033877901d61e6c45281e6877f04d45ca890b0a160e7c21483b5124e440494480a508f2102c3bc8c4508290ed609a839f0d62344429188d70eae09143bd8574832f0dbc1bc8196802704d41df847d10ca223424f8013076a20da009c135002613a4277841312162f942a585eb0d5a1ac446b94d9124d104e2299331073e0e8c1b995492362104c3c88465028e0c140e98341069202e49c186068827123c2094013826a0e7c1d18b9911ae17ac5f2890b06e630940ec8147014a11940098410876b114c2478135073e0e8c1da8029082a242c3c8815508c9127e2478453026a0e7c2728f9288fb11f4229848f076911f61d186af2569104e20a83b5826a139462243a98d660e221d2c3a1085e037428c8785083904d61d483a5082606e423e813509960ed209ac2f50f3a04d443e8f3702ea100223ec3a5082606e417a858688270e9409a83a9073e0e8c20981bb08fa1de43be879b0f2a127c28486e1251221f40a384cb08c9127e09a83a907460e8442a883d0996229479b447d893e11f409a839f0812102c2f580a526f2210ca6c883c8827127c23e8135073e10543bc8409081617842f580a526f2210c1b692d129ad0e961d284ff10be0e9409a86e1110e06ec9bc80a508fa0e7c1d1841289ff127c23e8135074a0e840dc82f50f0e107420d80d30be617e4476837722364eda24fc6bb026911f609a86bb08460e942128931093e0e9449885370992142423e8854893f14d42888537099204d41d4839f07460e8423e849f2512051c23287910f36163224fc1cb107911f60dc83b58caa0ed209ac3a9074a04d41d183a11222247c265847d10ee195424f879d0d9e1ff435386ad09fe108c22d945f109d13fe09a83a5123e11f443b83a91222132c1d183a10caa127c36787fd29621e84368841d0bf2034c58388e088fb04d40dd83a5123e0ea448884cb08f910561d1874e876b0e8c1d084fe87530ed409a83a9122e213c09a83a5123e138c488858f10ee06ec9fe881d01b610548eb458f89c62f8a1d4c3b50d760ea428886e1274a216a1d4c58f076a0e8c1d083a910fa220c41e8b9510e6134c0c08b972206128220ac2f50f0d0ea620a858f02fa1aec29b84c909c60ea43d286cf0caa1d1c3fe86ab172e17e44818be111d510562118415087206ec2c7882509a611f60be847c8b1f1aec1da83a510be24ec37084e3110e14dc211841527be20c21dac58f03720e942c8893b125a0ed40e588831e6e05d423e45918d76138c9d2851127be06e41d2839f07460e842c8888710fa203c04184d30e961dcc21683f88b230e941d1874b0e06325447288308b1f06e41d2813507460e84488891f0e961e74269858d8caa127a2c3c70311c90f160bd83c4874b13841d244c58d52105c0f143a5874a143ca2081351222142442793fd103a10cc2c343a58a1e0e9435d8cbe874b0e7c1d284c50d763f147cf939d22a20ee47e7804507ee378a262c4c5074a215460088cb0ae20db435e8825276e359447344c5884646f21d2c50f0d5a32fc1d284c50d5a4e7429b858d087220222c6c39f074610e4412882b16b2054426c8ba0898b1ab41cf939d17da04041cf83a110aa216c04184d90989161e1cf8bec8af706745aa4575814a102a2b8c6bb27bd11f61d183a108f915b604188e888bf42f437b8b5508be49ca02ac50f00a9126627184988acf00042824563a21a106a29fc3c7225e150c00583ba8a070eec40f44a380f644b21dac4d909a624ea09ac4a30ac6159c21c83b510fa140c407883d026a14fa2b3c4a3239d115e3588522826b158c22b84d301061adc1ae81010d6204d42b394970f7a221a2b3c6b10746139c38586d5192a148c4394135873e0e846a28d23026a2ce22b1c51108ae141c251944089030e8c240455986ea42a405e81d7018a07c222bc45709461adc358839f07424194840855387720edc00592f08a970e7c1d194130c7a) (ReplayFast.packedGroup 6 0x26721d0c4270bf23f8a1cfc39300be0e56a6c896a872705344c44365839614720a6c95905ea264c1c989a503960d941cd851d0f6e1bdc85e814c87272f844ce895917b61bdc3db95610a350bd62fc81cb22ad07468b09105170d072e21589aa80bf017c0108992834706ec0e54097863a21b202fc05f012e26240d19017134a0d9cad2409780be07444ce83630346025c3de89a4812f025c0cb89b28347256417a89a506b60e544c4825f034626741c9918325aa0cdc8b98d570ea90e4e3ab8392872b256417a89a506b606ec0d890b90fee481ca35946f05861d220d1c1a312f50bd64ac837706d2509c4c494af03631bd43f4814d9cf651ba02fc1d100be053417a899d134a06c435b89b285eb26744d2835707161d543fb86a90be61d5c85e82f506ea24bc2f086150b9e529217ad161131106c61ab838b0eaa1fdc35490b903c6105c3ed41978d7a1d820a6d01700bd025e1bb825f1aae065a02fc1d1133a20b44ac8361036226941c5875521721fdc85181e30d4e1aa402f859500260d841c587570dee28344978bb516aa174404b814d0ab906c60d889b30d7a3df20d8c1d1133a256417a89a51102283464c82db036256ba17ac6b91ef907465f0803d1349072e85c87f728d61d220d8c4172b29068e1b8825f0416437c5778c16832f1ed45c341838dea1ed43f48bb5262a147209ac6b929b1004e0098369002604d40cb86ff039a060c1d1945f0f6e14740dc874d0fe64c520cbc01303720e8c27341838d5e04d20b2c6590cae009a09ac197026a004c0b2892706b606e41d1874f0dea1d543f492730d3e45842f088d7034622348b98183039a434447880a505b64bbc48541a3826a05944938013074606e43a786f524a620dc3f4819722c2235c3a688010d5217cc240854911e1065e09a816509fd060e009813502ca249c1ad81b907461d3c3a684e70eaa20043858b3f0715059609a8183128a04d400981b90746139c38588e5111a0de409a84c5002606e41b58165072d060e09a8197002606e41d184e703061c2c0f0888c832f04d441b81350746004c0dc874f0dea00a4431890a830704d400981b9074230f411080d311e217e417a41658d5a125a009c197026a004c0b28183111a068c35c892682cb065c09a8183111a059449f80130362242c0d193bd124d068e1d181bb0e961c0c85181a3076906c61cf83a302aa18f42348791037610520c1c135032e059449f88650306072c49381d103aa074c274837506e6235c4858395063e02c441b847b036223c20e8c135032e072c49388650306059449f8013028e074419b834303b213a427683c50d62242c0ad8161082213340f28945014602120e8c147026a065c0e5892702ca24fc432818303a21004485837302b605840ec84e921820efc28c883683a304d40cb84ff0397065c09a88650306059449f83792032440427490c103d604ec0e58147026a065c4328401121605840e8441183a207a21e2c6b10801060e0cb813510ca02940b2893f072a235c06188370306249c1dfc135032e059449f80291712242a0c1c135032e219405e80c50026060c2668944872b04d41cf85eb08221dfc3f89161173a1ab431e890b11f613fa0b2c135032e219428581652512249c1ca883703aa1ac41e24395832e04d400980291216152c09a819710ca142c0b29289124e0c942c84165826a065c1ca888d10ca0e840bd81650d5a1ac4493876111e2038c2fc81df218a10820b2c135032e0e5444681bb10ca059448583630f7a249c35c84810ec223c21cac135032e219424f81651216004c26480b7077e25120e8c1350742034c07e858711e102de0e88163013207ec05b80770729127e09a819710ca142c24f9101124d152e4a284d3126d13161df890a8943144c04281ee893f04d40cb88650a16127c2f5824511ad127e0cb813510ca059448586b108eb24f42914197832e004c26d885488cb1c0c0f0441386ba1ad4824851c88030e7c1d1863d282645dc23441978026065c26884db12610e962fc94ba832f004c26484db032e135c26d892c832f1abc1d1819703761d3c3a587b50ff61c0c262851c832f065c2c7887c832f111428586af0746065c3aa87570fee1d3c85e86a706621a743268633090e058c43e84450a2654ac04c8c0b0109065e5ca88fd1252244204cc513088a142c0df81e92182226c04283472491004e009849f0132065a16ec37527c1026620986af073e0e8c25083a5256a146c19887b7217a1a7461b8c45102e44ec611932901322f1416e8872874b1abc1d2854b08a60e8c95a8465028e11d447a8373073e30dc9a281d2874b0e9423a8916874b1abc1d192b5066240e423a85e10bd623141ba83a52a7e20721d2c401014a43941d288e088eb1abc1d344138d5e11d448284a1110e38ec209891e88eb1abc1d192b50a360cc43db9039217a17842f5869d11a218cc23a8b95127511d6232814718e622aa232c39f0746301428d4197893e004c0cb43c5826a0294061859708e906c61ae86b117e1065e09a8945032e06c423283c51119126e35c910e88cb0c7468641b1826a25140cb8323124d065e09a8197111a06c449383b583760e8c358849a836304d40cb888d03760e7c1d184650b2624fc0d88155121600a441b9019014a030c3a788d70ef20ed22c9d1af08cb04d40cb888d028e)))) (q (q (ReplayFast.packedGroup 6 0x1af41bc94d708d1046606a80ab006e27e490c86f52172046464a8a3e8233486437d877f0dce1bfc05781b905b22acc08c8ca1152d04661bd825f0852139c205843d15ae0eb404183af02322b6c069850709c60aac15884830b5617ec08541c9815e10cc0e442d981ba486405784290df61b9c2088118857f05ec13cc151241d03662da868281ab02ac01b80d501b24de49d880a5028e065c07d827901b60644151c17b1d3109e65168429085654343c3873b0ef6432c9e1840f063a28dc34a90d684e3078c9b9811881b300dc06a8a3f0156036413886ad04f2036c2148c950e061c1c3bd86d1061210742f986a30c3618643e48ad70bc2024c04184091c420f4c3348e1884f314242118ad701b60b6405280b1048a2a5a138ca3f006e09c406d8429278e17cc01b86b70f922b5c04980831c4509c62118ad701b6462c64a827105b22a5c38180a506ea42f48728cb50bc213e456240d9806e035451f8ab301b2458c38386d1096a0c22138cad715b613641d780d7037b4d148ae87f881af3e7c2968f9281ab02ac28480370a221b8406a837b11b22c1c0f580f10916045454b8ac523161ab422d8423274a2b6c058863d0565035605586e10a22142401b8ab308561ab422d842315ae1ca454b8245014a54343c3877b274a102c1d78ada815700dc18882a304f22b7c0148ad3057e02ac4568a0681572b7c358802915a60c941ae831b154652ec2fa85f70902004c0148ad3064a0af41c68757217a0d744a184752b5217a431b87a9058a0efc00982bd071a1d6c37387550da6534406a80d7015609c436381bd0e910c6e0148ad3064a2e04572837b06ba0dd412f8b65085211d4a5d85230bc217cc3ab90e516461dec85e80a5017a005c224840b25be0eb4319831a857f09e41518adf0d622afc01b82bf090310b457142bf80522b4c19282bb01ba0efc369427984f21ad41da803684f309e415182bf062104e6009861f0c721ea4363844102710afe01b8481098a2a5c35784910f761b9c3db90bd0ef61ed488687f706ea0a3c217891b01e62b141b194130d3e1a742f085e30bce439405287ad0746004c31b855d0f521cdc3b382bf0242020c90843a38bee1a942cd841a81e7097c1ba837b0382306c67793bf011e0ac459180f301e20e8c8cc44c58d5e462a24bc4db2b11120624b80368823020c56b43a389de045213cc2a3006e09e43578481098a0ed435783a309222f6c20887b6898b1abc24b92b70576298c4568aab041653dc3fd87570f6e4c5c8b98b411046193418e84c91576127e2e7914a892f1abc1548ab287471bdc3db83a30a35120635783b513f109e6357827928b61abc1da8a9684f327e44ef82bd04f210dc4ff43bf81062b8a151c3bf0d720a8c04a442baa1a1e249e643bf877e0c4471d8037085e1abc5f0851d0f6e1bdc215945917b63fa4547442b8d5e14743db90bd17c20de44f883630d3e17842158469a316277a215cbe10d720db4a6e94a51d2a185220bc3270e1d0efe18883bf006e14a41bc94dd1c76105c21b8a76882f1abc28e87b70dee105c4f48bdb1555105e35782a8877f1ae4a8780370a5210bc35780370a3a1edc37b83bf28aa2f6c54743bf8d5e00dc15489e886230c441df8a4d15be10561ae8806882348745624401a7921ed21e2c90d0a390efe01b8311077e1abc7a143bf8d5e28fc1dac90d05f50e8e26d8ad6872b1ad43ae8cac820f21440838113820a044caa74311806e0e5418883a3202e281a1d1ca4d00522b4c0a794c9241d0c4601b8abf149a00a45698363062233aa1cfc6b927cd0e561ca86af0d72064439743958d7202541968a12862329340dd819129920c8416280571e460a8e1968a7c83e31adc9d2414da7162f7a02bc7030e0a1afc3a19518806f015c35686b1134a07c44c4836d029a256401b8b550dea42e40f08394806f051c0a78151133a26bc1948036829b0534370819712d6064407d899302f6038c74c41f180ae1ac44d281f112b20c444b582a313262f844ce8393829e0cd60bd920e8623053402b86ad0a224e9447d89af274e2672151c1f112b20d9c02b86b1134a1ab42fc91631fee351c381864d0dee42f44bd8e7b065a173ca5586a083e30d9c02b86b1134a0534370819712d6264c0dd80e322c609647fb85f90e0e1c2419a83110e560a8a0e5c42702d7458c07185f927a505364d986af00ad017e326951303c1015e02f896b029a26cc0b589590dc226941ae850900ae26241ba90a903ae031405e81f105ea264a02bc05f12d605344d9816b12b21b844d285110582264c58386dd01e2017c4b5814d136605ac4ac8509022a267437089a500ae148a0b5c1cb134a30044c488ad133a0dc41b28993230605aa1b2c36905eb17e416ac3232975072e0a689b30396017c148896a839730044c441418282072a160c359279a0adc856414d802620b40e8814d134a0d741d08b87084e1ed43db8fe307361fdc85e85f50bee1a9c43f95250c3e15ac2a08737058105365c387b50fee4f344c990170299072e03c8192829b05344c4895903960bd435c8993134a0d943db82d50f810a4e04782b0839725641c9839f134a072c28e82930f6e1f044c982d58dee42f436a918316aa49cc8b9837105b62672149c95906d206e41cd8fe30a3a0a4c3da87b712f61d2437b90bd29ee082c5aa927305aa) (q (ReplayFast.packedGroup 6 0x41c26a84ff1e86284216dc6c302e713543634113885e05cc26f804d05b61114289811306f643042da84bd0a2a10ec2cb865f09610b6e0b9844509be144c089837b218216d425e81090a2a10ec7dd866305b6185a089c04d022505ce2178515087605ca1cad331050d0b6e2f98fe282e701341ca841302da05cc76f86710cfe3edc7c182db158605444f64413809a0e54a7686b2872b0134209816d02e63b7c33d86710cfe081c7db8f8305b610c41ca837b0b6a1b042cc44318a2643041bd8394882701340b686b31dbe136c103439b8a9e150c32c864b0d0505ce0b68fbb0d2a3bb2089c11302e60e2e4cb89a112a6136c2188f7482e705cc1c5835b09b60c8c7f8438b92a20c941ab8b5282e7255445689988227137c08984350b2e14743da87b70f721fdc37b86f10d4e1934a958175243227b419084968227044c21b851d0f6e1f0437b86d524a656b465685cf1391044e1ae84350a3a0e6c3db82bb0dee279c5ed8aa6820f041c20994e302e628cc089838a882727bc20989be820f27f40838a428d8f0bec4fb46c395aa27d4a718ac08b2f0bec4fa4491863a1242185c17521460c2c929859714611b067d08fb307aa0f8c7c880451ba91ace0b68ee11f621a5621b82068d131a2434a83d517ad1a567d283ef1ba51a267c78f9507c6374214dc29b12ae053c4cd466f86ea075a31fc17b114518ae2ec85e9813e0ffa1d4c20b215d013631f804d0bd219bc3158b6509be142c222835d0d121a541d48b868d2b136c4b3468986ba2d044718fed0f6e193418e90bd25be18cc241928b0d1118ae315835d240e0ea428e84311352504c4cc43a98f6a1f045a286d5075119be2c9804d074e17a631f804d0a2a2684218851d0f6e42f42f484df09b610ec7d8463f809a525c1d394970b8e01344d189a1075e10c428a843b1f210e9eaa283a68c5725a45c08962873336141cc8b868c53263c303c427118d17a64d19413132d179627592f28b97059426345c797f221122e0c68305ee1a2a2dfd453110a2f0482345bb817a16ea2dec44b098116ee06280848b7313b4051445184be11422dad1f926ae43c22d9c44b0c61167600e844d2711163e062820d050d12461ae83a888a30dd486a4413a8261fa43f987f521721e5c36a8412880b02f422842e5818a4392169c37509d6113412281d7018a05ba026cf43076a013424887b7217a1dec17284450a162e5426f8245146202941b1869d0c660b4c24142e5886a28f42cb84d71462205c51d8083075e3e7c7c88f931ba219c430882e4809b0ed40264395880a0e545544405921a208a026c40506ea1674062936903a601348a0858e8b3b10142ce459f811a45b403581e88b3b16642c9858f0b3a0aa4558422b86864e0c115459d885e145440b843b1f220ebc2cdc2a9155d1666289837b218207ac0c480fc880b164c24887b7217a0dd41b1869f0bc2101406281d3009a0a1a202c42f06c6144c28e87b7217a504c34f85e122ae0aa42f98ab106f6097c87281eb031210122cbca3d28264414248459386ea142c26f8245016e075a2c8c321161501de03b80248b1f10ac5524587897e4e3c260456d8452093a2aec017001605ba0a0c1410555156698e82ae88a3031401241438c56050c228454b8f8215061ab87348227554c0898bb489ff173cad642fba432441c17d44819636469218dc2c52311046608c8432832714748829160822f1bdc5b040ab81b60374516407580ea1ac4240811700ea00dc055819306ba34443de8a20832700dc0c984f90635064e1bd85110dba07ac0c982c902761fe2262c56b0c7e1f7c1df448180ea1ac403a84c5015600dc35b848124c61d546c244818902284a262c11700ea00dc05586b108d21adc26284f986462c3a262c9d10903173c6c287550eae1fdc85e86a929965492234c5090ab1045e055811700e9004e009855c8893004c364443380261ea2208c0130f89102e0098540877f004c3d3411980261b1a08bc119022e00da1c6cc95287e328208bc11729862a1208bc6b105760d746888cad0eae1d6c06e90bd0dce045c0418a9c863734444ef4119823200dc92980af0df61bfc373877f0fea0c6c64e85e10d6222b49398aab0c662054531431b8576047208bc11f262a045a08cc6b102310b9640a80928233046435b803701f60b945de8a2c85cb1adc15d8cad0eb61b9c0c880dd194a3a6c041929482331ac435b835d006e04644f4850906ea33440eb84c9156e051c191856c82330aec656875b0dce0464652808313fd046685480a5023903561b492b280eb035403a811885b34f3454240f786d64eda03ac0ab00ea0b6401b9219015e1bd407b90b9192a0b92188c61b0b8634b2172d2190df61dfc1728ca114410b965f08a3724321bec3bf80af0d7a0db445d825f063a0b1489f8201285a0a1216cc037243202bc37a90b901ee078490c86f5221a543451640f78d7a14441bc88fb29ae4e94066816d1c8a053c0a88ace80eb02ac07b8074856718f4a8540f7806e10a407b89c301b6325438387050da21d0ca86841f13d21a8c5f0933d13e103de21486bd0a220de4a6b89df0e5202c44f482b3276e0dac4f8863d274a280a03ac0ab0d7a00dc16c89c301b610ac214918b13d24f1c4ef83770be60db445d825f252e46ec13d807521ea03dc8728283001a17bc172933485b3) (ReplayFast.packedGroup 6 0x2e1a1d0c36d074105368b085eb016a05322eed10f068650542cdd1b906de030c38c953d2031013635784270099147ea3a8458898702c4ab443aba20e2e1a1b5c2ed0c2d013602688c72b42130c35c90bd06d645841d594d92372293a1d5c4db14510dae35c836b2a1e0eaa1b5c36b06f253645b891b90a3e27221b5c6f713722ee42cd8a1706d6045e1948116898714743da90b90d72237c851864d02ea177426484c323f20c547b445dd8d7207741d5cfc509be50541d542178bde085a28fc51f0f6e1bdc5dc8f7514fd145e28b83fe8b3726e47ba8a248ad715ac05780b113a915ae692894e8a2f17741aa410786c2041a266c4cd208907fe03581fe874f04041d3446b86b21ba2231c35b1255040e1408102878b06045cb411986f62c8a011c325004611d2026c4270d5e0132059c17508c611ac21e8199098e0f041fc404d878a231c0268701144d02a6939861f176a51bc05980a90bc6179c08c43b384720a1a1d8c3b30762046204bc09707110aa64de8bdb14610a5e28e87b70dee197c0c989d8809b013435a839900990186221859a809b013403086af0552064c4c140618d5e0a5c030851700ce3eea026c297009a54fc3578060852f18a424788dd13ca06e43578b87052e1ed43db87f7221a1d3c37b90bd07462d54939946f029218842b585e3088610ca32fc36917724f1454a462f82a22b0a314c5f90d5e455a306c08503d502661ac8a8c80cf144c2228099181603ac09280668a4b019409745178d5a144c0df84450a16137c00085050132039c07580f50a4a004204cc50b0a26026405f889a80c314d403093cd10021e5ca76851680c32ac455284d700c116e6020812a8a6b144c2c68535017e02e428c808503d114d6289858d0b2e14d404285190b01166e2f384328b2f0dcc0b081d28b0b02c454042a98552064c5404581a1820d0c2dc889a8047008ca5d41a98cce19fc260405b809a016c0d493e6873b00241ce834e8a9700844a7405b809a16040d4805b23721abc2a54581835253640264117a17a045a2adc5f912e11566105870f0ab209340378697017a125a2acc041100a4d022a5c9710042257229cc16d1dd9045e9f6811689ff44ec5bd828489ab08bc9fc85a50c290b5e16b8ebc889717e4582442f848614e414143a78012080c1cec5e129250e6e998959e85f711141cd82fb0119028e13080a287370114020848485f701b403893e4841f083c127405b809a06a49f3805b09be13240d4844b009a0254194832d01261abc0b6842f073a020c6dd405b809a06a404a804d065a0ca40d4836d0a2a024c1cd85c90b8619ac1d3839705f603ec1a1948300b6191a1d3c36d0382144c1bc83a7096312c4260439b865a024c19484d50736111421d86590c3616a491084c30a2654dc32344d588761162024c04905110ed634583b50d1912c698984bc893f067c6d741a98d7201320cac1951b5e373c0d48dd6892f082c6c090de892319142c0448d96364dba22cc61b006217fa225c04d0d72025402686b9065a38ec9f380fb0126145421d86468757147c3da90b903c20eac5154437a3e63362218c66b0c2910be53486cd14e90ed62c2816485a7111416943ab85d628921d3c44b0c5e483401342fb8016479c5ab404d8d5e01320afc7ad21da1022083c2c5029e541202ec3f707d637f2026c05d02be041c026895306d20dc45c387b50f6e1fdc37b90bd279a2ed434f90ed131d059e22284df255901760b3805c82e7023c17c4167820e05cc1d3815f06e201340b382fb12a60e868c18b8a82cf137c12f851306f643042cc8167225105ce1d3810702be05cc4d1804d12a60dc48c187b70a3613544d0417382be10bc08383a7009a1454000843b0b2e05cc28f87b50f6e1bdc1d58fb10cfe0e845a28f82875710ec60d8d6d011e097c1bd919905622c8c2da91290c1a1b021d3c3a702be18a21d3c15f074e10bc28a84df0876166c26d8fb0874f057c1d3898f2afa0d121d3c42f0a2a057c08394ed0b8e10ec2cd8fb11f2219ec7d983ef07aa37547d0809323f246a21d0ca3d163226f21c5c0db01ba289a17cc25f06e24bbc14291290c2a2c6c2ac415f82be0be40838d6d1836023c7a882158c3618642e180ac82bf0eac1c582f9020e097c1da804d042a042430683a722961924222837116f6551c24492ad0506057c2f28b1b0319059e1b88166842b306c6b6808f04be0dc497783a9050a44a458d8215055e0324909848d003a19642ad438b809a041c17c8c1b1ada023c12f83b50a260dec2cc90c121e208549a091290c22183405685b1084e55aa17cc3ab076a041c1c5865905f20e821c5c3b5020e0e841c584138656127a1d0c3b50a2a551421d84271f610be617c838b874225c21c0c445097a01ec8fb405d8a2a10ec02e416796f6059a185c6f724a5044e213841c820f0134083838b084e0134083830b022606e428e87b70dee56148528147014a14743db90bd13324b7ca9286330bc2136c1c084df091244ec14343819336116495a430b92a2044e2a5851c820f10bc083804d02260c2c17dcf4305f626f2185c4df1e8614743db86f724a656b42e789b4820f10bc0268113020e3d447dd867f1f0605b476f84c90a3e1edc85e86f70f6a42e4185819b1e290b6e1ea8fae820f013428a811308763ec416d8f711f621d742488f830702))) (q (ReplayFast.packedGroup 6 0x76e1ba81db0a1607420bcc1c30b3900e601c81788b4f169c73a827716d9169e7f78c39203d166e06d91d68b1b507430b457d9802287a0abc2c5063e055a149d3af2156148a059c0b3052515ee29e85de8ae71734635407380e65302149d2cf05560a4c11c8643060506d6a5081b4832756040c98bef119e2ba22acc3dd20f9152633a83028937022424d449f8336127a089c37b0382097c60d8371022615220a0c3490281149663b93d48a3b151c623451b89be3aaa167c5c90d0509f6167827c8a2b4c0cae14061887e01821b5d36306d5136e2be952489af35249e644d1865618cc2e7855888cf476c02385b8819f033c095426d858a0784136870280c70de435c83970676018a208c5f50bee10420eac14703a90f96233805d87ca01740e543e587ca0fc41f98e0089773efc6ed81a71dc912d67708ecf034236ba24bce1b20e20f7c70544679d963862232c04f077511760a493912961112ea678ad8884f169c013435f801605a20e8d55503a109b61af873b286a1afa135c26d04de09ac7298f8905da3d2220fc2b714c910761628a6c874352c43c483a083ef2a6405a89fa83eb07d40fb874888071af423343458bf20d12200c509005d0ec697291608093170c05680488743109445943998a2618321c0c1890a490d1607193c6862703741b4844a840f081c5aa43018a224eb2175c10909790b6e2e485ef0c39056631e815885b34ebc03a42c38bc217cc35889472a490ad610590df092e2d6c40242658676099469442a98caa01d214bd5312b85068e0d183c6851755548a8861c846f0dcc612815b030a0762102c3590d625692054c535015107be94886a683a34cc414541199ffa04620e5d05721120fb470d41a390ae063a0c9d58117de2c9a0c7c5a923f20aba0c1d02f1cfa100c81e417f880a42a20a6c14d17b505e62b9820482bf563c0d7818e80c34ebc0c0806082a70c8c31f413982721bd20a6c14f0e4d052e0c080748293060432a814a827306e4a2241378c7a5452054c375018602a208bc1911e2d00463578010821b08dc9f740a9a6d22e640e984e902b6146405440fd8c661562059c34906760c02008c3990021018632a941080230184008810d00e902a60f4834b0255018e07792db15e10186008806100c6043480b8629147e11ec27484271732064c54b406380c20044031810d0152074454b40a9aa7e55cc25a8ff280c7004435c950f03223c7c35c9415221e0d0c2cd950f012a018c35c950f09b64a52031c51b1f8a3fcc3db86810be61dec7e7861b0c2a108c2f09475078e4a5416d840880c30044059806100c627e408b84d10a361ed43db90bd233e1fdc077837b283a445a031c011021a0e7c09b406182720184086814d152d018603080ef06f6445c2f9806309a23fca031c91b0306109c5c387f7221a0e8c20d841f0f6e1a9403186f7217a02a40a48b5480c3018407e897f0f6a1edc85c86f711ca558a07ecc01152d018607e806112fd04e61bb86b9074203bc57891b9276e0cec96d411399de023a059c0110166044c09c89f913ca13441a241398d725364086813783a2277a08bc9f915fe26f2089c10d1386072c4f440b3821a004405981130d7253645c387b50f6e1fdc37b8bb905b1044e3038ab2816702cc086cb3b12fd02ce05980fd947e4f240c140b381fa136c059851d148a23fc23240b38f6e1bdc5ed8bb901661edc37b87b5217215ec85140fd8a361edc37b8bdb177256d4059ca2106da045c51b40a7814e0d7490381a3058651ba053c75503625272030c4010551016e25d84b30d0501362f985fb0d56042ca9040118d5e0e64213813702be0134030819300b638ec4c185150a3a1ed43db87bb0f7244343a090bd0dce1ddc37891570be6237c3268011152a0bac544858d014e0c7452985cf1a7a0a5c07880fd021a084418186330d3210ecab340a79182029c0418a92814f135c32886530c9a1e4c289837b036606d40ba817902fe0c4c22e815303de029c22480d30bea04e41d88771022602cc3d840119c76144c1bd844509be2cc425e952b07022a241e0817506420d8c162841d062e1a7406982230c660ad413280108937084412a429786f60ac4a2e8349254a1282030c13700b601840c9804d026e2f8435c805b0a2a14743db86f7217a0a5c90c89d722ae0d8c2f9869f0bc210ec30c4297929a2f6c4c042678c56099c1ff413782be144c23d804c80c3123c14b8453170e064c3da87b7118227643fb910d0dee42f4a2f915706d21a9c1d18b550d3e188c2fa813700c110d62fe94b282bf1abc5c386290936057c02d804d0f6e42f4331843522c2243450d443586ee0dbc8d684350cbd198e3db90bd2af1197e0c98a088757252405a895e82bf1abc0af8b868663097c38c415f921a2e1c1d586290cbe01343db90bd22c2286c1ba80c321ca178434f869906620d8c5189497147a109c3db877b0f6a219c0af426784ce0ab20aec16302ba03a607480ed0049197e357849b8756126c3148663170e1ed43db87f70dee42f498b864d0cbe45844db465fa7d62ee432f8a1f09be104c5044663943630044de449b809a0eac3148b8705531edc48686f7137a487415443ab809a0ddc24d83aa8cbf2f6c5dc8a1883070da40c143ab8d5e01341d0839f0c5207444db43a197c230041d0862914320eac5ed46298802) (q (ReplayFast.packedGroup 6 0x1eba409c6b10ed11f5e3eb87a0901f05443ae480d815e02c40d2447d86b21ac423e47c58f8a1a5a404c6b10e690e063a1871b29c61e9a17fc513070207a2101cad7040627d2165c3710596190c17f48058fce0f6c71247e7892e15641f883d91c1d15661fa83f30ab11f96374803d0f6d125e24b907107ee0f84839424b849640da2dfc337253d166e2cd85bf110a2d1a3c8cf1b0f22376a1c8cba507211e460cc8ee48e3b3c640cc8ee2860b4cc4182857f2415117622e87a68be306ac78b44b58d9a1c3a0cec4b5033a06640d38f16833b375c0ce8dbc8b3716fc2cd83e907a2383a2cdce0107ba412a2abc519250d13ce222844d02dd133632490be89971c045b4859c892319549e0447b8eca21743cc439d89961d921cac32b0d15072623d84e917310566aaa8394826f04dc26681a503920e7426484e109c628840ac8a1e873b072450e86b7034a053c16893fd12be03342618e451cb605b4269939d1441072635b82d10392138c28393a5273a4ff4279807502fa0e7410f891323b612421cec0cd034a3c5c72484d3015e2f2a0e4c1a5029e0b440b681c9153605ec1908ecf032251341ce420382fa483a0e4cb7d234104de0d28203026e13249fe851103e2155c09b82d102da06940a780cd039213644568a948aaf144409b84c9034a053c1688f37275a1aec0ba816d019a46e40498195063a072426c839d930e020c9af41c98aae261209bc1a5073a133427084e3115a04dc2cd86bb2372295452b81c912dd166e3d58f370d7613848dc843901ce086c8f59558826f06e454b8a95026e51143c8453b8872260a266c1a5040713341018735115a06921cec1a5029e0b44770816d073a14440f8439d834a0e74266c6b9099722b439a439d840614ec39a4203a3721c8a0dbc0411a8248ba0d2c71d036e26dc288839d05a2069410189d90d7a14cc9ef8507129a276c4ee816d09b2020c0aa91b9012636da101c6b10e3a06dc4db85110d6e080a0d2c71d09c20e7426589dd034a1ab426689de8997138c38e41a5899606944ec4203a74a0e74168820313b90e7638e86b7073a2764265c71d0d6206dc4db8511274a277426589df09c2276c26c8fc489971ac4a4f439d93ae06dc4db871d067b1aec47d420382da53920dbc71d0d6e1c7410189df273a27740db894d03ba036c270894d13b6020c26c8dd7052e3aaa101c1b7129a239438386d10b36276a0dbc71d087214dc10181b713bd08666a785f08407513438e41b78e3a05f447287050d9e138c4ee84cb13b5069638e86bd2372271a076c5511b7a069476740538012014c0768203069e06dc35e85eb0e7506de19e93b681db03b40298b09038606fc0e2802529d25672029c1c30382014a076c1c303820864029c0e901da06dc029804728f60e465e38b0103322fd210cc33d06ee0e441ce80090bc2070c0df832921ea002cace821902d2080c4a5896f12e6053ca3e880c8fc31af49db47df8d7246e434b47db86420b1431e90f28faf16442ce47d590ba1d8a3e9c5790afe18723e8c33919e51f3e3cb83af0f6115a6358871a807715a415b8ccf007516ee2fc845c81f30dd423490a903ae16ec05e855d01f24a1a13cc17d04f1004600894e688970044225441d8022107220fc011083d07de00881f68493004412447cd802253223e5c0112a691f1e00894d28f8b004466547c38022234a3e0c01110651eee00889948f73004454347b7802228ba3dac011134d1ec60088ae48f5f004457047ad802226c23d4c01114951e9e0088adc8f43004455e479980222a8a3cbc01115c51e4e0088a4c8f1f0044503478980222b7a3c3c01111111e160088a468ee700444e24771802228e23b7c01114811db6008896c8ed70044491476980222b623b3c011120d1d960088a908ec700444cf475d80222b423a6c01115a51d0e0088ac68e7700444c547378022288a39ac01115311cce0088aa08e5f00444574727802229f2392c01114c91c8e0088a5a8e3f004450a471d8022278238dc01113f51c660088a008e2f00444f9471580222812389c01112b51c460088a7a8e1f00444e9470d802229e2380c01113d51bbe0088abe8dd3004455a46e5802224d2370c01113591b7e0088acc8dbb004455c46db80222a7a36cc5892a5202940a395b28daf0cac38740698016005c03482448da710a421289548bdf17bca8046cd8d62455229ec08f0a7a0ac2365c68f0d22009a364c0af0162271a363c33725a11b0e0389114899710fc26589208d8348f47c046b58a123092359c01114d91abe00894c314450f960088a990e522ad20e5c0111a7101761f2805d0d5e072c1f490608d5f0fd482a46a58d4a004469846a58022269c4c582b713291a6620282828d2f00444be4695802229ca331cc7b004d197e35893ae88d70af423591608ca31c0c38390bd0da2542ca65830880530044014463fa5ca1a72317d28703d60cdc68f402386c6008a314c5f325b9188e14980748823217403a409d88220272130c26112d11836071894e8a4b06ec292458981b609c2142c1e102f6371a130c0dd1455032614282870b12098402580c88c0f00c41da45df8c5e17760a7815513ed056621f815884bb1c0c9ea4063a392018a003c7230e92001c12e45cd828e562a0e8d34503a116e61ab95aa80bb132402e45a98d7217722cec0111559) (ReplayFast.packedGroup 6 0x6c3b480998d7246e43864055983635b40b9401b8d62015400d8099082a344450e4099803604e420a896680371ac402a81390132006c4c282c11322047428488d9160e03c408a899901fb0c9423e401b80aa006c45f8a8301fa047635880550272026435b80cd105a398a07ec0550132144428488d9160e03c408a8a8b171207c454d401b8d62006c3ab86f728aa085409c87550fee0b64200809880ab1ac402a4061865e373a02ac061049208541ae8055027236143ad86e70f7a283c04c837f08d242a4aaf80a5023a297a030c0610492085419185cf065603f459b40618492085403080990d6e0d7409c8d850f7a1d5451987f719a24ebc2708074849313e402a40f986161d5a030c6b100c2015407c8249117e28a2124c061115a08545c080f91486148c3ab90bd06ea026412f84ff25be18cc35b93aa81f3148c3aa90b9192a0152030c6b10272188c1688139013201845b482150a1203e2030c59316d2085202ac13901320d743588061115a2e04291821513521d543fb805512ce11a412440558a461d543fb832510721a9c02a8b1684934f344c8406182721ac41ae806104921ef44b342498492085409c86b101323614191875708be179a124c1390d620d7404c846905ea2642030c13913321ac404c80750d6e10544b38249042a33445ca84c900c226a2124c1391042039209cc139289a026209cc09927fa026421c86b7027251cc161852e8273105453b809909c61adc21c8a0f14ea116c1ae821502724f1204cc6b10c7e0264124837f0dc200a429187550fee206c1ab82930f2e144c9e694bb0ba21b7435385f309be11141bd864d097a47e48788d110db5026637286b10da6094419180e5042a088429a86dd0dbe4f342c888030f5e1b54a9f80990db5039619186b106ba0392128c6b106ba1e5c19182508da71ac431fc35d0f7a1e1202ac1750c9a015403a463ba566268231bd11115ad13d628384e309ea2cb2297c4390f9113d6275909a89870f1c2a7854d093d0eae26183aa893f44bc00a801710b103b62a8849f01d90be627a8532802300444078716842b08544fa8637042a27d438c852f05f226fa297c52f030e27fa297c71909c214ba2b0d3311d7514be29789bf042a27d42b087190d7a18ec0f087070da20db44aa950d276e279a31dc955137e0e340d24561842a15844fa452f842a27d429786378d5a46e44e645618ae21c62297c21513ea1c6417cc2f9060227f217cc21513ea1c642c8833d13dd085610a86b106ba0c8c0f742158c6e255410a88bf13cd085638c8415137e08541bd832309c21934358850f0c6e25541ae94bb0be61adc68889db21e247e4414421593fe1ac410a8187137d0856358863712aa10ac4f3863b0e3214444ff86b7042a0be429742158e321adc358863712aa10ac4f3837b0da6070431d89ff13fa10fc10a82f985f20a4c4f742f984be0dec0e086b106ba0dc460d8cef011e195431f90f105f207bc3198b830c1e340210ac7190d6e00046b182db042a1d3c2a7855519ee15844f7463b8c6e2554a6181a48c6f1ac438c835d007a26fc9d182f513cd18861dd94890771081e0e382068bcf26a448089548ba31da43d785d1171209222e8c7690f5e2054409853512021c62262c4350a7910ce27392df0c4210ca221d3cd0f6d10ce221863b086511769f886c68093173c024436188ba0d8409a871306d21f043da83230d6203964568463120252ec0f780e50c3e174432984c488bb1cec38987df0f6a0c8c45686b10d9a03943b18277003d0d863b6871306d21f7c40387b486331c6c60087348067007c0548333172a14d41b08319063a1f1c19185cf0f4e00cc22e80610be61ab430a84e528ea0a32199c35d06ce1cd218cc01f0a6a02a45ca83610bce1ac40c087a7087e052432a879d0f4a1d1c18c83330e95179e3af838787621cd21b0c78924f61e6200fc0290f6a0c8c1ae8361003e1db21b0c0290f6a0c8c1ae86b10ebe0e1c03a87550eae144c3fb90bd279a1eec1bd859921824584a04873b0bc24da412f912886b70d843a1835b0e2d0d861ab83610e35037606d80dd0f6d178e7298f89080e3dfa2c0c6c70555085616d808f042915663a182bd0ec9028605083548397072c34a418581d6144c0f48189030a16040958089010903ae28980eb25d5112e87d8106877f1cdc71d81a4874704dc3b2438183761d2412b94be85cb1e243b4844b2765001e003850b0f4e1ed401487430c7a0554162836306420b8c39f878128961e243ed85eb0e6a0dd439c910d2172178464a876f2a1a1ba41728598800f001c38d83690f6a1e3437c873d0df61dfc05780290e8632743498106800f001c3c485590e360da43da878d1ef21bd2003c5590f6a123c38d836903721dac01483810e86114c057878d18022bb437a86ff0bc6179c3fb910d0fea1a7431b84290856139c1d182c50026001c1df438180520e022acc50b0f6a00a4412418f831e0f2a24bc4970fce15644028e0c906b44ac89648339e26066476e446f82da11bc9d0483182da06522afc6cb0abd177e8b0876482330dec1ba8451023202b2281c82f0a0517762ef85dd13d920be40f804f217d20b64068bca905702d44c3448b8a12122c6944829a4c214ca412c7430b221e9a411c5cf012520762e185c90d95206e36f83250ed1205636f87691712))))) (q (q (q (ReplayFast.packedGroup 6 0xfb400d43e787de006a1f1c3eb00350f861f4801a87bf0f9c00d43dd87e6006a1edc4d300350f661f1801a87af0f8400d43d587be006a1e9c3dd00350f461ed801a87870f6400d43af87ae006a1d0c3d500350e6e1e9801a871b0f4400d437f87ee006a1b0c3f500350d7e1f8801a86af14ec39a406986ea01a2132c25f04c905669a28158828712dc0a142678af245d2026c5fd0099027e04f826686531b2c32e410f8d96043a18dc5090ff201043ec4313802e0d7a185c76f0e860e4c38d43098e861e9c18d871a85cb109400d42d9883e1c8a161c4d900350aa632b85bc84f3145c28242778a1e20a2041c0830035095e216801a84a304749ab861a84930224043802481d303a4157423785e64d8207fc00f002e024200ec01d002e03fa02ec05d0035089627d844d01460092110cdd9042b07f418142118afe45d2103c3c3003507c610381f10052035409a8770840f00a45a6876483e300a4103874283930dec89588350346478459041938afa27020abc5a714a505062fe85c528cd044e65781131cca09d4746411384e609dc7f540ef896a1a52063c16d028902cea5d871a80f7125c00d40738fa60ef2031c06302ae044c11080ef15e24ae410d80b306f603bc578822102ae050406390c109ee13a40e08373184a2e5411b835506960e6c03d807302621824067c689003502ce067834b0165055e9d18af102ea08840c986b127462bc40ba822102ae03bc9d18221039211ec1918af102ea0852063c0ef15e205d411093a3063a07c406381c9042211ec10ac3b10e9a458416287e90fee1d043548629062d08469d1822115e205d40f886b103271d0c3c483c50caa1d143d182e4818f07c41108af12746064c10d92b906f603bc0ba8157018e033c00d91170be61ac41d0878882af055c1018b69040f1d9c07242038e8621743c441578e2e1c6c0ab878e83e30cac0c9d3a306f603bc86084e904422bc419781f1184a2e5411b834b00f601cc09886090036205c2728192818f4e8c1bd80ef218213a45788221065608f41a58225018e17cc12b833b04be075c199856903721ac43a187510f1102ce077837b04060cac21a92cf0a7a190c0594203a3d62bc20f8c0ef04364ae408991eb019d05de39780e50e1d04762cd801a820f064c00d40f18052007a04cc3af0035007e07887df020e0d8404c8b950f5a1ed41ae801f0f7a1a943b686970b9e0cac08e8599293e00da08ec597042200fc12a41078f6a0d7404c8361003e1ef43b680f30f8a361404c83610f6a0d743ab90bd09a21a7204cc09901e31f7c35887b481331f7c3da80990f5a2e043b140998fbe1ed43b1832506ae1f0422980990eda06ec41c83890eaa1d5c36a90b90fee42f435390a3297605dc2ca85f50865026607883610b26026203bc09f00ed03c63ea803681331f7c3da873b01fa1d8a02ac6b923721c7a00dc0f1042a0da404c801b0ed2015408e80f1042a1adc9d285110c7628ea02ac09900360154078821515aa06e45ac86ff0c6d015604c801b023a2684078821500aa2d34549405581e2085404c801b06d22b5408e81f102a24f1437d86f90efe1cf408394e3170a2b042f0801b01321da407886b700a9041e00d8099023a268407882150d5a1efc64e85e10d2601540838ac083e3006c04c80f1042a04744d08313155d047604c801b040628ec0f8811d15ad080e04c801b0ed2144421c820309322b52101c09900361da49d18aaf03e216ec56b41f180360264a268768823b123c0788215003602643b484390d6e080cad88279028e2b0427a8ad4813307c408e809901e2085435d8249040e138c90c81f101324f7c4cc4249823a03c45ed821483e34f0c04c411d813204740f8939b14d107c604c86f521720924472879b067a07c42718149148507c637c8795067a07c419486bb0d1a0cf42e78a0e83e303c410a86330c9207c2124cb7d0492094404c86bb023a46e453442518132138437a910d067a2f842b88a292a1a259a124c0990d7646e453b41f1a7d2290a09cc4b10d1504760788215058a026435e82d10df21cf40a78321020e4704319811d0d2614e400086bd05a203c428384e327be104428790bf105e140c0b4854502f1047604c86bd023a46e453a411d81321af437d877f0dea42e418084e327be0784078821512ce04560578c9c822353aca7a40f1823a04440788115003626842148aaf0bf25434215827f0da21ab451d87ff19a2138415486aa822b006c088811d087203c4557944d0d6e4ff42718ad708b62b5421f8a3b02fa1492078c01b0222047407893a3147606eca2693fd09c62b5c56a88e50e1618da078c111023a006c4d0850901e22a4c1ba846904be28ec27f81bb192a036c381870b0e9610f435b81150a1e18dc56a84e31662120c56086330ca2173c5374115823a006c35b8469147606ec284802f0c6e4e9456a40f1803604444d080f1071a28ea078c01b08520474284851111b22c1c0789591231604543568ac1274a5122088ce3b023a1af408891b9141d04460f8811d0272142435e81110bf209fca14807483e3047486581391c760dbc3f080fb0d7a4de40528a291322036c64a8eb50e061c1c3bd86d1061217cc351802d193a178421841739d42122c7864139823a10e49d881471c76142435e8537012a507c264831d252a46e44518a0e823b) (ReplayFast.packedGroup 6 0x1296008808308720a6a235cdd90a62375a210cf9f1f8a0fa46f143ef9f3e3eec1c68fae849309241f78f95071a3e921f7c3df07a23e3a194c0c3042e0ca2010c71f0d620084392413989d213ac09c43599f023dfc1d08f86852702643d3420598021ee2059c26f0e360d7401d87730a061ef201dc26f0ad202cc03187010bf209bc38d93cd0e1e0d6414987ff0da21fec85e8205034a00ec38b9413058a1c5442e878f0a2603ac22284df16ce0f0420d84210846034c17f403b8b9e0b44105832b2352521c12a87ed0b16410c01d8fe686b309bc191871a852702cc0318701279a200c36a826f22921c6a111c20707b61292059c26f0ad2007c014835b0e2e08140d2871b117e1c04149831f0a461e3c0f780b30eaa1d5c32685f3217242f41f7941306f6144c38a90f109be088c8fb8175104d0816137871b06b208143b9435984de1c6c191826f0e3611ac00f80630e020adc1ac8bb10a0709bc2b4446b84de15a4014871704de1c6c18f846a899b19ac33b85c90b66023a13ad03b20560e84818426fa3921c3a136c4270e3509ae5dc9395084d072e0e5876f003e036c75095310106570c6e641cb803e072c266876f04d61ab42e7843b0c3909ae003801f01e2059c0dd855904d618cc31e87a703761cd42ac8203236e09b2135c1cb0ab20d8c39a850304d63f4413a826f0a7109ae2ac86731f1209ac13a8539858a1bb2281cfdb247617f42fd810b1049133600f82bd082a1cda177c1f10e2d09ee2aa9365241909267d08f9107423eca086ce23075e41ea029c37704be0db48dd88cd04f6014ca9890e505060bbc08640c7a1be031c12444959bde0ebc80643f587ae0e6c6f543f387ea0fcc1d083e3202511768e4809282233b7c0888e5888b71a5420a871e86070cbc7b5411986f62c3412f837502324392178c0ad0cc5059e19183210e85055e1d680a50ae9045608a871b0ad211d438b411583e22f6c37d877f0229032612b853d0192020c6ea40f3a35619fc22d40c98b2a1adc29e85970b2a03cc271832f01921924080807507b6020c2c081811c52461410d8dc28193138caa386490a0e04042668445292e059c281803505e24dfc06486b70227185440681ce81e71654041853d01e61adc3588de281e703cc2ca80830a7a04040898a5d02b2055c270853882af044c079810100ea29740ac80830a7a0c0c9e7937519ad044e2cb80f3065e020c29e810102ae01d40d18303268a171c89d955502250c0e10380991bf5055e2ca80f308ba020c29e84e102ae056429c4157810614e49a2913b2aaa055a079c597065e16542118083060612540798a7088bb165c19785950846020c18182c3092a1664079c2bd08ba295c07983750db20ad22ccc2c314e1165e18180830a7a373a2cac101087515f67c08f8307a6373a181c5710f8e0c7429e85950afa19242c0913b060600d446445818106040440f807507b6375a2bec595010615f42b8831d0a7a55dc2c04595810615f42b887c7063a14f4271957714e202646e8458194e214e616185388afb0e0c3e3853d01061adc6f1457186460c84533453d8202024a29dce3107c6382229cc0991bfd14c61f18dd08a5f450419b91168a4b1b8c12f85808a2f366c6ce839b1b3d13ee27d8ec11d8a0e8476444fb89f63afc1f18ec689f70e6c1ea8ec289f338ac71883d51c2d13d6103807489db374c1cd8dd089b3136427683e907ae0dfc75f91371d8513b676083e7075e3b2489b8ec489b34c9490b8543225a136476483d91d8913661eb837f1d8d134e2698e911d160e6c74144d389a63a041d08e8889a70f541f18e7e84a3499c12844d19c0e0e3470a44b7a0ba41e41d78e20896b3ecc1f38f908963384c1c68e1e89333a9c1ec8eac892f3e6c7d583a11f95125653882bb14c101de283844527ca01dc282429385261c5a248c3bd07f5123e6de849d1ba5122e03f85cf04aa4cc42458f95075e3e92245c3d907ce3e3a23ece5707b23972089ca53040e044a22fc2071c1911764e780af0d9910fe94288570261092e1038490841308241259033093a40fa125c495049510ce6e78f8503423c3a150c25927aa1cb4150441f8126020c6cc42d58d1a1a2c20f861a85970da435087e90fe642e48538b5903c20ad615a8a3d2392284215ac19312d20ad4a618a1e856b0ad42f08a11032625a43588475125e28d415d832b2352082c515822905950ad6508835d0b9e1ea435b86150be61ac416a41938326287c3d493f313820ad451e86bd0865064e3d486b70866064c51e4433a3722842165c2cb0159064e358826903261ac48b087e90fee4f3451587a908721adc2008a490346081c172907a856b1ac415a8b6914690ad635882b50fea49cca3786330bc210cc36680a525a62842219c31d116a284215ac6b10daa1bfc8b98bb5063a029415a8a1088630da41b381a4885b4f343d041b383020f6c0d9442b8d621e9a213c0b50bd6103a167c5fb0bfa023c08582ce884b14cc3058530883f18942134411868650ec36343fb87f63e947de839b1f290ff67e28f9f07c63f3a1fdc3fb07aa0f8c7c743fb9f460e847c943f989d617949c78bbe87ef01141dc850729dd0be627682f887eb403c80a839b20390fce80683d520110fc61a1833708b90fbe64a877280370fe400d43ed87fa006a1f5c3fb00350206040801a87d3)) (q (ReplayFast.packedGroup 6 0x18c87882af034603a41a091e12556153c05e84df2a7e0c2c3588420817b192c02d8683287213240a380bd056e1e9c0a982b4817b02f43a1401d8bc2002417684390256478442b92ab0a9e007428c80e7109606241cc84df068250e40a3827d085608dc15bc3630fb509f63eb84db104909e6374816b0edd08de358874284570b5c26586e8803b0df400e827c83ff07cc21c8127025207fc1b6842f012907fe04485ef07760f2c2a6854f250a4e3c0c7923d00fe47e48d481fb03fe13a4256851317320c2c35883fc83ff07fc34184df045508c60bd876e845723540b987a10b3a18f47cd41ff863a192c33c953f23ee02cc0ba88d526ba16720fdc24d076a545c34241f3887218440f98129011217bc96982870776090c36390e902ce178a0f9c6130c2247e421c824f1a12094c89d832d03e604948f0885725561b1c5868673041a1ab433f81fb06ea54fc5cc81d30ba617920fdc31d01660d6c0fd91db091203cc18441f3825647e415786ad0c263424129824f041a0cb418e913b0872030c05d80b306b607cc33f86670ce607ec2338085091203cc18541fb8bca06740b68237090507ce9ba912f062619fc0ce41e584d20ebc1f383e903ca01fc1d681f303f647e406741fb80fe0404129867f203a3fec5f4909683e7040484e9025210a2fa48fc900083cb182c3049099210a0f245c891f91e8a427c18a9000835704a40e9417381321e820b0d36f03e5045e3c487430dd2081c5ed85f90ac61bd207ec4e5077a041a079c3890eaa1fdc480842c817f1e4c03182c10ddd02f61ae809d0d6202f43de8770817b018c17a859c813b007c05e80f1017e1d743b3874305de000c0b3835d0d620e2459b85cf0eae1d6c3ac86390c6a42f43bb86f12a4a52ec2f0809d03de17cc30b842301060b0c0da846107d902fe05e80bf115a02cc00185cf0d62008e21d8022817f03c405e87a7104a18f40b3836302aa0b14171873f0de61ce43fb87db0bc21ab400f91c10ad2000c91d85f30d56020c16181b4817b03c405e87430f4e18f41b181550ede059c0f082c52a0d02f605e84150ee102f620a8b89056902a63e6811681430b0c1ed87b081371bbc3d08e690f6d01862ce82b70ec900ce050827880334f0c00f40038032000c07880a903fe00ca00cc0030d6a056c0b0801900061ad40ad837326ee38ec16e80bf0136101405e8061250e034c0798f6b1b9a067c0b940f3819202e478781810c5101862348e3b03f601e403080c901723a8c7ad829512e102e6191897480c30b746e6808300c1026e05f82dd00061ad40b0837326ee142471d81bf017218bc06582c91ed630c46e6809b03561a6a05fc00301e60b741b99377017e18bc20082c8817f1ad417982e705ee05840ad8b9506e64ddc28880bd045642bc31183050a1206fc200860f0bda033c24f854f078d006629a85190aae4d6c00c4003800602fc041810105ba38ec0648dcc817f38ec00180c901f9000e00180be81fb1f2c18140bf9c760cbc2b88f6a80c318dc00f40038c8638ec001801f12ea25cc03080b917121ac44bc885d0b2601d205cca5d237e2c1a030ce3b0006190c06280fc8007190c06181ff0006129c0f640038c86030c030807f017e07fc05c8003094e4a1a001c50903ae000c0f2801883ff018c0ff40618c861944061806300c207fe16c823080c338ec28481ff00c1194671d801f05ba01862b880608c8738ec32186512152197407ec96f12ea03f44b9465d8ca2190c16e8e3b0192020c6e646519c76190c00f80c90876095c7b846439c76018c32180a90f9608c416c83028c87144428493770ff2226c19b80e700060104a0641ff83fe04a40f692870ea6075a253c125094d188e2848347067e000c0eb45678c46159a317c5090a2218ba31fcdf320520f64816463ba00a37a41ec900685bb0b740368853291a1fe216ec511250e07ac0358337267500ce71d8032846338ec34a40a99c7654fc16e814701521f2c35987110f3e08c231bce3b27e625d419184690b2e25c2314c401006d1896304926b1f2e3f1c1d08fa6821b043482f44ed89da0fa41eb8f8e8acf189482c4495892a404a295c6ad0a56159a312d075075e3872311c623071a0f4c7014623a09a0f8470845fb81320b947c845e78b9e09222e8c46508fe171e2a183ff0b8b005489640d19f7e376c1bf83e907ae3f1c7cb80d11f4d16f66e883df1bb116ee76f8ee306c236ba2d9c5bb0b660f841ef8df88b7740ac6fb83e72075169e6e785a71f0516ce6f983612059169e1f08f7e8b370f847ca45999e7e0f84799459786ba1ac45d845958b2a389a2a4c6810a9116561e9907e8b17041c8c2853c8b0316041c683d31c11160670b83e120a5129625290771c3e0ebc82d4575a11e0f84716455987be0f9c70e453d8a7a15641ea83d91c4d1566708837f20fd14f6716909507ae420a29ccde31f3e0ebc7d745319c6e421c1d7906e896b12d47138e0307c638b225ac4b520c60dfc83344b587ce0fa484a40a181421412258c4b11c22389c1cd8e02896312c483183d7209912c61f483af20fd1296252904f07a63812252c3e109610ffe2a283fe851712d46ea411382261adc0084113851608cc8a884a51bb2004421c829b002214c429681128a6312941db85430772002c119912d0a07375c1ea8dd2822755548a881590225) (q (ReplayFast.packedGroup 6 0x306080835706660282030c4390122026c03084d70dd1018604d843900d2007416082050bd64584059892f0fea2e542a08060814f1fd436a87e921724c1c0f0876e813710e4211801d00d20244031809b018202cc0639161014e1fc43bf826c818f108c031809b0666040406340c18872108c00e80690122018c04d833302020304063c7bd06ad030603485eb22c21fc43bf80bd8a16108c204840f075a029491181d902ba0cdc19d812b05621814312409b86661dbc04d8737016617ac8b08b950fde1fc43fa87710e7a1dfc36a831f058a103c2dc80a504e60b7c91140918872007421180910182018c04d80bc8183024421c801d0846030439b87b9279a17e43ff93c70da2034c20d8c3d040e1e62060c0910872108c8b087f10efe1fa43fb84431c76109c1374091887201a400e842303ba030409680a5202e02442f5938522c1030621c801d084609bc0ee8c01012203043f4839317c2177a060c377086252ba04dd3870e6d01a604d80630872007403480c10e661cdc80b82bf04dd030604d8439084601a48b087f10efe109c05ed0170165026e211801d087201a404d8e3b04de02f43dc8173018102f69e685f90ff64f1c3bd80d3084e30f405e40c1816a103204dc4390846007404d80918e6e0d143dc406988720074080809100c60ccc034835701431ef439b406988720244031801d0666108c05087bd052601a2050c42303260264034409b8bd645843f487f10fee1dfc21680990811024621c801d02020ccc21180a101220d5c3e187330f721ef407283230b221cdc0d285970a6a0182048c09122c2026404d40a1803a10e421180a1017a02462f58090817b1ee405e87988143007421c80a0817b17e412540a18f9e02641d88732813743ac21640918666500a034d1610bd65002010c6b1050a1dba00ec09100420074093812903fa53cc297401d80d210e404d80b3003a02841b880bb8d2a22b435940a180d210e404d809104be00848fc801d09fe033c30790e5014a1f1c077409b8122097c01091f906ea133c19884ff0c1e07f40674091803a00848fc9399045a08bc661800b0a860eec0674069804200748fc86b927ce4e641168cc309aa002c8c280ce80430084a0a802106da02f4094801d08224f62010c0bd003a008421c87cb01fe049c05d832f1ed601a48e18f5b1d463c3c14a80c080d3008400e8069017a04a409380bb0872024402191eb07e2079a048c2870c0a18443cf822a804302f4093801d004203fc0489341068643040f3851326b5024621c8021017a04a410b8127017600741dd91eb0122079c03886c70c0a183c30888d503121ba43588fae804310e405d801d0846008413c4069817a04a41a781270176007421c83750356000ca9f8b990082379c04884eb09d201c40348d8b0b52031c05084e50135031e5cc84e909d635b4263837d0cb20ca204dc4bf01360a74305860923fe1702060c17b0f6d02f621c801d01761c9421180bd0d5a17e49e693c70ffe034c07186d10e3e106c001820702ee1c9c61e8694817b10e400e80bb0e4a108c2fc80bd06da4abc13f871e817b17e43cf8695278e034c09580c302ed02ee00e843900c602ec9f3845a807b00f434a40bb8c16184487882af024a1b1a051c25f0b6a0aaa032d4bd0e85007600e860b23720074304860b0c0a028c8fc85ab018e02ec067815922760a1c90b85450b0614742ff868300c6089c02884790322019419c93f48177007430486050146031c8fc80bd003a182436b86050be610e412a828715fa0c7409280c3018202ec1ad84a1297a0c2a063c1290765028e00e86051ce618243058439235203f408b81270252021c044926b0a4a08941a785ef050e0eec257824303a6098c2ec828901460ce41ba83fb09be143425580c683a705940fd411781fa46a400e86090c0a094c127820f063a44ec1068117037e030c1ba953f1732074c03482d30d8e09ec27491cb24d2172a08bc4390c1202cc067935724d204ac07580a50d9a0c2a07ed1a9003a18243058605087249dc07e8117017a093a08bc4390166007430586050be6108c09381290a4a0a1c3638243022e09e4456877104fe167208bc12700fe10e40f3816702ea4d7411b8f8c81fb030ca9f858f0bde0a1c27280fd048610da00ec01d0b9e045c09485ef01120eec1348127020206247b78fa51cae3ea4753829910921fac7af82391e9906260c483a1179a3e620c4cfc908323ab20aacf1302a73c641d08f10822f173c36b91c9087206240f286ad0c2a178408b823706c60b140a0953f0855050631e82b30fde1cf40aa82e2822f007408b85cf019d045e21c80b30b9e079435686150dae472400e842302b244ec0a992670fa207cc236847709be19b431880ad02821ac408b41f38c2a46149be926702b2003c095819d043651ec289844505d507962e786d72392007421c842303ca041c1d6913b049e07cc1ad81ff0bc2500a0ffc28715fa049490b91170a86447c1898079033907ce0ac80c316ca17bc1dd41e5887247240c485cf03e6079433f861506ba1784a3441e58312173c00e81530c7e07946fa83a11bf107ce41284df040506262e7801d063a033c0a9c38f2276485c45b825481d317e437440bda276033a00ed1f903fe53fc0ff81f323f20cb42e791a9049e083c10686150bc244ec21c91f9003a) (ReplayFast.packedGroup 6 0x4c4099802304a251ca011c1310cce19fc425805d00461462010c021000e007c00e85cf002610fc12483bb004702240404021800e007c00e85cf0026018c2a18545004215dc8e24021803a150c003801f0b9e004c03180210cfe1162010c007003e00742a285430b9e004c03180210afe4712010c3fb0d86017200ec01d026a000c05d80b2803b1acc003801f000602cc1b481b900c61c8c39282590df9001e014801d05de00cc003871f0052007417788190165001e8e48006803b001c71d802101ba040407d91c900460074323925b0545008e02a80068043405c003c007004203241ae80290f960e1407c80b30006116c010c0070052008435685cf082a01943b881010045001e0148101000e1d0c04e876f192a1c0c37b8bdb0166059c05a409d80661d0a010c02100cb00a4019802900ca0bba010c10101e202740b380a90992137c04187cd0322008478f40a9820203c42e7843b015202dca39861b015e1784080809d021204543418b6506ea19048d881f907f502de080843b0b9e035401880b681ab040421d80af8f9a06442148f14815304042a280af015202de080809d088a02dc00383e528da072a05bc4150d5d02d6041876f04ae05ec2c4948b014a0752054c07507b602a2057c10108760b6a032c74306ba000c0b38101013a08dc98387550eae1fdc85e865f00ea137c03293cd0be616740f7864d1a7a212c2ef8405023100ce019875508ae02bc0598e3b000600cc080843b0ef20b142e78167013a328439a8593020201d410191b50d5a5242019c741221a02bc05981011c760274285816703820f1403a851309be111405a87590efa115ca868ca10dd21cd412f837b06ea03540028033016e12140ab81da816f0dd412f84df0006173c05b813d2862046414486030d0503561ba81011c76027426f80d5016e0a0a05ac1011c76027403a844509be144c16283630a16000c2e7873d016a051c243863305c2080417d8255049e19842b740d5820238ec04e850b088a137c24386410c8a121428980030b9e10ec06b80d506f6023c26286172a4651b42eb913081af142c22284df090e19142428b65077502d639e81011c76027403a844509be144c1b1850b0006173c0e082e30c6651e42418163016903561f286b1117e34443dc40b5820210ec041825705f6119458f807b0a86171405a40af820210ec0f8814f038e095c0578110818f36f45a78432818301fc219819f0be102f605e80c101ae0f9c84c40c186fe0fa483540bd8a7638aa05ad15d07760ffc23f409b8b020432048c0910136007c0e393c3016a0ad414d8334816b007c8e486bb09c614dc00d895c8137024400f8301239225e2048c01f01220cf414891c912e6071c9d3813681230064048863d0895024615f89628103012c0994067854a4422030c09912f1017e01882d480a7006c06d805280af4ed4157833b047a4a9a029c01b0106108c138805f00ae006c05280531019017e0bd81df0e16017c06a801a80bf00740bd8057003606ec21187b302d60f0410389e909ce505428784e1087a278c02f84bc80af007400d80832762432c0a3831d01b605ec0d6403b87b60b0c01b850f273a32fc4ab401b8026007435e84232196006c19380f700ad006e01d8067003a006c0e78013019a1af486581dd084602041cb833b00c24ed4156953123020a5c8fc81691b32395c722847d075e0664945914f1e21020600d801308460ddc030401b80ce007435e80130a120dbc9d880191a52432c0a39503063a4e7400d803680cf007400984232392019c0cb805680cf007435e93e70026108ca0a80608077007400980a500ce024c01d836d0d7a10bc8654067814a00ec029801d26f2004c211805700ce4b4c307841680a70db400e86bd03ba004c95390e50c0a014a033c013084601860b5894f0726263202bc9710ab609fa01dc01d0026432c0529379065a2cd200ec0130875006e1ed953a802710e400980570076007421180b304d62022009c057007610e400e842300c21cd42f580130f4e0a4c20487790efe1e6c3f882b3046e019c3b7817b0872015c01d801d00c21cd42f580130f4e108c14984090efe1fc415982370ef21e6c033876f03762e743a78455088218e431a877d0eea42e43b581df01c2037c04885f70bea1064205801b01021122048c43900ae00ec00e80610e6a17ac00987a708460a4c204877f0fe20acc11b8779173a205c31987f70d5a1aac32680910d0a0cac3cf40918c12183c83640678a6a05243c4401380ae10e4030842300261dbc031806701d2092c3c4401380ae10e4030842300261ba4074827e8027015c030843903762e543a1801d0e6a17ac3b58333051e02f40b387790efe0b140bd90b90e821fc43a481df16660c5c5ce825b01c2194c390801280d30b140a040618d6200ea02bc06900c200ec21c8423012205ec0dd83670d5a505404a91c9063a4f54150841d00ad024604880b300ab38ec02a4091837209641b384270ef250548e4841d0e9101a6030803b0872108c03483670d5a1d841378427016a1e0c37f81cc80d34724392406180761ab421c801d084601840b587b90ec22f8413783930ec901861df8737038e14a41d1403b812201a421c801d00c2030401d847b073a019c059403b80c210e400e80690122026c060810106ae1ee45ca83650075)))) (q (q (ReplayFast.packedGroup 6 0xf49f983750a1202340eb8003002e1144693403d800611a49f983750a120764a5a82af00ba017c60b82430079017e00186e30c0614da01ec00300ba0dd428481d9018a4fcc01e808d00d6173c21a805480bb000c9f9809280ab000c35b828c807b000c01e850f009a01042798586809b000c1ba93f6807b000c1ba84690a122b9c8e140338006138c0e840318182031a014d0a90005007e35b8002803b44540834007892a001c1fa9008802313b46eb8fa3075e3e4a003c49507ea0fa46f64003803a00cc001871f02f6505401980030e3e06ec0088725000e007c01886b3016616a4391953904b9004600e80290022001c00f80130d72187430c8095276e0ce4266403180061c7c1c986b2805300cc001801d0f9a2f8435c8761005202cc190814d07b61c9a008c007003e004c00e8011000606443e686b90ec202cc5f08029064205349ae81a307ba0f5c79c402980061f343a680290caa1c1436782228023001c00f8013003a1ae43b080b30bc2013400886770c3600c42fe803c8023013418e8007003e004c019801d06ee1ae42f0800900220154188861b06920cec2e485c30cd6111c2af4055809a0c7400884df000e007c0098033003a1ae43b08be10baa180434181650fa612240db805c802300cc00e8be10d721d8400880b316aa1bd485c85e100520da41bb8003058a1f6c1c08a10809b471c00e403d800618cc08582ca8067472400e4029800607843b84023840e3cea00ec00300661dbc014801d030e1e2200ec01d0066008c001876f007a22e43f4403d80aa00a400180330ede001c00f82e522c201341a287350bc200f202ac0290066008c001876f01660c2c1b482bf241e029c34e87a7028e18cc26f92cf09120cac18383ba809b001c00f91610d3e1cd41b183cd0e8500a60148007003e004c356801d0b9e186ca39812f0262499c0439269049100a60198007003e004c356801d0b9e186c01180030ede034c0ef87030dee4d8c01480b306162ed48d481f6805300cc003801f00261ab400e85cf0c3617cc01180030ede077c38488010d561934a1787890e0600c4a3985e1009a1cd4014874306560862014d0bd000e007c00986ad0c36000c3b781bb056654e421580290dd10136003801f002651cc2f083cd2a7e059c3a187a706c601a2019c6b10066007201ec4cf0fc900ce026803d06ba000c003801f00aa00cc06184cf25a61f940b383a480ab00f4003801f002645843f487f70b9e1632026c0b306ba1ef4001878701c900f6358930a8067000c050402989be0132011c003046100763cf8003007a1c7a001c01d0a5200cc00185290039000e0118453000600741688007003e004c324805500be199401680291f6e3ecc2b287dc8053008c001805500be19fc00e8649000e007c00980630052019493782491f4a11e41e9822080cb000c02f867f1f0e1994016830d1ec100a6014800300aa017c33f801d0046192426f8007003e004c031836107a2019412992850006015402f867f0cca00b47c0830d1ebd019693782491ba611e410a40298006015402f867f0f8e00a202fc007003e004c30e8fcf1f760d841ef8de3164a3e7a02ac0230d5a1e7c003801f0026186c00e86490006137c031832b23fe1a12011c003003a001c00f8055004602cc29a84e480ab0074a0a803380061a0433d85cf0f8e1e7c7c6402380460074a0a803306461e9a019c007003e0074a0a80230f8e0c7400184e501d6018c264801302a22d6437a86f90fee1bc419180e900aa1aac35681b50c3649a424540238006001c00f8369038e0074a0a84c90026008c0528bb50dea1fdc01989cb02a203bc03f85bb0656169c2b9922a8067001c00f8063085610b2011c007003e000c27280eb003a004c09780e700460cac24d8f831f0e0e6432783df066e15847bf4023803a505434a8007003e0da403186b101e5000e00e852900050086022808080070084011879f0042008c0198055000602cc010831d06d20e240dc875503ea039202ac007003e018c9e686e880670084011800301660da418e88030daa0e2434a402386560072010c01d000e007c00980630042008c24d803324de01ec0438235223e150c20984908067008c0108007003e00748588013049a084c105803300be1ab402a8323070e1e2202ac007003e0ccc031801d0a6a02cc0dc83230dd21cd40748259279a1fec3ff87f70d7e1cac0d8829e8067008c003801f00420074126820b2162004c02a8535006602cc1998319000e007c031846301e6246431985cc80ab001c00f801d216207740118021049a082c109801300be1ab402a8799017e1e2202ac0230042094c03f93af0ffa1bc40d94023804600a2019c6ad0c0d00a6003801f000602cc1b4801d2162018c39286950f3e0e92011c01d21621f1a010c01d2162173c3e3802300423e12011c007003e004c7c1402187860f743608dce803b0074003801f0b9e004c0118021026204cc129836b04a900860118007003e0084075801d2392173c009808902ce3e1c7c1835f07be0f447c28f7f1f02137ca0592e68047001c00f802101d6144c00e91c900260c74011807f005207a40c282ff02ea02cc1d1935d046e3002014c007003e007401080230112090c28985cf0026018c07381230a320e64042844d066e0d0c0d482830a3e51ca011c5cf0026) (q (ReplayFast.packedGroup 6 0x1240a4c21b0771051e1e48248821b04342cc83e706c23cc20a2c28b06c2166a0a0c06b037e488c33785050096456209ecdd907a2374a099c13304e904ee0098f711ede0e347b6413180e204c2099c133071a0f7c81a4133a05a0f44814413180264a0c068d1f50c3502f609880bd01a2159c8a880d1026604ec1e983d70092422a09dc133017a034483a83dd00921652099c0bd01a2159c0988e111c3a0f0c09985948263034405e81311c2238741e88e2c826304c41b083d3210504c684783d920e9034605e80d102623e9c1ec8fc6826304c405e84b100be14c40688083002604ec34085cf169225d209dc681238d04de0488948826304c4099c57900920eda098cfbf01a20f5c05e8fa681a302f4068853d026219f43358e371fa618243518e328263034405e84b10a7a00d40ca412f80ba01f428281271082151c1db40d1802602f4708807909e902f662780bd075a034425a812f00fa017c02e8131165601e404584c282630f9c7e3412f81a202f42ac857481a3034407ac0792b4502f605e80f5189e3e5c096c12d0a7d03d66bb8d170af205c205ecc4f0262380c595812f1c6a160c5fc83bb001a002c29f80f5017904be5958c4f02663f4c25c85ad279e04bc896800b01a504ce30f8b2b189e44ec6f2855308a600e46dc853f010204ba095c079025504c67cb81310a7e12cc994879082633e5c1bf853f010235ac62784bb025f17448ae412d8102154c03584450a0a171c1dd800d001603d2095c0490925043e0879184825312dc26883e107a64142011c3db0045049e035807d08da03aa092d1f90796093a08bc1171dc5028e8fc80a282473a9c1d08eac82330f5c0d381a106fe3c0ca198f3c822f3b741d08eda822b0204035844501d50426235810907ce0dfc7c940f7840e03da075c0eb0a0a018c002c33f0009044678a8f13071a3c42087c00d289d04366e08dbf07be3712084c10908d50146028900f203a0fa46f8410b843e0672084cfbd07d23e52081c50306fe0f647d141019f923f041bf8ddc81ff020403582fa81fb4a0c163813081f33a9475583e31d5903de7d38faf011f1a4c7d54027804e023c2bd40f387420e6c84c40f187aa41aa077c60d129102f60408470800702f4001403b8076000a075c52b000503a6212800281cf0fe400140e387ee000a03bc07700050386201800281bf0c6c00140dd85f2000a06bc4f10005035613b800281a7188400140c788de000a062c4010005030e0de8002805f00bc00140bf960e000a05dccd1000502de0e78002816b4ec400140b39e6e000a057c4a9000502b63d5800281534ddc00140a7a6f2000a050d3b9000502769ce800281174e940014089a50e000a043c7f9000502160f680028103143c001407d8a42000a03dc4dd000501e6270800280d7141c00140698a22000a032c5370005018e299800280bf14b4001405d8a4e000a02ac50900050146028900d07ce37ba028c37f07c637aa026c5a323f24784157404989c6000a01ec6bb000500ce019803d1c420f7c717403d87ce0f848484033a0d2381c1b0905c8057000c27b84ef000a14cc280835309fa14aa002c02b00660124002800309c605b4270881d087208cc942829b17ce2f641d08bdc800b0124015800506a2040424682830079012602480831605012600180330056138c0b6843905362f2201ec80d169500ce001802b000a0d3417e84390006138c15280032212138440e9329009100ae001835109de07640eb802b172a056c2709345103a10e401e8033035e546c024d12f019d00f60498c3b16060f9c62640338656040c1d4402b8006138c00184ef03ae1574270912f000613bc0ec9345068e075c29680130aba44241cb80cf0d220d3427e8681005615c40284031800600043568ff4803b000c284837503ae00741cf832f003a0e7c2b8800327e600741ba80312676012401e825f009a00cc8ea92130b4a033a028cced16260ebc674404d800611a402493f30062474400e8075007a475489082088063000c026855d073e007401e832f00de01e427180308093000c1ba850903ae000c01e8049001601f403c855d09e613745df4049800605fc00e803d002e113409d92130006143c2d785b1098d00761ba801d0092000c35b85cf0212195c028808a8093000c00e803d044e11441ba84690a1201240eb80030a1e447402f40498006138400ec0032152000c01e804908d24fcc0c88229044e11441ba825f080a017402a8031047e13fc00e405584520ae4120805480bb089c12f8063089e0b3402e91090289018e11480ad182e08ec0288003011e022c296861680bb113c16686311ffa19c4153923b0b9e19e4a934049800608a4113845127e60dd412f8509037e196c28e86b70b9e1554347862d23aa0d54153923b0f921784046858b0a420764398810e807b000c200800308d24fcc0c8807500ba012401e806300064fcc0a5406381820f6c6e1405d873e0cbc024803d00b9017e27984c080bb0dd412f84ff000610042e781a3020d0126001803d073e4fcc1ba8509009214b40ec81d7018a138c8e5816f00ba0cbc33686790d02083c12793270502022a02ec00309c201d46bc94ff0ae10126001825f009a00cc271855d09c200f41ba81a3023a19a433a85cf0092091c993869880670dd4019403d80064fcc049800308a2) (ReplayFast.packedGroup 6 0xdc00f8015010606fc2e791c907161ac40008003025a13e201bc01f00aa024c2e791c91fca0e2c1ba82bb06ba1ac40b0806f235228941928475299652ea014c019002603ec014803701ae00548e480930b6d00de01480190106004c07d845d1b4900a600d80190106017c21180370716289c01c950d06ea1e2c3758029023500de02380190106108c00a801f28fe00dc358883b0eaa1d6c090892f0c661fdc3bb84070d521a9c20c864d01b20faa023c0190106108c08f80378dce1d6ca3f401b8032006c02f4029814a02a200dc08300aa108c06d8c9515e609c485c80a50eaa006c15d82bd048a02a41b9845714fd006e02980830846036c13880a5005205ac2c240198026017c02a81bf003625840328965007a006405380b5012a258c023831d0bf20b14a6280370102027427980eb018625a493f80991f310196009801b12c21ac49e682c10ff6200c4af90bd0daa148c4ae896306ba549404b92de8037004c00d807900be019400d807300f101ee00a85cf09f501ce35881e321721d5438190bd27a255b4326831d25be18cc00a801f0d0d01963588015003e03147e283db0155017e009806500be006c03c86b100e6152a03cc013084605ac4c7407386d2201a02fc0650026252402f89651016039202fc01300ca024402f40658026017c0328083002a375c2468e5b020a3dca032c3db058602ac077801f0139017e032801301f62e3c5c6812d1d4a01cc71c8b1b091a44dc02f83e71d5901ce5c68b8f025a3a942038eaf0c1e005407c406580ca01cc00980fb00f200dc1ed80151d5501e675380671b4612641eb851b22a1019e119807b01fd019603c80a500e6004c0328093008a0eec2f7806680f301cc00980fb00f2004c0428e3916364d14a4a92170a8a1cc4093811509b200dc047c3db1b550216009848d1c7101e600980fb010638e42468da280e701cc00980fb1c723a9c752848d075e368a039c01301f63a9420381230c1e3aba033c01308460eac0b5856a80cb020c00980fb1b45017e57b8af9025a44b489791371b4e15346d6873107c602bc6d54051802603ec2db40418a9e128c154403f8c1e014201cca1b0e52289a019c0f301e24192016c01f0b9e1a2c1e7810722760952012c6c9166900861d580b6802f019400ac0790042005400b86810cfe0094016807101a1009600b8681004a008600a80170cfe1a040248033004204ac09e83d306c23e92019c2110c39008600a80170cfe1a0430e8015002e1a040a380492816005403c802102963c52016c28b028a16f2012c249002b01e4024807d00ba001400a9285225e002c26181c5037e070c1c882a50049005600980170d0200b400a9329019d00b600b866d005a004c33c868100f20124019803f0126090c03a8233092e045c30f8039093a054a01ccf4d00723e3a01fc033002e19b401680130d0201e403a848f10660f6438e40338026005c3408079009200cc0a480ce806701e4499403184820a5c157401780e601e400b8067007e00c402e805f250a16cc0cf85bd1ba900c600b8079250a00cc03e803100ce00fc00b80790092130c619819f160100ce00f804100ce00fc03c801700e64f3c0a58131006500c6002803080cf0f2400b405f80f2005c3f19283238e012402a805d054a03f42a88085165d00fe03c803f2b46005a020c0f5002d00fe00b807300f2012401f810d00fa01740028bf5098500fe00b80792509005e00b803f00e60444033805f008219ec0398ce5064640ba033c05f002e0c8c0768f8080bf005c03991c700f201240c085fb15b5010600b80730491005e01f807300be033c1ac8017022e066c0aa40178026005604980492212019c0208015002e01bc2ae80b901bd017e009807900ea017c03986750c1e173c04980bd0a72081c047403f80e601e401f801300be01d404d80cf0cea183c07b40b9a352032a04dc05f002601e48b68093001a087c0e0809b0172456ca27923a8173001402e807d00be01e4024814301d5026e0098822807f01cc04d803f0bce024a01fc09b00f20d2c04d8073238e012405c81330cf64bf401f8549010e02fc2ee8f8103063394076c38d1f0502fe77b8ef3071a3bd205cc09b017e3dc403991c70092092476f867b25fa00fc1f78549010e02e205fc09b00e6471c0248249027619ec97e803f07de152404383830bba3b741c68eda807f00fc2e791ea813702fc039811d0cd204a433d809b0c020b943518fb4817f01cc08e867b013619d42528693017902e61c185dc810b173c12b80b880e701e4024932900e6021411980ec810b087c1dc407380e601f400980790092021408991b2810b01cc009807d02ae4ca40249345010e55540959331238e01e40a88085017e0034005821b179d02fe039805f00f201241de90c90a3a1a12042d0c10112021405f83410b7e086c10e8a5d0ae218ea0abc0450b3d0546024933104a9044e10d81e903d60dec9814073803e012408980730097012c0278086822704ac0249331238e044c133922d0a92173c2b8857c822701240a88045009e044a0a8c01f009201ca019c5b3021a0c3c019403988c200e20a7c9790c7a25ca0a6c1031bb103be06d82608123024407740ab815600da06bc4c9007a019406e80d700a60f6c1618261022a01d2089d577022616ea0a1c62702861a120a3c079028e))) (q (ReplayFast.packedGroup 5 0xf2400480cf0126145411e8933013e12aa004c00106f200f41cb833f015a02cc0e0812f021e18ac30a4003819a01a40e0806301ba13ac0638003101a002a001c51501c607241fd40018026000c000803d202e014c0048015001a020c1d3800f01260a5c24680570c0a43f4010400f86ee003c12f836d014613fc083400f819a0eac005400d800600040299017002604da005cda11b3e2bd41ea83e31b3a04b46cd4009802a00040298003202e004c3078609001a04dc041804d00360024005928a801b12048dd80cc801343f41d5851680030054000801900060024304804d0021002600a8108800b020400a8609009a17242e1951f004d000600081bf0032000c009804b0186205c1dd801d0a8a00140048473001a020408a800f22b202a2007c33f066e004c02a8265037e03a428285e90561003600c800100260014025928b005d002602580d3010e057c0ce40058186004c002807d265211b40a04001803200042f091852aaa0024006800b289e049a000c0132276006400180230052003c1dc83bb00d601242a2802f0102034c04e86ad000205e40b48c67019a0094438841f12dd00be03a853f07b6040c7de400f80320054005c04f0016003c0c6819c8053184c8a880352516012404e810a8047173c0018019227615b41278125002a040c7de81191bb1006e00980930006182401840198006004c14b8093031e00542e78019005201ec00d802f011a01b4011402f8006004c14b8093002a173c00c8029031e01ec00d91e70047039c017401b8006004c14b818f00360a3c03a83db02fa008c04688790086087c7258f2110c23d02011c06d004500a60098093003e00545928233008a019c1dd923b0a8e1474167401b80260fcc0228067011a01d403683db14a1006600c80130126173c00f801500060a5c0c7848d07f644ec592923b050e008200cc0130126173c00f801500060a5c0c780190036286c3588faf040e00cc03380748037004c04985cf003e005400182970036259435891610fd21fdc35486a70be61934157823d0d15006e009951b0126173c00f801500060a5c0c78435084602c4ac884d30c66011403383bb0d06151c32d401980aa024c12f801d06ea0cac10583a9163a0582001c01301f6017c02a801b0052000c01b8fe514160dd400c8161001601c400f85cf00f62c9427f83bb0c2a176c2a185fe8033004c014801b006e282c00180190106017c0df80fb15f200542e78dab1b5a0f541f18da9025a369a01bc0030032020c02f801301f6005407091c900ea024c04740038036006400980150052017c01b80031416035c02840038026017c00c801b0052) (q (ReplayFast.packedGroup 4 0x162004c083065625d440880e51295001e0008069000e0014001808300fe0704009801f0116037406388310536067400580090cee2fe478283e71df9002e04182c306fe25e42e78ee28013007c783814f0b9e3c1434183d9079e3c02001c003000b0054000801f0175000e00a800500060024942853f02110026009800300ea001400a800100d20024035801f00c500261ed800d08bd000e002801500060004034801f01160024005800d84660fea005c003002a00140a68009803e0004034808b0142004c00381c100820024005812d00b618540c583cf2a5a44b409c839528ea0ba4049803f0192040446d855a8017001c00080690382004c0448bd10d8a4aac28a930300ee130409f819c8013000403493572b2649a2003c33f0055001600a800100d2000c309806301ba01ac8a88009001603542d0860f0026182400080690b92173c00280068017000498993110111001e049951f000e0bc452e4009802a004c03a95a307b6173c049845e800700040098003002a0de401e8397067e2dc409a80cd00d2070403180dd00d6031c14d845d1b6e365c161882b0075000e0008379007a0e5c19d8013015a02cc04a80030c124c4c8a7943d0a2a4c0c94580150021000e0008379007a0e5c19f833b16e2004c09a80ad016602540e0800300ba) (ReplayFast.packedGroup 1 0x7c00b8015002600040018005000e01a4041807f003e14a40458009018255dc016897500c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38253 : (runProg 6 (evenMask 217) (s38253,get4 s38253 0) p38253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h27 h38 h39 h62 h63 h76 h80 h88 h91 h100 h102 h103 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s38253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,Z7622,(R u1 Z3 1)⟩,⟨Z883,(R Z5152 u100 100),Z883,Z883⟩,⟨(R u38 Z1936 38),Z6252,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2867 120),Z6842,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z156 12),Z4226,Z7781,(R u12 Z156 12)⟩,⟨Z1140,Z5420,Z1140,Z1140⟩,⟨Z2182,Z6384,Z2182,Z2182⟩,⟨(R u124 Z3098 124),Z6994,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z353,Z4442,Z353,Z353⟩,⟨Z1356,(R (R Z5970 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2325 109),Z6532,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,Z7258,Z3460,Z3460⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4800,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨Z1617,Z6096,Z1617,Z1617⟩,⟨(R u113 Z2555 113),Z6666,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3677,(R (R Z7435 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4009 u100 100),(R Z7669 u88 88),(R u65 Z30 65)⟩,⟨Z934,Z5216,Z934,Z934⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),Z6292,(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨(R u49 Z2901 49),Z6861,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4274 u20 20) u100 100),Z7847,(R u65 Z239 65)⟩,⟨(R Z1172 u31 31),Z5489,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R Z2211 u47 47),Z6422,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4532,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 (R u12 Z1416 12) 27),Z6002,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨Z2466,Z6564,Z2466,Z2466⟩,⟨Z3506,Z7313,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z574 12),(R Z4849 u100 100),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6134,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6725,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3721,(R (R Z7453 u16 16) u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,Z7718,(R u65 Z63 65)⟩,⟨Z1025,Z5263,Z1025,Z1025⟩,⟨(R u45 Z2090 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2975 124),Z6894,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z285,Z4325,Z285,Z285⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5598 u100 100),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2238,(R Z6456 u88 88),Z2238,Z2238⟩,⟨Z3318,Z7130,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),Z4656,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z6034,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6594,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z7377,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5066,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,Z6170,Z1765,Z1765⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6771,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3764,(R (R Z7470 u16 16) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,Z7748,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z5333 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2156,(R (R Z6348 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3082 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u39 Z318 39),Z4379,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1329,(R Z5769 u100 100),Z1329,Z1329⟩,⟨(R u124 Z2274 124),(R Z6488 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3373,(R (R Z7195 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z502,Z4770,Z502,Z502⟩,⟨(R u29 Z1506 29),Z6066,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,Z6624,Z2522,Z2522⟩,⟨Z3620,(R (R Z7417 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5097,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1827,Z6204,Z1827,Z1827⟩,⟨Z2734,(R (R Z6791 u16 16) u80 80),Z2734,Z2734⟩,⟨Z3854,Z7500,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3979,(R Z7643 u88 88),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),(R Z5193 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u46 46),Z6260,(R (R u38 (R Z1945 u37 37) 38) u46 46),(R (R u38 (R Z1945 u37 37) 38) u46 46)⟩,⟨(R u120 Z2872 120),Z6847,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z179,Z4233,Z7797,Z179⟩,⟨(R Z1145 u88 88),Z5432,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2186,Z6396,Z2186,Z2186⟩,⟨(R u124 Z3102 124),Z7002,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z359,Z4450,Z359,Z359⟩,⟨(R u27 Z1362 27),Z5978,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2359 109),Z6538,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,Z7277,Z3465,Z3465⟩⟩,⟨⟨Z551,Z4807,Z551,Z551⟩,⟨(R (R Z1629 u16 16) u31 31),Z6106,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨Z2574,Z6676,Z2574,Z2574⟩,⟨Z3684,(R (R Z7439 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,Z4022,Z7688,Z35⟩,⟨Z969,(R Z5225 u100 100),Z969,Z969⟩,⟨(R u39 (R u38 Z2034 38) 39),(R (R Z6298 u16 16) u80 80),(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,⟨(R u113 Z2928 113),Z6866,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4290 u20 20),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1193,Z5514,Z1193,Z1193⟩,⟨Z2217,Z6430,Z2217,Z2217⟩,⟨(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R (R Z7074 u16 16) u80 80),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z392,Z4536,Z392,Z392⟩,⟨(R u124 Z1452 124),Z6010,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2473,Z6570,Z2473,Z2473⟩,⟨Z3533,Z7345,Z3533,Z3533⟩⟩,⟨⟨(R u12 Z581 12),(R Z4861 u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z6739,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3735,(R (R Z7457 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4136,Z7734,(R u65 Z67 65)⟩,⟨Z1035,Z5292,Z1035,Z1035⟩,⟨(R u109 Z2116 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R (R Z6917 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4330 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1286 93),(R Z5610 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R Z6464 u88 88),Z2242,Z2242⟩,⟨Z3327,Z7152,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z460 12),Z4751,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1493 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6600,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R (R Z7400 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5074 u20 20),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6176 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6778,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3773,(R (R Z7475 u16 16) u80 80),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4190 u20 20),Z7757,(R u1 Z104 1)⟩,⟨Z1095,(R (R Z5342 u20 20) u100 100),Z1095,Z1095⟩,⟨(R Z2161 u46 46),(R Z6356 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3086 124),Z6954,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z329,(R Z4384 u100 100),Z329,Z329⟩,⟨Z1337,Z5886,Z1337,Z1337⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,(R (R Z7199 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R Z506 u76 76),Z4777,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6074,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,(R (R Z7422 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R Z772 u80 80),Z5109,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1831,Z6214,Z1831,Z1831⟩,⟨(R u62 Z2752 62),(R Z6818 u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3873,Z7530,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3985 u20 20),(R Z7651 u88 88),(R u65 Z22 65)⟩,⟨Z923,(R Z5201 u20 20),Z923,Z923⟩,⟨(R (R u38 (R Z1949 u37 37) 38) u46 46),Z6270,(R (R u38 (R Z1949 u37 37) 38) u46 46),(R (R u38 (R Z1949 u37 37) 38) u46 46)⟩,⟨(R u120 Z2880 120),Z6851,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4256 u20 20),Z7806,(R (R Z191 u76 76) u100 100)⟩,⟨Z1149,Z5438,Z1149,Z1149⟩,⟨Z2191,Z6406,Z2191,Z2191⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7016,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z366,(R Z4515 u100 100),Z366,Z366⟩,⟨(R u27 Z1375 27),Z5986,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R (R Z7297 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4816 u100 100),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6114,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6692,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3707,(R (R Z7445 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4027,Z7697,(R u1 Z39 1)⟩,⟨Z985,Z5236,Z985,Z985⟩,⟨(R u38 Z2041 38),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2942,Z6873,Z2942,Z2942⟩⟩,⟨⟨(R u38 Z263 38),(R Z4294 u20 20),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1198 u88 88),Z5535,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2223,Z6438,Z2223,Z2223⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7078 u16 16) u80 80),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4567 u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1471 29),Z6018,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2483 u80 80),Z6578,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3546,Z7354,Z3546,Z3546⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4884,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u38 Z1729 38),Z6150,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2617 113),Z6754,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3741,(R (R Z7461 u16 16) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,Z7739,(R u65 Z71 65)⟩,⟨Z1039,(R Z5314 u20 20),Z1039,Z1039⟩,⟨Z2133,(R (R Z6332 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨(R Z299 u102 102),Z4347,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1307,Z5633,Z1307,Z1307⟩,⟨(R u12 Z2249 12),(R Z6472 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3335,Z7180,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z472 12),Z4755,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1497 93),Z6050,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z6608,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R (R Z7405 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z714,(R Z5082 u20 20),Z714,Z714⟩,⟨Z1819,Z6184,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3795,(R (R Z7480 u16 16) u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,Z7769,(R u65 Z118 65)⟩,⟨Z1105,(R Z5366 u20 20),Z1105,Z1105⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R u124 Z3090 124),Z6966,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z340,Z4403,Z340,Z340⟩,⟨Z1345,Z5942,Z1345,Z1345⟩,⟨(R u109 Z2317 109),Z6504,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,(R Z7233 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z510,(R Z4785 u20 20),Z510,Z510⟩,⟨(R u93 Z1531 93),Z6081,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z6644,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5121,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1835,Z6224,Z1835,Z1835⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6823 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3877,Z7551,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R Z7659 u88 88),(R u65 Z26 65)⟩,⟨Z930,Z5209,Z930,Z930⟩,⟨(R u39 Z1996 39),Z6280,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6856,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4262 u20 20),Z7822,(R u65 Z221 65)⟩,⟨Z1158,Z5459,Z1158,Z1158⟩,⟨Z2203,Z6414,Z2203,Z2203⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R Z7053 u16 16) u80 80),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4528,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u27 Z1383 27) u31 31),Z5994,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6554,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3498,(R (R Z7301 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z567 12),(R Z4828 u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6122 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3715,(R (R Z7449 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,Z7704,(R u1 Z43 1)⟩,⟨Z1018,Z5242,Z1018,Z1018⟩,⟨(R u120 Z2076 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z2963 62),(R (R Z6886 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z275,Z4315,Z275,Z275⟩,⟨Z1204,(R Z5546 u100 100),Z1204,Z1204⟩,⟨Z2232,Z6445,Z2232,Z2232⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7106,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z429,(R Z4572 u100 100),Z429,Z429⟩,⟨(R u93 Z1485 93),Z6025,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2487 u80 80),Z6586,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3563,Z7362,Z3563,Z3563⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5059,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6158,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6759,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3760,(R (R Z7466 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4162,Z7743,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z5321 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2146,(R (R Z6341 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3033 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z308,Z4352,Z308,Z308⟩,⟨Z1322,(R Z5712 u100 100),Z1322,Z1322⟩,⟨(R u12 Z2257 12),(R Z6480 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3352,(R (R Z7191 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z478,Z4762,Z478,Z478⟩,⟨(R u29 Z1502 29),Z6058,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6616,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3616,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z721 u80 80),Z5091,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1823,Z6196,Z1823,Z1823⟩,⟨(R u113 Z2719 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R (R Z7486 u16 16) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,Z7774,(R u65 Z128 65)⟩,⟨Z1114,(R (R Z5377 u20 20) u100 100),Z1114,Z1114⟩,⟨Z2177,Z6376,Z2177,Z2177⟩,⟨(R u124 Z3094 124),Z6983,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4429 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1350,Z5960,Z1350,Z1350⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,Z7248,Z3454,Z3454⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R Z4792 u20 20),(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u93 Z1582 93),Z6088,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z6658,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3671,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3671,Z3671⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5142,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1840,Z6238,Z1840,Z1840⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6833,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,⟨Z3881,Z7611,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,Z7629,(R u1 Z6 1)⟩,⟨(R Z904 u20 20),Z5172,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u38 Z1937 38),Z6254,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2868 120),Z6843,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u12 Z159 12),Z4227,Z7782,(R u12 Z159 12)⟩,⟨(R Z1142 u88 88),(R Z5421 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2183,Z6386,Z2183,Z2183⟩,⟨(R u124 Z3099 124),Z6995,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z354,Z4443,Z354,Z354⟩,⟨Z1357,(R (R Z5972 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2326 109),Z6534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7259,Z3462,Z3462⟩⟩,⟨⟨(R u27 Z524 27),Z4802,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1624,Z6098,Z1624,Z1624⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3679,(R (R Z7436 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4010 u100 100),(R Z7672 u88 88),(R u65 Z31 65)⟩,⟨Z936,Z5217,Z936,Z936⟩,⟨Z2030,(R (R Z6293 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u49 Z2907 49),Z6862,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z244,(R (R Z4276 u20 20) u100 100),Z244,Z244⟩,⟨(R Z1174 u31 31),Z5494,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R Z2212 u47 47),Z6424,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3216 63),(R (R Z7071 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z380,Z4533,Z380,Z380⟩,⟨(R u27 (R u12 Z1419 12) 27),Z6004,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨Z2467,Z6565,Z2467,Z2467⟩,⟨Z3525,(R Z7332 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u12 Z575 12),Z4852,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3722,(R (R Z7454 u16 16) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,Z7719,(R u65 Z64 65)⟩,⟨Z1029,(R Z5270 u100 100),Z1029,Z1029⟩,⟨Z2107,(R (R Z6320 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u124 Z2976 124),Z6896,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z287,Z4326,Z287,Z287⟩,⟨(R (R Z1226 u20 20) u56 56),Z5601,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2239,(R Z6458 u88 88),Z2239,Z2239⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z447 65),Z4673,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z6036,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,Z7382,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5067,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1770 39),Z6172,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6772,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3765,(R (R Z7472 u16 16) u80 80),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,Z7749,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R Z5334 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2157 u46 46),Z6350,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3083 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4380,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1330,(R Z5774 u100 100),Z1330,Z1330⟩,⟨(R u124 Z2280 124),(R Z6489 u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3375,(R (R Z7196 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z503,Z4771,Z503,Z503⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6068,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2523 49),Z6625,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,(R (R Z7418 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5102,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1828,Z6208,Z1828,Z1828⟩,⟨(R u62 (R u38 Z2742 38) 62),(R (R Z6792 u16 16) u80 80),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩,⟨Z3861,(R Z7503 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R Z7644 u88 88),(R u65 Z19 65)⟩,⟨Z920,(R Z5194 u20 20),Z920,Z920⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u46 46),Z6262,(R (R u38 (R Z1946 u37 37) 38) u46 46),(R (R u38 (R Z1946 u37 37) 38) u46 46)⟩,⟨(R u120 Z2874 120),Z6848,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z188 u76 76),Z4234,Z7798,(R Z188 u76 76)⟩,⟨Z1146,(R Z5433 u100 100),Z1146,Z1146⟩,⟨Z2187,Z6397,Z2187,Z2187⟩,⟨(R u124 Z3103 124),Z7003,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z360,Z4451,Z360,Z360⟩,⟨(R u27 Z1368 27),Z5980,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2362 109),Z6540,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,Z7291,Z3467,Z3467⟩⟩,⟨⟨Z556,Z4808,Z556,Z556⟩,⟨(R (R Z1630 u16 16) u31 31),Z6108,(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨Z2575,Z6678,Z2575,Z2575⟩,⟨Z3688,(R (R Z7442 u16 16) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4023,Z7689,(R u1 Z36 1)⟩,⟨Z972,Z5228,Z972,Z972⟩,⟨(R u39 Z2035 39),(R (R Z6300 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),Z6868,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z259,(R Z4291 u20 20),Z259,Z259⟩,⟨(R Z1195 u88 88),Z5515,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2219,Z6432,Z2219,Z2219⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7075 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4562 u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u124 Z1454 124),Z6012,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2475,Z6572,Z2475,Z2475⟩,⟨Z3540,Z7346,Z3540,Z3540⟩⟩,⟨⟨(R u12 Z585 12),(R Z4862 u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z6741,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3737,(R (R Z7458 u16 16) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4138,Z7735,(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),Z5293,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z6925,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4331 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1287 93),(R Z5611 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2244,(R Z6466 u88 88),Z2244,Z2244⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z463 12),(R Z4752 u20 20),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1494 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6602,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R (R Z7401 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5075 u20 20),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6178,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2667 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3774,(R (R Z7476 u16 16) u80 80),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,Z7758,(R u65 Z115 65)⟩,⟨Z1096,(R Z5345 u20 20),Z1096,Z1096⟩,⟨(R Z2162 u46 46),Z6358,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3087 124),Z6961,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z331,Z4395,Z331,Z331⟩,⟨Z1341,(R (R Z5894 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u109 Z2314 109),Z6498,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,(R (R Z7200 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z507 u76 76),Z4778,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1527 93),Z6076,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z6636,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R Z773 u80 80),Z5110,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1832,Z6216,Z1832,Z1832⟩,⟨(R u62 (R u38 Z2754 38) 62),(R Z6819 u88 88),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩,⟨Z3874,Z7534,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3986 u20 20),(R Z7653 u88 88),(R u65 Z23 65)⟩,⟨Z924,(R Z5202 u20 20),Z924,Z924⟩,⟨(R u39 Z1983 39),Z6272,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2883 120),Z6853,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4258 u20 20),Z7814,(R (R Z192 u76 76) u100 100)⟩,⟨Z1152,(R Z5454 u100 100),Z1152,Z1152⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨(R u62 Z3169 62),Z7017,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z369,(R Z4516 u100 100),Z369,Z369⟩,⟨(R u27 Z1376 27),Z5988,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2421 109),Z6548,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,(R (R Z7298 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4820,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R Z1654 u88 88),Z6116,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,(R (R Z7446 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4029,Z7698,(R u1 Z40 1)⟩,⟨(R Z986 u91 91),(R Z5237 u100 100),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u38 Z2043 38),(R (R Z6306 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2946,Z6874,Z2946,Z2946⟩⟩,⟨⟨(R u38 Z265 38),(R Z4296 u20 20),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1199 u88 88),Z5536,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,Z6440,Z2224,Z2224⟩,⟨(R u63 Z3274 63),(R (R Z7080 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4568 u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1478 29),Z6020,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2484 u80 80),Z6580,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3547,Z7356,Z3547,Z3547⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4889,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u38 Z1730 38),Z6152,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2626,Z6755,Z2626,Z2626⟩,⟨Z3756,(R (R Z7462 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R Z4150 u100 100),Z7740,Z87⟩,⟨(R Z1040 u88 88),(R Z5316 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2136,(R (R Z6334 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R Z6935 u16 16) u80 80),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨Z300,Z4349,Z300,Z300⟩,⟨Z1310,Z5638,Z1310,Z1310⟩,⟨(R u12 Z2251 12),(R Z6474 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3337,(R (R Z7188 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z474 12),Z4757,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1498 93),Z6052,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z6610,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,(R (R Z7406 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z718 u80 80),(R Z5083 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1820,(R Z6188 u88 88),Z1820,Z1820⟩,⟨(R (R Z2705 u37 37) u61 61),(R (R Z6784 u16 16) u80 80),(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩,⟨Z3799,(R (R Z7481 u16 16) u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4203,Z7770,(R u65 Z125 65)⟩,⟨Z1107,(R Z5368 u20 20),Z1107,Z1107⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u124 Z3091 124),(R Z6973 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z343,Z4426,Z343,Z343⟩,⟨Z1347,Z5954,Z1347,Z1347⟩,⟨(R u109 Z2318 109),Z6506,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,Z7238,Z3437,Z3437⟩⟩,⟨⟨(R Z511 u76 76),(R Z4786 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1532 93),Z6082,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),Z6648,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3653,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3653,Z3653⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5122,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1836,Z6228,Z1836,Z1836⟩,⟨Z2787,Z6829,Z2787,Z2787⟩,⟨Z3878,(R Z7571 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R Z7666 u88 88),(R u65 Z27 65)⟩,⟨Z931,Z5211,Z931,Z931⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z6282,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6857,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4269 u20 20),Z7826,(R u65 Z227 65)⟩,⟨Z1160,(R Z5466 u100 100),Z1160,Z1160⟩,⟨Z2204,Z6416,Z2204,Z2204⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7067,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z376,Z4529,Z376,Z376⟩,⟨(R (R u27 Z1386 27) u31 31),Z5996,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),Z6556,(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩,⟨Z3500,(R (R Z7302 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z568 12),Z4831,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6128,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z6721,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3716,(R (R Z7450 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,Z7706,(R u1 Z44 1)⟩,⟨Z1019,(R Z5258 u100 100),Z1019,Z1019⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z6312 u16 16) u80 80),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u62 Z2964 62),Z6887,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z276,Z4316,Z276,Z276⟩,⟨Z1209,Z5566,Z1209,Z1209⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R Z7111 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4651,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),Z6028,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6588,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7363,Z3564,Z3564⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5060,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6162,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6763,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3761,(R (R Z7467 u16 16) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4163,Z7745,(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),(R Z5322 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2150,(R (R Z6342 u16 16) u80 80),Z2150,Z2150⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z6939 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u39 Z309 39),Z4370,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1323,Z5732,Z1323,Z1323⟩,⟨(R u12 Z2260 12),(R Z6482 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3353,(R (R Z7192 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z491,Z4763,Z491,Z491⟩,⟨(R u29 Z1503 29),Z6060,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),Z6618,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,(R (R Z7412 u16 16) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z722,(R Z5092 u100 100),Z722,Z722⟩,⟨Z1824,Z6198,Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3830,(R (R Z7487 u16 16) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4214 u100 100),Z7775,(R u65 Z129 65)⟩,⟨Z1119,(R Z5398 u20 20),Z1119,Z1119⟩,⟨Z2178,Z6378,Z2178,Z2178⟩,⟨(R u124 Z3095 124),Z6987,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4430 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,Z5962,Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,Z7249,Z3455,Z3455⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),(R Z4793 u20 20),(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,⟨(R u93 Z1593 93),Z6090,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6660,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5143,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,Z6240,Z1841,Z1841⟩,⟨(R u120 Z2817 120),Z6839,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3882,Z7612,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3954,(R Z7634 u88 88),(R u1 Z8 1)⟩,⟨(R Z905 u20 20),Z5173,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u38 Z1940 38),Z6256,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2869 120),Z6845,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4230,Z7786,(R Z164 u20 20)⟩,⟨(R Z1143 u88 88),Z5425,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2184,Z6388,Z2184,Z2184⟩,⟨(R u124 Z3100 124),Z6996,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z356,Z4447,Z356,Z356⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,Z7272,Z3463,Z3463⟩⟩,⟨⟨Z525,(R Z4803 u100 100),Z525,Z525⟩,⟨(R (R Z1627 u16 16) u31 31),Z6100,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2557 113),Z6672,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,(R (R Z7437 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4011 u100 100),(R Z7677 u88 88),(R u65 Z32 65)⟩,⟨(R Z959 u20 20),Z5222,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 (R u38 Z2031 38) 39),(R (R Z6294 u16 16) u80 80),(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,⟨(R u113 Z2921 113),Z6863,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,(R Z4286 u20 20),Z247,Z247⟩,⟨Z1190,Z5510,Z1190,Z1190⟩,⟨(R Z2214 u47 47),Z6426,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R Z7072 u16 16) u80 80),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z383,Z4534,Z383,Z383⟩,⟨(R u12 Z1425 12),Z6006,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2469,Z6566,Z2469,Z2469⟩,⟨Z3527,(R Z7336 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u12 Z579 12),Z4853,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6138,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6736 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3724,(R (R Z7455 u16 16) u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,Z7722,(R u65 Z65 65)⟩,⟨Z1030,(R Z5271 u100 100),Z1030,Z1030⟩,⟨(R u109 Z2110 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z290,Z4327,Z290,Z290⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5602,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2240,(R Z6460 u88 88),Z2240,Z2240⟩,⟨Z3320,Z7138,Z3320,Z3320⟩⟩,⟨⟨Z455,Z4675,Z455,Z455⟩,⟨(R u93 Z1491 93),Z6038,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z6597,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,Z7387,Z3578,Z3578⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5068,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1789,(R (R Z6173 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u120 Z2661 120),Z6773,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3767,(R (R Z7473 u16 16) u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4171,Z7753,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R Z5335 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2158 u46 46),Z6352,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3084 124),Z6950,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z321,(R Z4382 u100 100),Z321,Z321⟩,⟨Z1335,Z5838,Z1335,Z1335⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6492 u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3382,(R (R Z7197 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z504,Z4773,Z504,Z504⟩,⟨(R u29 Z1508 29),Z6070,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z6628,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R (R Z7419 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z767,Z5104,Z767,Z767⟩,⟨Z1829,Z6210,Z1829,Z1829⟩,⟨(R u62 Z2743 62),Z6801,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3866,(R Z7505 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3982,(R Z7645 u88 88),(R u65 Z20 65)⟩,⟨Z921,(R Z5197 u20 20),Z921,Z921⟩,⟨(R u38 (R Z1947 u37 37) 38),Z6266,(R u38 (R Z1947 u37 37) 38),(R u38 (R Z1947 u37 37) 38)⟩,⟨(R u120 Z2877 120),Z6849,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4235,Z7802,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1147 u88 88),Z5436,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2188,Z6398,Z2188,Z2188⟩,⟨(R u124 Z3104 124),Z7004,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z363,Z4452,Z363,Z363⟩,⟨(R u27 Z1369 27),(R Z5982 u88 88),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6542,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3488,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4813,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R Z1631 u16 16) u31 31),(R (R Z6110 u16 16) u80 80),(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨(R u49 Z2576 49),Z6680,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3703,(R (R Z7443 u16 16) u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4025,Z7691,(R u1 Z37 1)⟩,⟨(R Z983 u91 91),Z5229,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u39 Z2037 39),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2934 113),Z6869,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z261,(R Z4292 u20 20),Z261,Z261⟩,⟨(R Z1196 u88 88),Z5516,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2220,Z6434,Z2220,Z2220⟩,⟨Z3264,(R (R Z7076 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z402 u88 88),(R Z4563 u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1457 124),Z6014,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2478,Z6574,Z2478,Z2478⟩,⟨Z3542,Z7351,Z3542,Z3542⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4863 u100 100),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6742,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3738,(R (R Z7459 u16 16) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,Z7736,(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z5298,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z6932 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z297 u102 102),(R Z4332 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1299 93),(R Z5612 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2246 12),(R Z6468 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3331,Z7169,Z3331,Z3331⟩⟩,⟨⟨Z465,Z4753,Z465,Z465⟩,⟨(R u93 Z1495 93),Z6046,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6604,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3593,(R (R Z7402 u16 16) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5078 u20 20) u100 100),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1815 u100 100),Z6180,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2669 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3793,(R (R Z7477 u16 16) u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4196,Z7759,(R u65 Z116 65)⟩,⟨Z1098,(R Z5347 u20 20),Z1098,Z1098⟩,⟨Z2164,Z6360,Z2164,Z2164⟩,⟨(R u124 Z3088 124),Z6962,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z332,Z4399,Z332,Z332⟩,⟨Z1343,Z5910,Z1343,Z1343⟩,⟨(R u109 Z2315 109),Z6500,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3403,(R (R Z7201 u16 16) u80 80),Z3403,Z3403⟩⟩,⟨⟨(R Z508 u76 76),Z4779,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1528 93),Z6078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6638,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R Z774 u80 80),Z5116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1833,Z6218,Z1833,Z1833⟩,⟨(R u120 Z2764 120),(R Z6820 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3875,Z7538,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R Z7654 u88 88),(R u65 Z24 65)⟩,⟨Z926,(R Z5203 u20 20),Z926,Z926⟩,⟨(R u39 Z1984 39),Z6276,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6854,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4259 u20 20),Z7818,(R (R Z193 u76 76) u100 100)⟩,⟨Z1154,Z5457,Z1154,Z1154⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨(R u62 Z3173 62),Z7021,(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨Z372,Z4526,Z372,Z372⟩,⟨(R u27 Z1380 27),Z5990,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2435,Z6550,Z2435,Z2435⟩,⟨Z3495,(R (R Z7299 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4821,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R Z1655 u80 80),Z6118,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),Z6700,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3710,(R (R Z7447 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,Z7699,(R u1 Z41 1)⟩,⟨(R Z988 u91 91),Z5240,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u38 Z2045 38),(R (R Z6308 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u62 Z2952 62),Z6875,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u38 Z267 38),Z4313,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1200,Z5537,Z1200,Z1200⟩,⟨Z2225,Z6442,Z2225,Z2225⟩,⟨(R u62 Z3280 62),(R (R Z7081 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4569 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6022,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R Z2485 u80 80),Z6582,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3550,Z7357,Z3550,Z3550⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5057 u20 20),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1736,Z6154,Z1736,Z1736⟩,⟨Z2628,Z6756,Z2628,Z2628⟩,⟨Z3758,(R (R Z7464 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R Z4151 u100 100),Z7741,Z88⟩,⟨(R Z1041 u88 88),(R (R Z5317 u20 20) u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2139,(R (R Z6336 u16 16) u80 80),Z2139,Z2139⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R Z6936 u16 16) u80 80),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨(R u39 Z304 39),Z4350,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1317,(R Z5710 u100 100),Z1317,Z1317⟩,⟨Z2253,(R Z6476 u88 88),Z2253,Z2253⟩,⟨Z3339,(R (R Z7189 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z475 12),(R Z4758 u100 100),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1499 93),(R Z6054 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R (R Z7409 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R Z719 u80 80),Z5088,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1821,Z6192,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,(R (R Z7482 u16 16) u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,Z7771,(R u65 Z126 65)⟩,⟨Z1108,(R (R Z5375 u20 20) u100 100),Z1108,Z1108⟩,⟨Z2175,Z6368,Z2175,Z2175⟩,⟨(R u124 Z3092 124),(R Z6975 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z347,Z4427,Z347,Z347⟩,⟨Z1348,Z5956,Z1348,Z1348⟩,⟨(R u109 Z2319 109),Z6508,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,Z7239,Z3451,Z3451⟩⟩,⟨⟨Z512,(R Z4788 u20 20),Z512,Z512⟩,⟨(R u93 Z1534 93),Z6084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3654,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3654,Z3654⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5138 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R Z6234 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6830,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,⟨Z3879,(R Z7577 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4007,(R Z7667 u88 88),(R u65 Z28 65)⟩,⟨Z932,(R Z5212 u100 100),Z932,Z932⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z6284,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6858,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4270 u20 20),Z7839,(R u65 Z232 65)⟩,⟨Z1167,(R Z5467 u100 100),Z1167,Z1167⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4530,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z6560,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,⟨Z3501,(R (R Z7305 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z569 12),Z4832,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1659,Z6130,Z1659,Z1659⟩,⟨(R u49 Z2591 49),Z6722,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,(R (R Z7451 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,Z7711,(R u1 Z45 1)⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z2083,(R (R Z6314 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 Z2965 62),Z6891,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z281,Z4318,Z281,Z281⟩,⟨Z1215,Z5567,Z1215,Z1215⟩,⟨Z2236,(R Z6452 u88 88),Z2236,Z2236⟩,⟨(R u120 Z3310 120),(R Z7117 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),Z6590,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,Z7364,Z3566,Z3566⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5062,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1762 u100 100),Z6164,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6764 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3762,(R (R Z7468 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,Z7746,(R u1 Z92 1)⟩,⟨Z1065,(R Z5329 u20 20),Z1065,Z1065⟩,⟨Z2151,(R (R Z6344 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3079 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u39 Z310 39),Z4377,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1327,Z5733,Z1327,Z1327⟩,⟨Z2269,(R Z6484 u88 88),Z2269,Z2269⟩,⟨Z3357,(R (R Z7193 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z492,(R Z4768 u20 20),Z492,Z492⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6062,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2519 113),Z6620,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R (R Z7413 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z724,Z5095,Z724,Z724⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,⟨(R u113 Z2726 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3843,(R (R Z7488 u16 16) u80 80),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4215 u100 100),Z7776,(R u65 Z130 65)⟩,⟨Z1128,(R Z5403 u20 20),Z1128,Z1128⟩,⟨Z2179,Z6380,Z2179,Z2179⟩,⟨(R u124 Z3096 124),Z6991,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4431 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1354,Z5966,Z1354,Z1354⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,Z7250,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z519 12),(R Z4794 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6092,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2553 113),Z6662,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3674,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3674,Z3674⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5150 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1844,Z6242,Z1844,Z1844⟩,⟨(R u120 Z2820 120),Z6840,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3883,Z7614,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3978,(R Z7637 u88 88),(R u1 Z12 1)⟩,⟨(R Z906 u20 20),Z5178,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u38 Z1943 38),Z6258,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2871 120),Z6846,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z173,Z4231,Z7790,Z173⟩,⟨(R Z1144 u88 88),Z5426,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2185,Z6392,Z2185,Z2185⟩,⟨(R u124 Z3101 124),Z7000,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z357,Z4449,Z357,Z357⟩,⟨Z1359,Z5976,Z1359,Z1359⟩,⟨(R u109 Z2356 109),Z6537,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7275,Z3464,Z3464⟩⟩,⟨⟨(R u27 Z531 27),Z4806,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1628 u31 31),Z6102,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u113 Z2558 113),Z6674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,(R (R Z7438 u16 16) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u100 100),(R Z7684 u88 88),(R u65 Z34 65)⟩,⟨Z968,Z5224,Z968,Z968⟩,⟨(R u39 (R u38 Z2032 38) 39),(R (R Z6296 u16 16) u80 80),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,⟨(R u113 Z2927 113),Z6864,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4289 u20 20),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1192,(R Z5511 u100 100),Z1192,Z1192⟩,⟨(R Z2215 u47 47),Z6428,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R (R Z7073 u16 16) u80 80),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z386,Z4535,Z386,Z386⟩,⟨Z1450,Z6008,Z1450,Z1450⟩,⟨Z2472,Z6568,Z2472,Z2472⟩,⟨Z3531,Z7344,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z580 12),Z4854,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z6738,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3733,(R (R Z7456 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4135,Z7733,(R u65 Z66 65)⟩,⟨Z1031,(R Z5272 u100 100),Z1031,Z1031⟩,⟨(R u109 Z2115 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z6905 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z294,Z4328,Z294,Z294⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5603,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2241,(R Z6462 u88 88),Z2241,Z2241⟩,⟨Z3325,Z7139,Z3325,Z3325⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R u93 Z1492 93),Z6040,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z6598,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z671,(R Z5073 u20 20),Z671,Z671⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6174 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2663 124),Z6777,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3771,(R (R Z7474 u16 16) u80 80),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,Z7754,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z5341 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2159 u46 46),(R Z6354 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3085 124),Z6952,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z328,(R Z4383 u100 100),Z328,Z328⟩,⟨Z1336,Z5874,Z1336,Z1336⟩,⟨(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),Z6494,(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61)⟩,⟨Z3395,(R (R Z7198 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z505,(R Z4774 u100 100),Z505,Z505⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6072,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2525 49),Z6630,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R (R Z7421 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R Z771 u80 80),(R Z5105 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1830,Z6212,Z1830,Z1830⟩,⟨(R u62 (R u38 Z2751 38) 62),Z6817,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩,⟨Z3868,Z7518,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R Z7646 u88 88),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5198 u20 20) u100 100),Z922,Z922⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u46 46),Z6268,(R (R u38 (R Z1948 u37 37) 38) u46 46),(R (R u38 (R Z1948 u37 37) 38) u46 46)⟩,⟨(R u120 Z2878 120),Z6850,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4254 u20 20),Z7803,(R Z190 u100 100)⟩,⟨Z1148,Z5437,Z1148,Z1148⟩,⟨Z2189,(R Z6402 u88 88),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7008,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z365,(R Z4514 u100 100),Z365,Z365⟩,⟨(R u27 Z1370 27),(R Z5984 u88 88),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2409 109),Z6544,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R (R Z7296 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z560 u76 76),Z4815,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1639,(R (R Z6112 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u49 Z2577 49),Z6688,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3704,(R (R Z7444 u16 16) u80 80),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,Z7696,(R u1 Z38 1)⟩,⟨(R Z984 u91 91),Z5230,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u39 Z2039 39),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2939 113),Z6872,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4293 u20 20),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1197 u88 88),(R Z5532 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2222,Z6436,Z2222,Z2222⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7077 u16 16) u80 80),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4564 u100 100),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1460 u76 76) u91 91),Z6016,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨Z2482,Z6576,Z2482,Z2482⟩,⟨Z3545,Z7353,Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4883,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u38 Z1723 38),Z6148,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2616 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3739,(R (R Z7460 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4147,Z7738,(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),(R Z5313 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3011 63),(R (R Z6933 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4342,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1304 u91 91),Z5632,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2247,(R Z6470 u88 88),Z2247,Z2247⟩,⟨Z3333,(R (R Z7173 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z471 12),Z4754,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1496 93),Z6048,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z6606,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,(R (R Z7403 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z696 u46 46),(R Z5081 u20 20),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1817 u103 103),Z6182,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3794,(R (R Z7478 u16 16) u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4198,Z7762,(R u65 Z117 65)⟩,⟨Z1099,(R (R Z5363 u20 20) u100 100),Z1099,Z1099⟩,⟨Z2166,Z6362,Z2166,Z2166⟩,⟨(R u124 Z3089 124),Z6964,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z334,Z4402,Z334,Z334⟩,⟨Z1344,Z5914,Z1344,Z1344⟩,⟨(R u109 Z2316 109),Z6502,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R Z7203 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z509 u76 76),(R Z4784 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1529 93),Z6080,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z6640,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3649,Z3649⟩⟩,⟨⟨Z776,(R Z5117 u100 100),Z776,Z776⟩,⟨Z1834,Z6220,Z1834,Z1834⟩,⟨(R u120 Z2773 120),(R Z6822 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3876,Z7547,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R Z7655 u88 88),(R u65 Z25 65)⟩,⟨Z927,Z5208,Z927,Z927⟩,⟨(R u39 Z1987 39),Z6278,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6855,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4260 u20 20),Z7819,(R u1 Z195 1)⟩,⟨Z1155,Z5458,Z1155,Z1155⟩,⟨Z2199,Z6412,Z2199,Z2199⟩,⟨(R u62 Z3176 62),Z7030,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4527,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R u27 Z1381 27) u31 31),Z5992,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R (R Z2456 u46 46) u47 47),Z6552,(R (R Z2456 u46 46) u47 47),(R (R Z2456 u46 46) u47 47)⟩,⟨Z3496,(R (R Z7300 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z564 u91 91),Z4827,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6120,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6714,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3713,(R (R Z7448 u16 16) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4031,Z7703,(R u1 Z42 1)⟩,⟨Z1017,Z5241,Z1017,Z1017⟩,⟨Z2048,(R (R Z6309 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u62 Z2953 62),Z6877,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z268,Z4314,Z268,Z268⟩,⟨Z1203,(R Z5545 u100 100),Z1203,Z1203⟩,⟨Z2231,Z6444,Z2231,Z2231⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7100,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4571 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1484 93),Z6024,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2486 u80 80),Z6584,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3551,Z7361,Z3551,Z3551⟩⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨(R (R Z1759 u100 100) u102 102),Z6156,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6757,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3759,(R (R Z7465 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4152 u100 100),Z7742,(R u1 Z89 1)⟩,⟨Z1042,(R Z5320 u20 20),Z1042,Z1042⟩,⟨Z2144,(R (R Z6340 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u124 Z3028 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u39 Z307 39),Z4351,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1321,(R Z5711 u100 100),Z1321,Z1321⟩,⟨(R u12 Z2255 12),(R Z6478 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3351,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z476,Z4761,Z476,Z476⟩,⟨(R u29 Z1501 29),(R Z6056 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z6614,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R (R Z7410 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z720 u80 80),Z5089,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3808,(R (R Z7484 u16 16) u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,Z7773,(R u65 Z127 65)⟩,⟨Z1111,(R (R Z5376 u20 20) u100 100),Z1111,Z1111⟩,⟨Z2176,Z6374,Z2176,Z2176⟩,⟨(R u124 Z3093 124),Z6982,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4428,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1349,Z5958,Z1349,Z1349⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,Z7240,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4789 u20 20) u100 100),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1581 93),Z6086,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3656,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5141,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1838,(R (R Z6236 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6831,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,⟨Z3880,Z7596,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4008,(R Z7668 u88 88),(R u65 Z29 65)⟩,⟨Z933,Z5215,Z933,Z933⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6288,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨(R u49 Z2895 49),Z6860,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4272 u20 20),Z7842,(R u65 Z233 65)⟩,⟨(R Z1170 u31 31),(R Z5468 u100 100),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R Z2210 u47 47),Z6420,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4531,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1414 27),Z6000,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R Z2460 u16 16) u47 47),Z6562,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3505,(R (R Z7306 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z573 12),Z4833,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6724,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R (R Z7452 u16 16) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u20 20),Z7716,(R u65 Z62 65)⟩,⟨Z1024,Z5262,Z1024,Z1024⟩,⟨(R u45 Z2084 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6892,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z284,Z4320,Z284,Z284⟩,⟨(R (R Z1223 u20 20) u56 56),Z5572,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2237,(R Z6454 u88 88),Z2237,Z2237⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),Z4655,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),Z6032,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),Z6592,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3569,Z7371,Z3569,Z3569⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5063 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1763 u102 102),Z6168,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6769,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3763,(R (R Z7469 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4167,Z7747,(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2152,(R (R Z6346 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3080 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4378,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1328,Z5738,Z1328,Z1328⟩,⟨(R u124 Z2271 124),(R Z6486 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3359,(R (R Z7194 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z495,Z4769,Z495,Z495⟩,⟨(R u29 Z1505 29),Z6064,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6622,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,(R (R Z7414 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5096,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1826,Z6202,Z1826,Z1826⟩,⟨Z2731,(R (R Z6790 u16 16) u80 80),Z2731,Z2731⟩,⟨Z3847,Z7497,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z141,(R Z4216 u100 100),Z7777,Z141⟩,⟨Z1139,Z5418,Z1139,Z1139⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨(R u124 Z3097 124),Z6992,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4432 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z5968,Z1355,Z1355⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7257,Z3458,Z3458⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4799,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3675,(R (R Z7434 u16 16) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5151 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6246 u88 88),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6841,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3884,Z7617,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38253 ok38253)
