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
private def s24829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898685172187152) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 13154607172) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 47834326425623) (lf 13153894448) (lf 47834326425623) (lf 47834326425623)) (lf 3260681)) (node (node (lf 1188989885118226438) (lf 756691609286066204) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 93091568025198314593337364) (lf 1107976778201088038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1153045214564942032) (lf 7674737355146901635140) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)) (node (node (lf 26939175854089) (lf 137997836484616) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953575599) (lf 1062963871671484496) (lf 12953575599) (lf 12953575599)) (lf 1621353597059760200) (lf 9663963152)) (node (node (lf 1279038238836817932) (lf 85221681004558) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7315529741) (lf 135249326424076) (lf 7315529741) (lf 7315529741)) (lf 16577781975) (lf 95668786454574))) (node (node (node (lf 7158066364012550996100) (lf 116558702215196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 16846274670) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061472918) (lf 127556503011396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490077)) (node (node (lf 13624270987) (lf 7896071241543333707806) (lf 13624270987) (lf 13624270987)) (node (lf 7986421783) (lf 134150821412912) (lf 7986421783) (lf 7986421783)) (node (lf 1990891) (lf 9445831962804215513176) (lf 1990891) (lf 1990891)) (lf 3359063)) (node (node (lf 114358941221000) (lf 1098963530357309448) (lf 114358941221000) (lf 114358941221000)) (node (lf 565315) (lf 1130533264412213352) (lf 565315) (lf 565315)) (lf 893029) (lf 10940039198)) (node (node (lf 999886538786652302) (lf 1098963530759962638) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 794705) (lf 8707754992490189996044) (lf 794705) (lf 794705)) (lf 16443580601) (lf 107213927022636))) (node (node (node (lf 10000375941) (lf 1376328) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 891802896575283236) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810635) (lf 134154915053656) (lf 1810635) (lf 1810635)) (lf 3227943)) (node (node (lf 95118293082253) (lf 6641611587432091074604) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548467) (lf 936856485035114564) (lf 1548467) (lf 1548467)) (lf 16443580645) (lf 3162467)) (node (node (lf 117108525670533) (lf 85221546786828) (lf 117108525670533) (lf 117108525670533)) (node (lf 5839069255) (lf 107761266884616) (lf 5839069255) (lf 5839069255)) (lf 16040927441) (lf 1597512)) (node (node (lf 99517413531813) (lf 1130533258775068692) (lf 99517413531813) (lf 99517413531813)) (node (lf 102158438002440724053245970) (lf 140747018862606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1711438234930479164) (lf 105564055601216))) (node (node (node (lf 4765048839) (lf 123156980039726) (lf 4765048839) (lf 4765048839)) (node (lf 1369121227842879504) (lf 1130504672680280102) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14967038111) (lf 9445624768634053771300) (lf 14967038111) (lf 14967038111)) (lf 3359035)) (node (node (lf 87420906365067) (lf 963869282075738164) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362575925) (lf 972886381565771846) (lf 4362575925) (lf 4362575925)) (lf 7449927751) (lf 3187075)) (node (node (lf 86871553228934) (lf 1071941932861472780) (lf 86871553228934) (lf 86871553228934)) (node (lf 57730333745223) (lf 9445831918823750402056) (lf 57730333745223) (lf 57730333745223)) (lf 9224480056519836713138) (lf 107212853280796)) (node (node (lf 783718705347707014) (lf 1130522263792844822) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 117112149942421) (lf 107763145932836) (lf 117112149942421) (lf 117112149942421)) (lf 17248821441) (lf 11275468816)))) (node (node (node (node (lf 1204357) (lf 7084333429808762830864) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 16845946950) (lf 1400875) (lf 1400875)) (node (lf 12617969311018801217558) (lf 15972810800) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3178765)) (node (node (lf 756683911430455428) (lf 1008898685977493532) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 134702591025317) (lf 138001863180336) (lf 134702591025317) (lf 134702591025317)) (node (lf 942183) (lf 9445669822222513602628) (lf 942183) (lf 942183)) (lf 3440973)) (node (node (lf 44531361882121) (lf 891797947497889800) (lf 44531361882121) (lf 44531361882121)) (node (lf 70922862534705) (lf 1098992668690514000) (lf 70922862534705) (lf 70922862534705)) (lf 1908967) (lf 92369916657680)) (node (node (lf 103914386137229) (lf 891797947900542990) (lf 103914386137229) (lf 103914386137229)) (node (lf 182526178623500) (lf 8707601870102859120652) (lf 182526178623500) (lf 182526178623500)) (lf 16577896665) (lf 11275624520))) (node (node (node (lf 2483101701) (lf 94568603549726) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 16846340214) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603593) (lf 114362497499206) (lf 48934106603593) (lf 48934106603593)) (lf 3440927)) (node (node (lf 3020005387) (lf 94569274867756) (lf 3020005387) (lf 3020005387)) (node (lf 1396146674166186006) (lf 891813891691561016) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 82814444134824463330082835) (lf 698136016963354636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1630403) (lf 1108013062084804712) (lf 1630403) (lf 1630403)) (lf 130307833233580) (lf 11544059948)) (node (node (lf 303139) (lf 1130493676355878932) (lf 303139) (lf 303139)) (node (lf 6510223377) (lf 9445795892225754628108) (lf 6510223377) (lf 6510223377)) (lf 17248755897) (lf 864786796906020910))) (node (node (node (lf 13221666949) (lf 95669054717996) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 1044925283906158628) (lf 131404458746023) (lf 131404458746023)) (node (lf 2056415) (lf 135255500439656) (lf 2056415) (lf 2056415)) (lf 3375405)) (node (node (lf 774698310208405636) (lf 7822230229749414133804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564851) (lf 1044942876092203076) (lf 1564851) (lf 1564851)) (lf 15906676933) (lf 3178857)) (node (node (lf 954848892909928580) (lf 1130511268005314572) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 126458200121538) (lf 127552476479496) (lf 126458200121538) (lf 126458200121538)) (lf 17248919761) (lf 15033172003)) (node (node (lf 125906229469349) (lf 16845553686) (lf 125906229469349) (lf 125906229469349)) (node (lf 16309215443) (lf 127553281785876) (lf 16309215443) (lf 16309215443)) (lf 8658018415) (lf 954870336271843392))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (node (lf 942131) (lf 1130512369261789222) (lf 942131) (lf 942131)) (node (lf 193522637217872) (lf 9445669805729839185958) (lf 193522637217872) (lf 193522637217872)) (lf 3375425)) (node (node (lf 96217938927759) (lf 698136016694919176) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074925) (lf 1062958374113345606) (lf 4094074925) (lf 4094074925)) (lf 16040927463) (lf 3416479)) (node (node (lf 117658348609670) (lf 1107970729880502284) (lf 117658348609670) (lf 117658348609670)) (node (lf 57729796874309) (lf 7305550241306580729868) (lf 57729796874309) (lf 57729796874309)) (lf 7852564533) (lf 774706001822973982)) (node (node (lf 101716168335525) (lf 1071941933532561430) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510330671253) (lf 129753378816036) (lf 121510330671253) (lf 121510330671253)) (lf 3195139) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 7822284257551779889168) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 14496235547) (lf 15772000427) (lf 15772000427)) (node (lf 122610110881991) (lf 108863999754296) (lf 122610110881991) (lf 122610110881991)) (lf 3457297)) (node (node (lf 92368641532038) (lf 864776895194464284) (lf 92368641532038) (lf 92368641532038)) (node (lf 9002857885867424759956) (lf 138002668585008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1925349) (lf 9445669823322025230406) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 79724190736521) (lf 972862740790706184) (lf 79724190736521) (lf 79724190736521)) (node (lf 1441222253865304112) (lf 1044953871208480856) (lf 1441222253865304112) (lf 1441222253865304112)) (lf 1908905) (lf 878307490117713936)) (node (node (lf 990895282651873420) (lf 972862741193359374) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7449747471) (lf 8707610877302113878028) (lf 7449747471) (lf 7449747471)) (lf 17249001657) (lf 783720904101576748))) (node (node (node (lf 4630618117) (lf 10603790366) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 747687708499165220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709622509781) (lf 135253218738246) (lf 123709622509781) (lf 123709622509781)) (lf 3178789)) (node (node (lf 1946263557) (lf 95668786495534) (lf 1946263557) (lf 1946263557)) (node (lf 1515577) (lf 1130522266074546232) (lf 1515577) (lf 1515577)) (lf 7047258181) (lf 3490139)) (node (node (lf 1220629) (lf 698140415009931276) (lf 1220629) (lf 1220629)) (node (lf 5704851525) (lf 1130537662727225452) (lf 5704851525) (lf 5704851525)) (lf 909359) (lf 13087653934)) (node (node (lf 1368227) (lf 882790749048438804) (lf 1368227) (lf 1368227)) (node (lf 53331750363153) (lf 9529851918) (lf 53331750363153) (lf 53331750363153)) (lf 1153056760913395896) (lf 107214061240366))) (node (node (node (lf 1543577607) (lf 116559775957036) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 1071946881670430756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056395) (lf 140753327095916) (lf 2056395) (lf 2056395)) (lf 3211569)) (node (node (lf 1171471) (lf 810743595270570030) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 1071964473856475204) (lf 1466539) (lf 1466539)) (lf 15369543845) (lf 3309929)) (node (node (lf 954862087519248516) (lf 1130517865075179532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1035945575395639430) (lf 9445480638052814864392) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140753462198480) (lf 711654507528044572)) (node (node (lf 8412526037914533249156) (lf 85222217875478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 64327135158293) (lf 140747421515796) (lf 64327135158293) (lf 64327135158293)) (lf 25636552814) (lf 1008913531800387648))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (node (lf 1089970077883973778) (lf 1130522264866586662) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 141302345490641) (lf 1153029265336860720) (lf 141302345490641) (lf 141302345490641)) (lf 3522881)) (node (node (lf 711647915559436422) (lf 1130485978969063432) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 499757) (lf 1098987171132375110) (lf 499757) (lf 499757)) (lf 16577847527) (lf 3539325)) (node (node (lf 253979) (lf 698140415144149006) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 90169349013516) (lf 57729259970569) (lf 57729259970569)) (lf 16443662517) (lf 864777994370547742)) (node (node (lf 128105521160359) (lf 11007123492) (lf 128105521160359) (lf 128105521160359)) (node (lf 9002984002601856041108) (lf 107763280150566) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3416479) (lf 123154966773776)))) (node (node (node (node (lf 1335435) (lf 95667980976156) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 16846225512) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571270) (lf 140749837434936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375389)) (node (node (lf 2885804043) (lf 92369580523550) (lf 2885804043) (lf 2885804043)) (node (lf 3825623079) (lf 129752774836272) (lf 3825623079) (lf 3825623079)) (node (lf 1925351) (lf 9445705857616602398800) (lf 1925351) (lf 1925351)) (lf 3293523)) (node (node (lf 79724123619464) (lf 1062934733338279944) (lf 79724123619464) (lf 79724123619464)) (node (lf 140750441922748) (lf 1130534362850115672) (lf 140750441922748) (lf 140750441922748)) (lf 16040943819) (lf 10940022812)) (node (node (lf 157232243359766) (lf 1062934733740933134) (lf 157232243359766) (lf 157232243359766)) (node (lf 183625824469006) (lf 7969876222341210996748) (lf 183625824469006) (lf 183625824469006)) (lf 17248985321) (lf 864785697394393132))) (node (node (node (lf 9463472261) (lf 11544100908) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 828752501791981604) (lf 26941189349415) (lf 26941189349415)) (node (lf 123159866687700) (lf 134154378182736) (lf 123159866687700) (lf 123159866687700)) (lf 3309861)) (node (node (lf 95117487743115) (lf 1008911880922333248) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622761) (lf 1130537659237564472) (lf 12416622761) (lf 12416622761)) (lf 7852564549) (lf 3408225)) (node (node (lf 99516339626131) (lf 738675560435449868) (lf 99516339626131) (lf 99516339626131)) (node (lf 116561454579844) (lf 76974940848136) (lf 116561454579844) (lf 116561454579844)) (lf 16040960233) (lf 12886237248)) (node (node (lf 10773132750418740527108) (lf 936833944576983060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839167571) (lf 118756785979406) (lf 5839167571) (lf 5839167571)) (lf 2056435) (lf 98960878764067))) (node (node (node (lf 2617368583) (lf 105564793733166) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365777) (lf 1153011674963247140) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101304989) (lf 140753998184566) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 2080497675) (lf 963865983540854830) (lf 2080497675) (lf 2080497675)) (node (lf 2056363) (lf 1130538759554515012) (lf 2056363) (lf 2056363)) (lf 7986815079) (lf 3482023)) (node (node (lf 5838659603) (lf 1130531059214909452) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 9445669789237164769288) (lf 40136939708425) (lf 40136939708425)) (lf 7986896979) (lf 864780749122306076)) (node (node (lf 96218610196615) (lf 891797948437413910) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135043605) (lf 135249997512726) (lf 64327135043605) (lf 64327135043605)) (lf 8657838145) (lf 1008922877850550356))) (node (node (node (lf 1188959098322862084) (lf 15033172040) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638464533) (lf 1130533259983028262) (lf 31339638464533) (lf 31339638464533)) (node (lf 141302345441489) (lf 7305793459875714990136) (lf 141302345441489) (lf 141302345441489)) (lf 3293509)) (node (node (lf 783713206178758790) (lf 1130493675550572552) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559197) (lf 972891879123910736) (lf 12953559197) (lf 12953559197)) (lf 16577781927) (lf 3441023)) (node (node (lf 1302683) (lf 738675560569667598) (lf 1302683) (lf 1302683)) (node (lf 57730333745161) (lf 108861046964236) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 963857187447791646)) (node (node (lf 128104447385737) (lf 1269808) (lf 128104447385737) (lf 128104447385737)) (node (lf 48934106587207) (lf 130853024677926) (lf 48934106587207) (lf 48934106587207)) (lf 3547567) (lf 711647910793822224))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6420241635954756255760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 16845930564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 65426781003799) (lf 13288128560) (lf 65426781003799) (lf 65426781003799)) (lf 3293449)) (node (node (lf 1188989885118226436) (lf 7084261378811794538524) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 101716973740197) (lf 1130538757541249062) (lf 101716973740197) (lf 101716973740197)) (node (lf 1153045214564909264) (lf 8560181070686570725444) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3342663)) (node (node (lf 44531361898505) (lf 1130504670667014152) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575583) (lf 1130533262801600592) (lf 12953575583) (lf 12953575583)) (lf 1621353597059760200) (lf 10939924496)) (node (node (lf 1279055281468424212) (lf 1130504671069667342) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 7315431437) (lf 140746884644876) (lf 7315431437) (lf 7315431437)) (lf 135805928259798) (lf 107214062026798))) (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 16846323828) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 129755526299716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845)) (node (node (lf 7453250302387237781643) (lf 8265006123018195828766) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3422871575) (lf 138005084799024) (lf 3422871575) (lf 3422871575)) (node (lf 1925315) (lf 9445831973799331790956) (lf 1925315) (lf 1925315)) (lf 3408215)) (node (node (lf 1204243) (lf 1130537656016338952) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 1071984265065775208) (lf 581699) (lf 581699)) (lf 892973) (lf 10603749406)) (node (node (lf 999903581552459926) (lf 1107970730014720014) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 663569) (lf 9445624755439914237964) (lf 663569) (lf 663569)) (lf 16443449529) (lf 954857689941966892))) (node (node (node (lf 11074117765) (lf 14228455508) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 1130512369127571492) (lf 25841409253391) (lf 25841409253391)) (node (lf 2056413) (lf 135254426697816) (lf 2056413) (lf 2056413)) (lf 3309863)) (node (node (lf 95118293049477) (lf 783720897994670124) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548459) (lf 1130517868833275972) (lf 1548459) (lf 1548459)) (lf 15638241477) (lf 3195235)) (node (node (lf 117110136348821) (lf 137998104920076) (lf 117110136348821) (lf 117110136348821)) (node (lf 6912925767) (lf 108860778528776) (lf 6912925767) (lf 6912925767)) (lf 17248936145) (lf 14228414548)) (node (node (lf 95119098552453) (lf 1130537656821645332) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430150867) (lf 108861583835156) (lf 14430150867) (lf 14430150867)) (lf 208915800162364) (lf 105557948653632))) (node (node (node (lf 9597689991) (lf 105565196386356) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474381430800) (lf 882796796832153638) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1843297) (lf 9445705833427346587684) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 96216999387275) (lf 1008905279020531764) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362575917) (lf 1130522267014070342) (lf 4362575917) (lf 4362575917)) (lf 7449927719) (lf 3219847)) (node (node (lf 963857191810515078) (lf 1130534357749841932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933166964745) (lf 78074720927756) (lf 48933166964745) (lf 48933166964745)) (lf 2007157) (lf 954848888547205148)) (node (node (lf 8486285992611741450374) (lf 1044920335768289302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704738771141) (lf 108862657576996) (lf 134704738771141) (lf 134704738771141)) (lf 17248821441) (lf 94567664025616)))) (node (node (node (node (lf 1335429) (lf 783705504831881232) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 13959299099) (lf 3154485291) (lf 3154485291)) (node (lf 12618104419557713788950) (lf 16509747248) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195149)) (node (node (lf 79174032212100) (lf 6641602571436743295004) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702322458773) (lf 108862053597232) (lf 134702322458773) (lf 134702322458773)) (node (lf 843843) (lf 9445705851019532632132) (lf 843843) (lf 843843)) (lf 3457357)) (node (node (lf 44533509398541) (lf 1130512367248523272) (lf 44533509398541) (lf 44533509398541)) (node (lf 1441187618913452080) (lf 1130537660848177232) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15638257833) (lf 783715955024183312)) (node (node (lf 846763051944411276) (lf 1130512367651176462) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 182526178525196) (lf 7231871351402665394188) (lf 182526178525196) (lf 182526178525196)) (lf 16577896633) (lf 13087604808))) (node (node (node (lf 4630585349) (lf 95668115193886) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 17180917787) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348809) (lf 118760544075846) (lf 53332287348809) (lf 53332287348809)) (lf 3473695)) (node (node (lf 24740957921293) (lf 963864889532268588) (lf 24740957921293) (lf 24740957921293)) (node (lf 1396180759429398566) (lf 1130512370469748792) (lf 1396180759429398566) (lf 1396180759429398566)) (lf 1876069) (lf 3391835)) (node (node (lf 10134659219) (lf 1130481581190922252) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1130538761970434152) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 11543273516)) (node (node (lf 319523) (lf 1130494775867523092) (lf 319523) (lf 319523)) (node (lf 6510223433) (lf 82472901722126) (lf 6510223433) (lf 6510223433)) (lf 15638143161) (lf 878307492130979886))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1130531060825522212) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826971) (lf 140753058660456) (lf 1826971) (lf 1826971)) (lf 3457325)) (node (node (lf 774704907479523466) (lf 8265006130714777223212) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564843) (lf 1130531062973005892) (lf 1564843) (lf 1564843)) (lf 15906676901) (lf 3211625)) (node (node (lf 954862087519248530) (lf 891797947766325260) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 117661100425350) (lf 135249057988616) (lf 117661100425350) (lf 117661100425350)) (lf 17248886993) (lf 15033720928)) (node (node (lf 99517413499013) (lf 738675561106538518) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430134419) (lf 129752305074196) (lf 14430134419) (lf 14430134419)) (lf 210015311806574) (lf 963875879145463872))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 936839992360697894) (lf 12148170899) (lf 12148170899)) (node (lf 1585337444088873040) (lf 9445705834526858215462) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3408193)) (node (node (lf 96217938911371) (lf 1130481580922486792) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074909) (lf 1130533262130511942) (lf 4094074909) (lf 4094074909)) (lf 16577798375) (lf 3441021)) (node (node (lf 963857191810515078) (lf 1130538755796418572) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120437257) (lf 7969633027961332547596) (lf 44535120437257) (lf 44535120437257)) (lf 7852433461) (lf 878296495940796446)) (node (node (lf 92919941079177) (lf 1130534358420930582) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704470204565) (lf 135250937036836) (lf 134704470204565) (lf 134704470204565)) (lf 3219847) (lf 9664266256)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 14496784472) (lf 11745452171) (lf 11745452171)) (node (lf 135804250415303) (lf 114361557975096) (lf 135804250415303) (lf 135804250415303)) (lf 3522835)) (node (node (lf 92368641532036) (lf 7822284264148849655836) (lf 92368641532036) (lf 92368641532036)) (node (lf 9002839869819446395028) (lf 138003205521456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990885) (lf 9445705852119044259910) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 114908697059469) (lf 1130522262853320712) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115624304824) (lf 1130531064315183192) (lf 106115624304824) (lf 106115624304824)) (lf 7449976939) (lf 79169669586960)) (node (node (lf 8117414155484147122316) (lf 1130522263255973902) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7449665551) (lf 7231952416195958210572) (lf 7449665551) (lf 7449665551)) (lf 16577798361) (lf 783720897659125804))) (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1130494776941264932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564384981) (lf 140750776959046) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 3020136461) (lf 98967321378868) (lf 3020136461) (lf 3020136461)) (node (lf 4362543157) (lf 1130531062167699512) (lf 4362543157) (lf 4362543157)) (lf 7047258149) (lf 3539291)) (node (node (lf 29139004465171) (lf 1130485979237498892) (lf 29139004465171) (lf 29139004465171)) (node (lf 6778691653) (lf 1130537662861443182) (lf 6778691653) (lf 6778691653)) (lf 16040943791) (lf 12080930868)) (node (node (lf 1400995) (lf 1130511268542185492) (lf 1400995) (lf 1400995)) (node (lf 15101206673) (lf 107761669537806) (lf 15101206673) (lf 15101206673)) (lf 1108019664322756792) (lf 954858784151855150))) (node (node (node (lf 2617319431) (lf 117659287601196) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1130534359360454692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663131) (lf 135255903092846) (lf 1663131) (lf 1663131)) (lf 3244337)) (node (node (lf 25840603766799) (lf 864786790799114286) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466523) (lf 1130534361507938372) (lf 1466523) (lf 1466523)) (lf 9003074085041038983332) (lf 3342697)) (node (node (lf 1237015) (lf 972862741059141644) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 1152996279987863560) (lf 44535120453701) (lf 44535120453701)) (lf 140753462165712) (lf 774704902311346204)) (node (node (lf 8412526040113556504708) (lf 1130504671606538262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 64327403610181) (lf 9445705824631253565460) (lf 64327403610181) (lf 64327403610181)) (lf 2105473) (lf 117653516124227))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 1044926383417786406) (lf 1482805) (lf 1482805)) (node (lf 123709890961617) (lf 1153030364848504880) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 783705509597364358) (lf 10402988040) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 499741) (lf 1130537660177088582) (lf 499741) (lf 499741)) (lf 16040911047) (lf 3359103)) (node (node (lf 221203) (lf 1130485979371716622) (lf 221203) (lf 221203)) (node (lf 57730333810761) (lf 91268860657676) (lf 57730333810761) (lf 57730333810761)) (lf 16443547829) (lf 86866250981406)) (node (node (lf 128104447402121) (lf 16845668388) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 108862791794726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251) (lf 7084252365015470014480)))) (node (node (node (node (lf 1597579) (lf 98966515908636) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 15838961772) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191327264458147414166) (lf 108864805060676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391773)) (node (node (lf 9813857012692421804043) (lf 6420241643651337650206) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 7986421811) (lf 138004547862576) (lf 7986421811) (lf 7986421811)) (node (lf 1990887) (lf 9445804936808404729936) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 936828446616682632) (lf 1130533257969762312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140750441922744) (lf 1130537661385048152) (lf 140750441922744) (lf 140750441922744)) (lf 1941613) (lf 10469531676)) (node (node (lf 157232243359758) (lf 1130533258372415502) (lf 157232243359758) (lf 157232243359758)) (node (lf 183625824387086) (lf 8560172032700990390284) (lf 183625824387086) (lf 183625824387086)) (lf 17248985305) (lf 878307491996762156))) (node (node (node (lf 10000343173) (lf 11678318638) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 1130504672546062372) (lf 61026184060971) (lf 61026184060971)) (node (lf 23220338714) (lf 135253889826896) (lf 23220338714) (lf 23220338714)) (lf 3326245)) (node (node (lf 95118293049483) (lf 116559507521608) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526441) (lf 1130538758749208632) (lf 12953526441) (lf 12953526441)) (lf 7852564517) (lf 3490145)) (node (node (lf 117108525670547) (lf 1130493675819008012) (lf 117108525670547) (lf 117108525670547)) (node (lf 125357547602052) (lf 78074452492296) (lf 125357547602052) (lf 125357547602052)) (lf 17248936173) (lf 12885450816)) (node (node (lf 10773348927599370608674) (lf 1130522263658627092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5704933395) (lf 127552879132686) (lf 5704933395) (lf 5704933395)) (lf 2056427) (lf 954862087988478004))) (node (node (node (lf 4764852231) (lf 11677532206) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622097) (lf 91262686642203) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832803997) (lf 8781397866791225835556) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 3154239499) (lf 1008901980485648430) (lf 3154239499) (lf 3154239499)) (node (lf 2056347) (lf 1153029267149291588) (lf 2056347) (lf 2056347)) (lf 7047274567) (lf 3277173)) (node (node (lf 5838725143) (lf 1062926485121359884) (lf 5838725143) (lf 5838725143)) (node (lf 48933703852103) (lf 9445705818034183798792) (lf 48933703852103) (lf 48933703852103)) (lf 16577896691) (lf 864776894858919964)) (node (node (lf 127005338443943) (lf 1130512368188047382) (lf 127005338443943) (lf 127005338443943)) (node (lf 12544308436063486623812) (lf 140747555733526) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8657838145) (lf 1008923977362178134))) (node (node (node (lf 9740205138888510980100) (lf 117661971955796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 1071947981182058534) (lf 64325255864357) (lf 64325255864357)) (node (lf 9445746397716005191888) (lf 7674728341350577111096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342661)) (node (node (lf 1187857) (lf 747682759421771784) (lf 1187857) (lf 1187857)) (node (lf 12685058221) (lf 1130522267685158992) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 3473791)) (node (node (lf 1269907) (lf 1130493675953225742) (lf 1269907) (lf 1269907)) (node (lf 128656485138570) (lf 114358605185036) (lf 128656485138570) (lf 128656485138570)) (lf 974951) (lf 94569275613228)) (node (node (lf 128105521160329) (lf 2056240) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426915254343) (lf 135251071254566) (lf 65426915254343) (lf 65426915254343)) (lf 3178761) (lf 783718703803252752))))) (node (node (node (node (node (lf 1106053) (lf 6641602564839673528336) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 13288128539) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 65426780905495) (lf 13959299120) (lf 65426780905495) (lf 65426780905495)) (lf 3326217)) (node (node (lf 92918464454791) (lf 783718704608559132) (lf 92918464454791) (lf 92918464454791)) (node (lf 103916265447589) (lf 138001057775664) (lf 103916265447589) (lf 103916265447589)) (node (lf 1153045214430691536) (lf 9445624786226239815748) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375437)) (node (node (lf 44533509398543) (lf 882790748243132424) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819226783) (lf 1071971070926241872) (lf 12819226783) (lf 12819226783)) (lf 197919140266056) (lf 9664225296)) (node (node (lf 1279055281468424204) (lf 882790748645785614) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 182526178623556) (lf 7305649320498383061004) (lf 182526178623556) (lf 182526178623556)) (lf 17249001717) (lf 98967322124340))) (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 16509747227) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777753) (lf 135253084520516) (lf 1777753) (lf 1777753)) (lf 3359007)) (node (node (lf 1155085) (lf 783720904437121068) (lf 1155085) (lf 1155085)) (node (lf 7986372631) (lf 135250333057072) (lf 7986372631) (lf 7986372631)) (lf 1925283) (lf 3424599)) (node (node (lf 1543675923) (lf 1107970729612066824) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 1130534363923857512) (lf 680003) (lf 680003)) (lf 15906726061) (lf 1376419)) (node (node (lf 999903581552459918) (lf 1130538755930636302) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6510223433) (lf 8560262104693537964044) (lf 6510223433) (lf 6510223433)) (lf 17248887001) (lf 810743601377476654))) (node (node (node (lf 13221601413) (lf 14362673238) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 972867689868099620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810587) (lf 140751984918616) (lf 1810587) (lf 1810587)) (lf 3326247)) (node (node (lf 6346382602072256233604) (lf 8264925065921484406828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1548443) (lf 972885282054144068) (lf 1548443) (lf 1548443)) (lf 15638241445) (lf 3309923)) (node (node (lf 117110136283269) (lf 828747552983023628) (lf 117110136283269) (lf 117110136283269)) (node (lf 5839052807) (lf 114358336749576) (lf 5839052807) (lf 5839052807)) (lf 17248919785) (lf 14227767363)) (node (node (lf 125905692598437) (lf 1130538756333289492) (lf 125905692598437) (lf 125905692598437)) (node (lf 16309199059) (lf 114359142055956) (lf 16309199059) (lf 16309199059)) (lf 208915800096828) (lf 107215269199936))) (node (node (node (lf 10134560903) (lf 12080185396) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1130511269750145062) (lf 1466419) (lf 1466419)) (node (lf 1585337444088873040) (lf 9445615762534310641702) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3473723)) (node (node (lf 87420906365063) (lf 698134917183275016) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362575901) (lf 1044943975603830854) (lf 4362575901) (lf 4362575901)) (lf 7986798663) (lf 3375485)) (node (node (lf 117658348609682) (lf 1098963530625744908) (lf 117658348609682) (lf 117658348609682)) (node (lf 57729259986953) (lf 6051171644292049518604) (lf 57729259986953) (lf 57729259986953)) (lf 7852679253) (lf 963856087936163868)) (node (node (lf 1035920284480454790) (lf 1130531059885998102) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119311307415701) (lf 114360215797796) (lf 119311307415701) (lf 119311307415701)) (lf 3162371) (lf 95667175669776)))) (node (node (node (node (lf 1597573) (lf 7895990169053459496976) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 13959913552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104419007622332438) (lf 17180917808) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162383)) (node (node (lf 756683911430455428) (lf 774704902646890524) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6936804533563976614036) (lf 138001997414448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 106994141370981130044981282) (lf 9445777908613570691140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490125)) (node (node (lf 44533509398537) (lf 936833943771676680) (lf 44533509398537) (lf 44533509398537)) (node (lf 11806492703664571351088) (lf 1107999867945271376) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1908965) (lf 810737552788455440)) (node (node (lf 990878240020267148) (lf 936833944174329870) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7449747527) (lf 7305658327697637818380) (lf 7449747527) (lf 7449747527)) (lf 17249001705) (lf 117659019796566))) (node (node (node (lf 1409392645) (lf 98966650126366) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 17181139072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53332287332425) (lf 127556637229126) (lf 53332287332425) (lf 53332287332425)) (lf 3490079)) (node (node (lf 1946296333) (lf 1008900885806055468) (lf 1946296333) (lf 1946296333)) (node (lf 1396180759429398550) (lf 936849887965347896) (lf 1396180759429398550) (lf 1396180759429398550)) (lf 7315726437) (lf 3440987)) (node (node (lf 12013723795) (lf 698139315498287116) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 1071986464089030764) (lf 1728707) (lf 1728707)) (lf 909419) (lf 13087637548)) (node (node (lf 352291) (lf 137998641790996) (lf 352291) (lf 352291)) (node (lf 5436416017) (lf 90169483231246) (lf 5436416017) (lf 5436416017)) (lf 1153056760913527000) (lf 95668450951214))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 1062939682415673380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056403) (lf 134156257230956) (lf 2056403) (lf 2056403)) (lf 3506477)) (node (node (lf 774704907278172292) (lf 963864884029227052) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564827) (lf 1062957274601717828) (lf 1564827) (lf 1564827)) (lf 16443547845) (lf 3228009)) (node (node (lf 954862087049461892) (lf 1130512367516958732) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 126457193447558) (lf 140746616209416) (lf 126457193447558) (lf 126457193447558)) (lf 140753462198504) (lf 15033172035)) (node (node (lf 125906229502117) (lf 1130493676490096662) (lf 125906229502117) (lf 125906229502117)) (node (lf 1744981) (lf 134150351650836) (lf 1744981) (lf 1744981)) (lf 25636634742) (lf 963877535526600768))) (node (node (node (lf 11208351879) (lf 12885491776) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 1130517866820010022) (lf 16308936883) (lf 16308936883)) (node (lf 123710025179345) (lf 891820483057057840) (lf 123710025179345) (lf 123710025179345)) (lf 3440961)) (node (node (lf 96217938911367) (lf 698139315229851656) (lf 96217938911367) (lf 96217938911367)) (node (lf 499765) (lf 1071965573368102982) (lf 499765) (lf 499765)) (lf 15638257863) (lf 3473789)) (node (node (lf 1269787) (lf 1153006726154289164) (lf 1269787) (lf 1269787)) (node (lf 57730333745221) (lf 8707502790911056789516) (lf 57730333745221) (lf 57730333745221)) (lf 13724904574675183108148) (lf 783715955963707422)) (node (node (lf 128104447402149) (lf 1130537656955863062) (lf 128104447402149) (lf 128104447402149)) (node (lf 9003002018649834406084) (lf 140748495257636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 11275567132) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 16846094424) (lf 15772016811) (lf 15772016811)) (node (lf 119311441649815) (lf 127555697705016) (lf 119311441649815) (lf 119311441649815)) (lf 3195157)) (node (node (lf 1138699) (lf 8265006121918684200988) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 127553751547952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1876163) (lf 9445777909713082318918) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 114908697059465) (lf 1044920334828765192) (lf 114908697059465) (lf 114908697059465)) (node (lf 1153027620231151800) (lf 1130533263338471512) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1630363545496281130) (lf 107212047974416)) (node (node (lf 1302559) (lf 1044920335231418382) (lf 1302559) (lf 1302559)) (node (lf 183625824469062) (lf 7305739392490930634764) (lf 183625824469062) (lf 183625824469062)) (lf 16577798329) (lf 878297596391964716))) (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 90170355744804) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101272279) (lf 118761215164496) (lf 15101272279) (lf 15101272279)) (lf 3227941)) (node (node (lf 80999653353768227677749252) (lf 954862088324022324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 171528109367348) (lf 1130533261190987832) (lf 171528109367348) (lf 171528109367348)) (lf 7315693637) (lf 3318163)) (node (node (lf 46732801187861) (lf 10403020812) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115941660810297348) (lf 1108016360619688046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911023) (lf 13087703092)) (node (node (lf 1466531) (lf 891797948303196180) (lf 1466531) (lf 1466531)) (node (lf 15034097808) (lf 108861181181966) (lf 15034097808) (lf 15034097808)) (lf 1153056760108089528) (lf 963865983540813870))) (node (node (node (lf 4764803079) (lf 123156845821996) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 1130537657895387172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956932425629850) (lf 135256305746036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309873)) (node (node (lf 2080514063) (lf 7822284274044454305838) (lf 2080514063) (lf 2080514063)) (node (lf 2056371) (lf 1130537660042870852) (lf 2056371) (lf 2056371)) (lf 1892455) (lf 3506539)) (node (node (lf 2080563219) (lf 1130522263121756172) (lf 2080563219) (lf 2080563219)) (node (lf 48933166964805) (lf 9445615746041636225032) (lf 48933166964805) (lf 48933166964805)) (lf 140753327947984) (lf 783715955829489692)) (node (node (lf 1368103) (lf 882790749182656534) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 9445831925420820168724) (lf 48933972254741) (lf 48933972254741)) (lf 1056865) (lf 117660831105096))) (node (node (node (lf 13356032135) (lf 14227767368) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 1130531060959739942) (lf 31339638579221) (lf 31339638579221)) (node (lf 141302345474265) (lf 1153035862406725680) (lf 141302345474265) (lf 141302345474265)) (lf 3195205)) (node (node (lf 783713206245908618) (lf 16845438984) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12953559221) (lf 1107994370387132486) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 3383707)) (node (node (lf 221195) (lf 10403037198) (lf 221195) (lf 221195)) (node (lf 48933703852041) (lf 9395634188) (lf 48933703852041) (lf 48933703852041)) (lf 16443416757) (lf 107212987498526)) (node (node (lf 101716168319113) (lf 11141341222) (lf 101716168319113) (lf 101716168319113)) (node (lf 9003002018649834291348) (lf 118758396592166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3482023) (lf 702640711539064848)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 16846258284) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571222) (lf 114362363281476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440925)) (node (node (lf 9597722763) (lf 774706002158518302) (lf 9597722763) (lf 9597722763)) (node (lf 3825524759) (lf 130852286480432) (lf 3825524759) (lf 3825524759)) (node (lf 1892547) (lf 9445831958406169002064) (lf 1892547) (lf 1892547)) (lf 3391829)) (node (node (lf 114358941237388) (lf 1071941932593037320) (lf 114358941237388) (lf 114358941237388)) (node (lf 140750441906360) (lf 1130538760896692312) (lf 140750441906360) (lf 140750441906360)) (lf 893035) (lf 13087506460)) (node (node (lf 122606218043535) (lf 1071941932995690510) (lf 122606218043535) (lf 122606218043535)) (node (lf 1712209) (lf 8707745985290935238668) (lf 1712209) (lf 1712209)) (lf 17248985273) (lf 94568939323436))) (node (node (node (lf 11074084997) (lf 12080971828) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 882795697320525860) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827037) (lf 140751448047696) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 86321394720901) (lf 117659019165768) (lf 86321394720901) (lf 86321394720901)) (node (lf 1414163271698956314) (lf 891820488761327684) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 6778560549) (lf 3514795)) (node (node (lf 117110136283283) (lf 747682759690207244) (lf 117110136283283) (lf 117110136283283)) (node (lf 1026937276495052932) (lf 9445408580458776805384) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040960209) (lf 13087801408)) (node (node (lf 10773348923200854310916) (lf 1044920335634071572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7718232147) (lf 130851414065166) (lf 7718232147) (lf 7718232147)) (lf 8658002029) (lf 1008905283517022260))) (node (node (node (lf 2617434119) (lf 116559910174766) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605713) (lf 91269867372582) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101321431) (lf 9445480653445977653284) (lf 15101321431) (lf 15101321431)) (lf 3424567)) (node (node (lf 3154370575) (lf 864790089333997620) (lf 3154370575) (lf 3154370575)) (node (lf 9224227824150015983770) (lf 936857584546742342) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047274535) (lf 3252619)) (node (node (lf 118208171532435) (lf 1062934733606715404) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729796874311) (lf 9445777875628221857800) (lf 57729796874311) (lf 57729796874311)) (lf 16577880275) (lf 878307490923020316)) (node (node (lf 127004935774343) (lf 936833944711200790) (lf 127004935774343) (lf 127004935774343)) (node (lf 12544182333624451366932) (lf 9445615753738217619478) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2105569) (lf 85771570872336))) (node (node (node (lf 9740205138888510980100) (lf 123159530176596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 1130534359494672422) (lf 64325255864341) (lf 64325255864341)) (node (lf 1013431976714764496) (lf 7674737348549831868472) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162439)) (node (node (lf 9346855575561) (lf 1130494775062216712) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 1044949473161969744) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 3506559)) (node (node (lf 1269899) (lf 747682759824424974) (lf 1269899) (lf 1269899)) (node (lf 7315529797) (lf 127552744914956) (lf 7315529797) (lf 7315529797)) (lf 974935) (lf 107213927809068)) (node (node (lf 828755251310133384) (lf 12349300792) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48934106488855) (lf 140748629475366) (lf 48934106488855) (lf 48934106488855)) (lf 3211529) (lf 864783497096069136))))) (node (node (node (node (node (lf 1138821) (lf 774698305577123856) (lf 1138821) (lf 1138821)) (node (lf 1044936279962452104) (lf 13288824902) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12618104419557713788998) (lf 15570108464) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3457291)) (node (node (lf 92918464454789) (lf 92369446305820) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716973625493) (lf 107762541953072) (lf 101716973625493) (lf 101716973625493)) (node (lf 843877) (lf 8560226106682844512324) (lf 843877) (lf 843877)) (lf 3391821)) (node (node (lf 26939175837705) (lf 1130511267736879112) (lf 26939175837705) (lf 26939175837705)) (node (lf 1581121) (lf 1130534362313244752) (lf 1581121) (lf 1581121)) (lf 197919140249672) (lf 13087408144)) (node (node (lf 10478020865789331144716) (lf 1130511268139532302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 182524299477004) (lf 7674584201973245181964) (lf 182524299477004) (lf 182524299477004)) (lf 16577896681) (lf 105564391891008))) (node (node (node (lf 1409359877) (lf 11275583518) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 16510050422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332287348821) (lf 140750642741316) (lf 53332287348821) (lf 53332287348821)) (lf 3408159)) (node (node (lf 1946263563) (lf 810742502201393196) (lf 1946263563) (lf 1946263563)) (node (lf 7986274327) (lf 1130511270958104632) (lf 7986274327) (lf 7986274327)) (lf 1990819) (lf 3277145)) (node (node (lf 5570207763) (lf 1130538755527983112) (lf 5570207763) (lf 5570207763)) (node (lf 1614019) (lf 1099005862830047336) (lf 1614019) (lf 1614019)) (lf 15906676909) (lf 1597608)) (node (node (lf 8191210140077751713934) (lf 738675560972320788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436416017) (lf 9445705820233207054348) (lf 5436416017) (lf 5436416017)) (lf 17248886969) (lf 810743594935025710))) (node (node (node (lf 11074183301) (lf 15033761888) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 1130522264732368932) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827027) (lf 129757942218856) (lf 1827027) (lf 1827027)) (lf 3326251)) (node (node (lf 702640716170477700) (lf 810742495758942252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2056381) (lf 1130522266879852612) (lf 2056381) (lf 2056381)) (lf 16443613413) (lf 3342691)) (node (node (lf 810733704834072708) (lf 882790748511567884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98531217821732469624815622) (lf 118756383326216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906709713) (lf 14362001475)) (node (node (lf 99517145063557) (lf 10066550806) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295916691) (lf 118757188632596) (lf 14295916691) (lf 14295916691)) (lf 208914994790460) (lf 954868679756505152))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (node (lf 434227) (lf 891803996086911014) (lf 434227) (lf 434227)) (node (lf 193522637217880) (lf 9445624769733565399078) (lf 193522637217880) (lf 193522637217880)) (lf 3350935)) (node (node (lf 96216999387271) (lf 1130480481410842632) (lf 96216999387271) (lf 96216999387271)) (node (lf 532541) (lf 1130531063107223622) (lf 532541) (lf 532541)) (lf 6912794663) (lf 3391869)) (node (node (lf 117657878806662) (lf 1130537656284774412) (lf 117657878806662) (lf 117657878806662)) (node (lf 48933703852101) (lf 7231763265011608305676) (lf 48933703852101) (lf 48933703852101)) (lf 7852679221) (lf 774708756708950046)) (node (node (lf 1035923583015338118) (lf 1130533258909286422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134704738771093) (lf 127554355527716) (lf 134704738771093) (lf 134704738771093)) (lf 3187075) (lf 98965710602256)))) (node (node (node (node (lf 1138823) (lf 864770298124697616) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 16846028880) (lf 11745468587) (lf 11745468587)) (node (lf 119311441748167) (lf 107764488110136) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 92368171745412) (lf 783712101901647900) (lf 92368171745412) (lf 92368171745412)) (node (lf 9002857885867424759972) (lf 114359611818032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1892581) (lf 9445795923012080205892) (lf 1892581) (lf 1892581)) (lf 3539277)) (node (node (lf 10035389073414974177288) (lf 1130517864806744072) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1441222253865304120) (lf 1130538760359821392) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 15638241449) (lf 864770297789153296)) (node (node (lf 990895282651873428) (lf 1130517865209397262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436399631) (lf 7969741114352389636108) (lf 5436399631) (lf 5436399631)) (lf 17249001689) (lf 783720896249823267))) (node (node (node (lf 2483134469) (lf 105563719991326) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 17181925504) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1549287205854937160) (lf 134153707094086) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3522847)) (node (node (lf 3020038157) (lf 864786797241565230) (lf 3020038157) (lf 3020038157)) (node (lf 1396180759026647062) (lf 972878684984377400) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 7852597349) (lf 3473755)) (node (node (lf 7748434236364146507923) (lf 1130484879725854732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 1099008061853302892) (lf 1613893) (lf 1613893)) (lf 909415) (lf 11677319203)) (node (node (lf 1351843) (lf 1130504671472320532) (lf 1351843) (lf 1351843)) (node (lf 6510223377) (lf 91268994875406) (lf 6510223377) (lf 6510223377)) (lf 1153056760913526968) (lf 95662344003630))) (node (node (node (lf 1006706695) (lf 11543314476) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 1130533259848810532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728667) (lf 135255768875116) (lf 1728667) (lf 1728667)) (lf 3178801)) (node (node (lf 774704907479523460) (lf 7084360467899201519662) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2056383) (lf 1130533261996294212) (lf 2056383) (lf 2056383)) (lf 16443547813) (lf 3260777)) (node (node (lf 7822230220957683957892) (lf 936833944040112140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1035945575395639430) (lf 9445471630853560107016) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130857723298000) (lf 15033983072)) (node (node (lf 8412490009117514285188) (lf 747682760361295894) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327135158341) (lf 135249863294996) (lf 64327135158341) (lf 64327135158341)) (lf 25636634734) (lf 1008911880586788928))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 972868789379727398) (lf 16308920467) (lf 16308920467)) (node (lf 141302345490649) (lf 936856480001851440) (lf 141302345490649) (lf 141302345490649)) (lf 3506497)) (node (node (lf 6420178585566483398790) (lf 698140414741495816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094009373) (lf 1130534361642156102) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 3506557)) (node (node (lf 237595) (lf 698139315632504846) (lf 237595) (lf 237595)) (node (lf 48933166948361) (lf 81373255860236) (lf 48933166948361) (lf 48933166948361)) (lf 16443662549) (lf 864780749256523806)) (node (node (lf 101716168335497) (lf 1130538756467507222) (lf 101716168335497) (lf 101716168335497)) (node (lf 9003002018649834406036) (lf 11140464678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3350935) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 94568469331996) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 15570526312) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 135252279214136) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 1006739467) (lf 774711505488019486) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 138004279394352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1876131) (lf 9445804931310846591046) (lf 1876131) (lf 1876131)) (lf 3539279)) (node (node (lf 114908697043081) (lf 1130531058946473992) (lf 114908697043081) (lf 114908697043081)) (node (lf 1153027620231151800) (lf 1071975468972752984) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960235) (lf 1008913528579162128)) (node (node (lf 1288046537603203086) (lf 1130531059349127182) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 183623811121166) (lf 8707691942095406694412) (lf 183623811121166) (lf 183623811121166)) (lf 16577667257) (lf 810742501865848876))) (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 137999715532836) (lf 1433647) (lf 1433647)) (node (lf 15101272277) (lf 127557308317776) (lf 15101272277) (lf 15101272277)) (lf 3260709)) (node (node (lf 86321394720907) (lf 105564391145536) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953526453) (lf 1130534360702631992) (lf 12953526453) (lf 12953526453)) (lf 7315693605) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 16845471756) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125358554259650) (lf 1130538762373087342) (lf 125358554259650) (lf 125358554259650)) (lf 131407344877742) (lf 12885426211)) (node (node (lf 1351717) (lf 1130512368053829652) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 114358739402766) (lf 1728595) (lf 1728595)) (lf 1153055660596461752) (lf 864790095440904244))) (node (node (node (lf 1543626759) (lf 98967723868206) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 1130538757407031332) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101305045) (lf 140753863966836) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 3154255887) (lf 8265006131814288850990) (lf 3154255887) (lf 3154255887)) (node (lf 1400987) (lf 1107993270875504708) (lf 1400987) (lf 1400987)) (lf 7449944167) (lf 3285391)) (node (node (lf 47830836371475) (lf 1044920335097200652) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729259987013) (lf 9445624753240890982408) (lf 57729259987013) (lf 57729259987013)) (lf 7986913395) (lf 878297595318222876)) (node (node (lf 10847144907794593103878) (lf 1130511268676403222) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327403610133) (lf 108861718052886) (lf 64327403610133) (lf 64327403610133)) (lf 1056833) (lf 963886881576763476))) (node (node (node (lf 1122313) (lf 14362001480) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 1062940781927301158) (lf 64324987412517) (lf 64324987412517)) (node (lf 141302345474257) (lf 1153040260453302320) (lf 141302345474257) (lf 141302345474257)) (lf 3260741)) (node (node (lf 783713206245908614) (lf 738675560167014408) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12953559213) (lf 1130538759688732742) (lf 12953559213) (lf 12953559213)) (lf 16577781959) (lf 3408255)) (node (node (lf 1286299) (lf 16845488142) (lf 1286299) (lf 1286299)) (node (lf 57729796874249) (lf 107761535320076) (lf 57729796874249) (lf 57729796874249)) (lf 1103514964915290292) (lf 954849988058832926)) (node (node (lf 128105521160357) (lf 16845684774) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 127554489745446) (lf 1761367) (lf 1761367)) (lf 3514795) (lf 756691608480759824)))) (node (node (node (node (lf 1597587) (lf 10469572636) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 15973179502) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076770979996205891734) (lf 118760409858116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473693)) (node (node (lf 13624254603) (lf 8264916051025648255006) (lf 13624254603) (lf 13624254603)) (node (lf 7986421799) (lf 138004682096688) (lf 7986421799) (lf 7986421799)) (node (lf 1892515) (lf 9445795934007196483672) (lf 1892515) (lf 1892515)) (lf 3424597)) (node (node (lf 114358941237384) (lf 1130534357481406472) (lf 114358941237384) (lf 114358941237384)) (node (lf 1597507) (lf 1062977065811017832) (lf 1597507) (lf 1597507)) (lf 7315742765) (lf 10603487262)) (node (node (lf 855771350710796430) (lf 1130534357884059662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 663625) (lf 9445615748240659480588) (lf 663625) (lf 663625)) (lf 16443580633) (lf 94562832375852))) (node (node (node (lf 13221568645) (lf 12886278208) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 1130511269615927332) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810643) (lf 127557845188696) (lf 1810643) (lf 1810643)) (lf 3211559)) (node (node (lf 95117487743109) (lf 1008923975550238806) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564861) (lf 1130512371275055172) (lf 1564861) (lf 1564861)) (lf 15906709733) (lf 3539297)) (node (node (lf 99516339626117) (lf 1130494775330652172) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630279) (lf 9127198728) (lf 1630279) (lf 1630279)) (lf 17248936169) (lf 589891)) (node (node (lf 10773348927598900822020) (lf 1062934734143586324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839151123) (lf 135249460641806) (lf 5839151123) (lf 5839151123)) (lf 8657936445) (lf 1008913530995081268))) (node (node (node (lf 4764917767) (lf 117659421818926) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381430828) (lf 828753601303609382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101321375) (lf 9445615761434799013924) (lf 15101321375) (lf 15101321375)) (lf 3277113)) (node (node (lf 81604190059559036492267526) (lf 954862082686779444) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548349) (lf 1130517868967493702) (lf 1548349) (lf 1548349)) (lf 7986864231) (lf 3449251)) (node (node (lf 118208171532423) (lf 1130533258238197772) (lf 118208171532423) (lf 118208171532423)) (node (lf 44535120453641) (lf 9445795890026731372552) (lf 44535120453641) (lf 44535120453641)) (lf 16309182643) (lf 85766739353628)) (node (node (lf 127005338427527) (lf 972862741730230294) (lf 127005338427527) (lf 127005338427527)) (node (lf 12544308436063486623764) (lf 9445705825730765193238) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2105537) (lf 86871082516496))) (node (node (node (lf 1188989884648439812) (lf 123159664394326) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987297813) (lf 1130537658029604902) (lf 64324987297813) (lf 64324987297813)) (node (lf 1153045214564942040) (lf 9445669815625443835960) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591)) (node (node (lf 26939175854093) (lf 85221278351368) (lf 26939175854093) (lf 26939175854093)) (node (lf 12684992669) (lf 1130531063778312272) (lf 12684992669) (lf 12684992669)) (lf 197919140266084) (lf 3539327)) (node (node (lf 1286173) (lf 1130494775464869902) (lf 1286173) (lf 1286173)) (node (lf 5436383245) (lf 129751768203276) (lf 5436383245) (lf 5436383245)) (lf 16577880279) (lf 95668787241006)) (node (node (lf 1044936279962468516) (lf 16845832248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 65426915254295) (lf 12348489776) (lf 65426915254295) (lf 65426915254295)) (lf 3227913) (lf 92368640999440))))))
set_option maxRecDepth 524288 in
private def p24829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcea19bc327066d348e0388d229bb701d46734d0d864e343211ac36d1bb508be11782c30469364601a8d909bcf01a46f2c4f31a050d3e1948413069d378e2648daa9bc3019c0f2c1b109ea07926efc2730299352e0d5823f1a95377601f8d849bb700d46998cdd1b2137666a485029baf001c0794cf7836233da0b4c4f702d11a7635c86e90d3904de13981369b230c842588d909ba30c8c6e84d7780ea33a21f4c3e91aed0cd619083349bab03f403e41e780e2079a6e9c02700fd37461fe83469b2f06ac6cb4dcf89ba338a04fc09f08a9373625884d70a01372e083807c9b9312bc6bd4d738c0a35cc2804dc79ae6181233ac67500fd37166ac80788c07180c13086b50ca936ce0398db29b8713b41a6c32900d20d326e0c03f011d36fe25c83d90ad91836370860c9b7b18f41304dbb81f208dc1304db9802e03e26dbc03b011d368e26183e51b45198637a8661057936d609283d5006a04da6d0c2fb0529338e0d58da08c9f00ec04543f58362338a1f8c3f1087e0fd2071c0e300410cf6193833c8c7b193c31e4dab864e36aa6d9c4ed0c7536c624e849f004136be11b80f29b5b0ca425f8dab808a0cea6d4c0551b391b0e37186c30919020e0d881e48103020400080829b4f0c8401583349b470c9c6d14da58c36189a6a7c21505b919d66a786749b47012419e4d2389de348a6d0c23d03ad367e11b80f89b3b0c8c27283fb068d1b4e36485008c8b1b4c3224d9b895a140a250c4f10b06128429b4d999a7a1b226cbc23f03ad108619084b907a60cd220fc41f088e10826cac07519f1364e2ad84cd095136461ea83349b1f13341f186e68d830c9c36046d38cce1b4c27f4b87805200945c34d8d89ca10141a34d8b9af601543688d8980fe361e35a86029b0b0194047434f89ee01a41a74d35807204446b746dd835234d2307c1ab047a075c06f86410dba183a6c1c009000a05821a4c329069136060fd80909aff01bc1a64297838e0514149c29705820a4a671c07519c505a6209834882cb05a4008816498af315c5f6827f17a135f60578d2f0a460894376864b8db2192a6bdc4db0a0535e626881d29aef0f8422a40c5813a03126bac82f056620b26b9c6670da506f60d4802f044606f26b8c2bb0bbe024a6b7c09d0191079e0d884f903cd35b62f084829ad70c0467644858576024a241c485087a120a6b4c2ad0dbf1be432ec6df0cb906460bb81909acf02740634d6582fa05dc06343c5878a15826b1c09d01e1358618083129abf004c2544d538052354a36dc32300c20d1a36bc6d70db5357616282d70455356e0d884f50951356607b85fa9aaf07bc27a806703c53556031811c9aa706a41af8053037a354603e86338c66353e37185fc9a9b1b34329c6dd0ca5352e28081d71a9303dc364464f8dc2193a33ec67d0dc217ea6a3c37706ba242a6a2c20f0499350e55c827913850f6e1ed86eb0d3f1b7c34f46e7864e00fc19e455d895216e42ae84548be31b9c2f886b908cd3506172830e9a7f18c469ec6e10cf934ee0d481bc9a7301940454d378fde056c3ef4d3584f212cc01981be9a6712c41b68502819f04ac0a440cb8196001c067431b8636119a698c17101ba066a697c2f10a461712696c2e7063b11a418dc31103471aec35e866e82a305e40d1414b829600240a84093863a0afc18d40918126001404845eb80920ce22f4c5fd0a33000c2f585e886f714641bd435180e60d42695c4691a53173c693c6f30d6d0d46194841709ee0d42692c4c3066d348e0d881f103c9347e02a81071a3e300a690c4b3037918ee194863a9a3f041c029804d19f22fba68ec4d70a09346e2ba85b29a330b9c1884d178256059a32fc6d70cbd0d2e194834a9a2b0c9c0d7804b0041344e68785029a23083c11546158dc618524cfc99f133a1152687cd0b0d953436268804b067519e635a86789a171b8c3194d09856620f21a5c4150695341e2768d028c7710541a745ef8bde18ea051c17d01451a9e36b86a69a0b0ca41a54d0386520d32680c4f319ff13ec1274cf9865233e2678c2c304a51896678862499fb14ac1294cfb872e32f62fa862a8d2b32f434a4cf989f60d3267bc4f903c933d60d881e699e704ac0b0462188b21882678c6f50d6d33be0a0813b004133b6107825299d70ca41a84ce9865213ec1a84ce7836213ec0f34cdf85f20c62348c17719bd19de37a86908c2f04dc33b86d70c2d3396371867499c713ec0f246a18dea1a82670c61b0d7117d62fa86948d4b32d435c45f38be61a9266fc2f90321196633c86b50c71187632c86df0c39337633a86e30d95336e0bc817d01e13366107824e99af17dc3774cd5814a146c6664cd38de61b92668c2f70625333e0d981b505b933361078230999732fc1874cc98cd6186e374861a998f070417d822a834b03b40d246578dd2195a662c32b065a1152661c2670501330610782fb05b9060e0b78182997f32d433547f981ba1fe2360c4cd067919c631880f78dc218f207ac0f5001e03da2fcc5f90ce1179e2f386c1091932f636c86fa997704ac0104cb982f2069265bc3c307dd32d637486e6996719a4658c6f50c4932be37e862d8d7a18b2379c6f50de532b6052823099570bec1164ca98622329e37986f50cd1188617f81908bef17dc310418f82ee063a652c16f05ca060a0ccc1710331) (q (ReplayFast.packedGroup 6 0x3c0609882929dff01b40104efd8dde1a342324cbd997a0e6276fc3051dbd3bee06e853107321a4c34b85f50c0e18bc37d81970806174277cc5310b9d3bde67d81969deb173c34a83989de70b441164ef18286063a777c2b701253bb622e843508fd3bae18083189dd311646f74ee78afa1732772c5e11db909de13b82269db3117476c4ee39daa0e1a770c2e9016604d40c34edd886e3b7276fc0e91a413b7622b847e9db73b540c34ed9886211fa76bc0e904a53b56345861e9da700f40474ed18cce1bba767c6ed0d160e22766c0c103213b2e0248d4a9d9311643484ec78c2218aa33ec05306c6139c03f867d068d3b1625e8e588cb31f9406e87de87cf131401e81ce857b013c08080788547395c3198080843704ac02083e6843300dc7348659084105660d483230bfa17ec6858d3d1a760d1c10d82190546056415e809b0a3132ee0358cba9d8704ac68a4ec189ce075a75fce59020e354275ecd8701013aee0368e129b7301ac6dc816a9d7300a40838d511d2d347e03f8d1f01013ade26e8e1a9d6b01f46c386d11af53ace1848093116d3ac60378de49d5f19d421044b987b212e2756c02b0da93aae1cc85f50cc53aa62688daa8dd301b43744ea789ba140a324c2f90625090e2598029009e17f42fd8d0b01ee1aa40df86b11b22099c17482430cc219241124ea5804e0dbc71d41b984f206e2751c4bb04fe01e4750c633037d39d60238e749bbf12f46ef4e9f88c232e274ec11f01950ad618482b49d371a8c2034e99808a0ce274bc4b31cb13a262688e889d2b37ec03e4e938cd60c3a748c4db06ca00a4747c4b308213a36015807e9bf7361c6fd4e8b8966135c6898e589ae735cc6eac025009e3752674c41519d13a26025833c882335cc03e440f8822103c22a4e879b0e1b4468e4e85896239f2741c3e50bd53a0625e8d3b042e35ba73fc4c31b550fae02483ea9cfb0cd41dc8e7b871239e634586629cef07b471a4d9789c6365a73ac1f7098a39ce14381d09ce301d46834e6f89c61aba734c27b1cd139b60398d069cd713b46bf4e6589c6009407e8e649cd312ec0df4e6789c6014c0818e65848a398e03e8d5903ad39860388e349cbf13ec0f14e5d86ba140272dc063022202746d74e59805e087469d4e57806a09e40df4e55807a07e46c24e53882a37b2728c69f0cc9393e68785049c7f00dc1ab8e3f037d35361308d4d0a09393621e841c9c97123c6814e4985f63332723cde50a9d391611e88b09c87019c71a4e41898a073a71fcd0b0d9635ea71ec037097a38ec13c85ef8cf617bc0df4e3b87aa0cd271cc57507e138de68986a89c6b13bc0414e3389a20742718c2570fc538be16582309c5b13440e74e2b80ca0222714c6dd1c4f12cc6894e258dba388e68586cb09fd388601f808c87cf0f9c0a64e1f806e12cc28086cb1a1634ec70ec2171a69386e25985029bbf00dc19a81bf079a377a6a4c4dd1a9138660298dd29c2f36bc70ac01702cd36be273806101ee36bc0eb4e138496384627a8cf48dd3092c3744dd180be3742707c4670c0e1ae210ac2150951383609780209c170c0c18c4e098aea0fb2703c3ed029938161e681489c070c0418b4d499a92364a283c5071b25380636585049bff1b246bd4dfd8a2e1ab26fdc6d10a09141e07b85069a6733943658d329bf304f40974df7895e140a25cc4b9066937d625886c49be700fc6f8c4c3067537be17c818e975b09ac09746c18d822eb2283c6c90a0b141c24385049afb049401680970a311b066f68d7d17c90fae1f586c09bdb01a468246d980d21b626f5ca41148611526a4cd491b19373e6c684b1006a1b2c67283349b2701646e74d9189ba075a6c6c4b10a01362e2db855b0b6935f61c78be29a97132419d4d2d816e0082690c45f19711bd62f08092831b11640c646e989ea078a371c4b11af51b8625684fe8db313b4675460f80b2183a36ac3651b151b1e2ed8d2c8d8b13746a546bd89ba141235dc2f11af91ad60388d168d670d846e446b1809e373a357c05319c51ab61938d928d570c8c6c646a9835234820cdc171033506ee0d481ba837306a40dc41bf835206fa0c2c16f0309061e0b78186830305bc0c0419782e2065a1a3c323068d075e0d581d6834b0c140d2467386da3642094c673025118be339862e8c4719cc31146138d7a184a346c6bd0d75199e35e868c841b199c10646058cce18121e0c6b5078117b635a85ec8d031ad4340409b8db2026a345c6d90d15184636c86108c0f1ba430345e58dd21792343c6e90d0d191e37a86468cb71bd432d460b8dc6182a001c6e10005145636a8514891b1b1c24646998d8a123221dc6b308751996356843a8cc71abc21d46478d5210ea309c6b10875181e355843a87831a641e042bd8cca0af22f2c66305790836323820c8253184c094409b8c0e026a001c5e5000517b62f680029b530d8c6d44d7f865235fa6bcc1af1af1355e0d88d56878b16e41e241bd896e06f21bdc32b06f517ae19385ea99a30c04668434b80e60d2a692c3271a4918ee039863a8c4305dc310412f82f604ba2b0c5b90ac1078e0d881e2831705dc0c5418d82ee06320c9c1770325074e0d781d283a306bc0e841cf835e073a0f0c1b103c10ce6193833884e306d413841a182f206820d3c179034d067e0bc819e9bd30bcc2e1433b864e) (ReplayFast.packedGroup 6 0x1b2c4df895709de33d24dfc4d70a020d946ed894a8f2b1e5449a495d82fa05e459747958ece00fc3b58a1f1eaa05f40bc8795037a18d432983831ed2246459789849233090407f82608f2b00fc1c18a3c8ed7287c0be817b1a2a1d9c01e8023058a0b5c11887951232251c47284b50ed624f40f184d509de3d3c4ab491987060884482891914c6078c27d84ef157a2b241b288a8923308fc4524795807a05f40bd8d1500461e541108383120a041c48c8a63047e138c02982610c7a075a48cc17d02f634540f68ac909ae24646cd8dc71a3d24661b28ddb15791e5601e817d02f63454011894711ca12d43b5893d03da255c26b8f4e8ed705f40bc823f09c6014c0eb86431b0e03e415e89288ecf0b1416b823102f60b340be8767137e06bc0db8d150ed61e540108329149a24641108ead12c2251c4a5893d1eb2093c11f895703f223941ac87b092330ca416b8177059a25745968acd15d224641278a77047e02cc3ab491989c200c40f581ed12322c7c083835900aa3d8a526ca1b058a0b5c118817d02f626fc0d780210f2a06dc3b382cd1d5a093c7b349bf8ece0b1416b823102f60b340be89bf1ebe093c0d88021064e29347b48f6b12c23d244ab854b12da17242de89690b0e25927b5c3271e8f0e0c5004a4d9eaa25747a38a4c9ebf3d540bd817d1eae3dac7b38b2d149a08fc53b81b100423d1e7a38f5f163d3d9e7ab817d02f203e40bd817d1eba06c401083271ecd3dae7ab817d02f2258412080f912513d567b58f5512b93dae10e822114993d767ae8241047a29ea7aec45308961114227897d047e267a54cc17d02f203e23b3c767137f2a644a0817b02fa0e0c4df8a868f2b250454c817b02fa34541c18a868ed705ec0be876a8ecf1e5429187669cc705f40bc80f919b608dc07d8e629603356403e476b839e06bc24a80208ecf0b1416b82311eba1e5458087671ed20e74068852b02f605f40bc8f611ed606bc010876b07321a5c317819a9ed705ec0be8f6d00423dac3be4f6d8ef63dae2a082009ed33da41c0837d128d3da64a7838315813d860bd817d13323da40108f610f413da63ce8f61873e28323b3c2d702f60b340be8179049a3d5c7b380211ec21d9a7b3c1790ed63d8606e8985070624a2580c17d02f626fe1938021092e0cea4ccc11519b51e5616282d704623d740bd817d0f2a008424b899906762b324ccca77035e29344ae849f1d8a18c407b89991a062ba24ccc17d02f2139c03089988f2b0b1416b82311eba29dc4ae852b02fa05e41938329159a2ba401884e700c21e54526821d097a34ec4df86308f2b29dc1948ae900c2139c1938acd006212540be8179039e074c3ca8b1f03f22464083835900fa17ec4dfc0f71333338c0eb8d9f13311e5653b832915d201842738327159a00c416b816d02ee0b341ab84b1137e2c0433c8681066a0dfc1a383b90c0e1a4c1cc80d1047a09343ab80b30f292c0603084e702fa05e432186d11b26075c72e8999046e2c04597c11501dd26fe1938acd06522ba41ab84fd14ee01840188919040a041c143828900fa26fc59785fd19ca12e27aec17b02fa06c40108327065212547ae895d159a2ba40188f61149a073c0f581ed12322c7c08383711ecb015426d8f63896210427b0c327159a08741bf8b011e8e150458f4f5f864e2b3425e821d00620ca4574877d03e624641ac8f5e9e8f0ca457483271e8e2b327aec32706523ab410f84b71eba251c4a580371ec2255c26d83571c6d3d861938f5d128e0df42a0894e9ebb0c9c017838307022b047ae854115913d7e02a8ebe9ebb087c1948327157a12dc26d8f5b9c461aa2756c49506520c9c7568221070628f455e81cf03d607b44828ac906ca1e82756c947129624e425a81cf03d607b44728ead12ad3d2616282d7046225744a089611e923d664b0895d095a0b1416b8231128205ec166817d127a093c11f8f57043e24e40d78d150042251c194894b00c20d5c3624f5782f605f43ca879100413d26256817b02fa06c40108327128e3d4c7a48f55843e24e27a9c17d02f634544a384d703623d3c0108329092a252c0e78357072607ac280892911ca1b4401580551b0e01f47a8c0fb19b53d3e0be817b1a2a251c011803d11ca0dc42808f4d8da2361c7a5c17d02f2020415e80fb01e224a27a4c32912963d1e1ab87a09e8b02cc0c24f438a6a340a76ac3a10166061476a83888cdb176c66585c48cbb19743364f41836606c41264e39828a38e20afc15d02be008279fc16f0c0d3cf61d48f3919c211a279dc19b0c4a119a79cc2ef0156061279bc085023d3cd622e843508f93b3e7678f2a84ab10dc241425184aa0b2c1284f339dfa34ba37cc6f90b993cc665385cc9e5f177423f46bb8416096435d46eb8ad60a021efc3df0dd53c1e0988f069dc30bbc770856b0c461bc47954f2d80e233ca67ec0d119f93b6622b8ed89e57148c2e34f29899e16ca793c52b0b9d0f7e34f83de9e4b149c29284a89e4710dc78a4eef8bbe3bba790c2ed0ad6170a78fc33f083102e605f80b89e3b0cbc1f640b98172008278dc4c906793c6665f85c49e2f3b441c246df8dbe173278ac5dd1e0518a632e86289e270bfc22c8ecc9e23132c0e84f0f85e6146c2e24f0d83820a3a785c2f71dd53c261e1841a9e0f158c1484f058182062a781c3b30905))) (q (q (ReplayFast.packedGroup 6 0x1e4c46081330a31244608380250bfa19443b3891904c225c46748f5c91df114c2258445089e37ac4778aec91f705a44fc88e5123a23dc477c4d70966388c74b4169829e05ec0be8d1515ae24141ab836d1212244419481690696340c49288ef09f60a9c47d4ad782fa05ec68a841106f20dc41b28ac515a22af42a48adb065205a42e48ad699ff0b5c166817d02f203e467f8d7e99d70e4c4c24b35809e01444c8863b12e129de6f28abc838733e410041639d62046a0a7c9f911e6053c208817d02f2070c46d8e91004a058c53b8b3509b601544df8be5071a0e3c52889791cc603e41258a30966b114c2258445089e37ac75c8e8b00a6013c5768a671c26262258bcabd137e28f253bc02511b613f40bd817d02f2345458b8abd15820e341c78ad1130a29dc7a74b17804a0dfc7b28adc82c723cc20889f9029e070c748817b02fa058c57c8b17148a34541bf8ac4962f3ae47458053009e2c5c5378acd1321058e20889f9029e23cc0e18e9111b63da44f881c3082227e4479814f1d223dac46d8f6902f605f468a8b3515a2347401286d11b0e1d9c0b18f6c966b009459a86d11b0e0dfc3b3816313b92cd66e68d8d09aa13646758b349ed7236c6fd8f6a9edb05ec0be89cb13ba34541bf89d49ed700946ea807d00a601440b189cf159a25c27b4c21d1d2e3ae431a804f00a2194c130823702c62a644b84e9191b6254c7488f69127200a46fd807d00a23daa7b4ce91065205ec0be81af0996345401089470046011c4968f690ece3dae0b189309ed317f46c38ce50da212e46e68d8d12ca258426c84dd0a2e25a449e855b1ab53a460bd817d1296339c26d80551a2a251c743c02b1ec5236e0868107129d070e47989f90386236c083893491b7104429e89f908a6112c222844f11b6339c7438deb1d162bb2743c02500aa26fc03e8e8714a1339e49c894b137f015474848db882214f40bd817d1a2a236c4a38961129600ac6e68055137d236e0be817b1a2a339c5688aed09b6236a673c17d02f6345426b8a0111b700946c686d11b0e234603e8055140d070e47984fd082214f44fc851b0386336c4fc82d7059a094c447880b19ce3d72447c101020e24a20e1c17905ae05dc166817d0766340c6d884fb049e03e47ae888f1162236c10081c70386234446182eb1da93d360908cda9e97242448e838d1219380603086c499d7104c675414f93f205ec0be814f1e9623944828d151c0223da7a5cf4b1c9e251a7a5c9f902f605f468a8e4f127200a47a685049c9f37ec68fc0251a3d38067278e969243020468f810d129d053e0a789f891db01541a3414f896205ec0bb8e010a0608d436586d119ca342c6c38f4b11ca23b40188ec5066a108447b83cd1242011c145814e9c03380426e84db02f605f46728d0b0ce614143688d871e96239448488fb11da3b140d888f7008e0ca40104f4b8056347c7a5416382f605e420a81629ecf12c42598a87009628d27afc4d90a053d660e5822a9eab015403f4db182f605f46d84f5393020e4c54e4f518726260258fcb1f1515126624c85289e8f151c2084ead95160e345474b1f951e0e3c4c0476b9d5a06f2208c9f90822286a3b3c05100f110463b384110ed623cc58f803f1e8d3d0e27a8f4303c538465038357142d2c7e01188e5007e00f44a38f551272384458f89569c2312d43548d0b0d9637944a583571af51dae3b589349ae701540be817901f2092c49e84e71cc51dae20887670046041c3b58e1100aa35cc75a8995153208dc1258a7309ce075c731863f06b2342c56481bd0096292275ac055095a0d9475a4d7380aa041c0118d7307062b240258a49037a2cbe59786389ae712b41b284db1ae538466f2810704422b947a8863f0ca2098411b8a991312364c7088a669ea3114c0bd844b088a113c0be8d0b037a37ac68a838315793d3e5648a6300a613747314ead8c72361c68f476b820e10443b380230ed612dc72c86391b0e3d3c756805500f13ab625b8e590c72361c083802300f2013c1c08eac9e9f15042084f499e922b741ba8ae09e930d7c1b18af89d5b26347588adc8ed710443b5841102f605f468a8b1f8a823da2566c17d02f229de12580f88ed715041c08be488230b5c166876b04a608dc3b3817d02f21044566802314ee239401f803d128e3d5449c84b504c234ec574cd0b0ca129de11082610ca2342c1c181bd14ee012c01f88f694ef241401e8a3c88230b5c166876b049e094c11b8767004629dc7aa8411096e34ec31a865304c20b5c1668f5104a529de16b82cd0ed6093c1298767058a08c40be817914ee2b3607d80f094ef011c0be817b1a2a08dc0118a7715d22c7c566822104c21954597cd8700f12cb66c189d4959b251c1ac8acc963f05f40bd8d1500fa17f42ff8ce50ca609841108947125a12d475284b912a625947a9859f12ad2ba64b0838315a129de0be817b1a2a015453b8acd8f2a252a53bc383157a1e5627d8d7e8823008c229844b088a113c7aa8939020e104413086551b0e01e402a8a768ed71dac3ca89f094ef35fc6f5441189aa13ec2778a41149201542568365082126fe6e3807c8f2b1e543b58a1f1eaa06f431a8653123205f40bc80f912e91e563ca87670ed6287c7aa80231272239425b8d3b0c6203dc4df893d149b014c6cb49bf927212dc0118d3b1a16) (ReplayFast.packedGroup 6 0x2c8c4ae839313291ec619482d7059a14f4127895d1eba1ec41ab8a6713122bb46c9863d12311726208814f080a236c4fc82d7058a05dc16681af036208ac29e85470a92093c4ae8f5d1eae1eb43aa877d0166255c4b0896d06ae0db42e4894b12a60d3c4b44805911610140a789f905ae0b1440281af04561dec3be89a7043a26640d8893d059a3d04494823d0efd269e24f81af1a0629143c44805858a0b5c0a789a7007a08ac445880513f229dc49a8a01043a3a5c31a8653115238446f28cff143e24644ba4a77807a27c24d3c17d02f6269c0104a4586ae29024d3c329100a1e2c48ece11140124261aa8b109117285c402cf47080b10445228909080a14e457e4405880a291427a8083029e10140d8891d12122b04258894f13f20b5c0bd82c502fa07bc0f5822b134e2f9472c8d0b0d962014010832915ba1b8e1ab86e2900b2f9455682c502ee0b4c01d808713720a3413c888b015a2012484c14f080a06c448e89f905ae05ec162817702fa24d40858a7703e607ac1158b0d06520084043890915ae0da43be87e2961b2b5c56d837f157a28f426d8b099c4e3a5a56dc35d06d22af253bcadb080a2914295814f036224740ea8b09157a0e3c53b4b0986fe24d256dc4051e86291256bc37f15912916506814f080a06c448e8cf9170e0dfc5228abc93fb12542518528937b255c10e8a48934f253c10e8be48efb1df44a3492d941a281c48ac38d143d108e516830913f9101620288e5080a108c7588a068f1f114c2258445089e252c10e8dea880b28340a789f908222454202878f11b7132401f833a8f23265411e8a728c0728c411e8978880b27e448a82cd05ae093421182c50c0608ac202849f0f2208746818a40880b28344fc891502160b3416b824d0846053c0bd817d080a236c01049259006021c452491d82f605f4193803f0041245616682d7049a108c506814f13f2252c49e8929020a08f446d88f79b62340a46dc8db073e202a46dc087073e22c2211c423141a0e3c4ba4655871e25e2211c655058a0b5c301822b141a053c4fc841111b6239449688f7084524263fa80b3100d23de0bd817d007e008447b879d043a27c247bc2c505a60d741ad8f1b14922c441f183e5043a2c9c4de829504fe1e5a472c2d7059a239246dc33f127a24e446d89570a722e1a46dc4e700c205f40bc835d1d6e1b2407b8d9f03ad19561628603141a27e4208844b059a11141938655128e24f449c835300c2139c01b838d12c214e429d89571b1a1b2c3648d0b01ee1aa40eb825707420c6424087d08cab195416282d70c0608ac193800d141a053c4fc8f6106fe1df610e8a3c8cab0c9c506877d0ca91e3e3c7837f14c51e3e11e837f13091df61bf838f130919561c789288c07283449a817d02f63454211c37f140110161948a06829f0b5c166817d02f223dc4d3860315ba3474582814f049e03e41c9898c829f23dc301890d134e2b7402a891d13f2236c4a7814f122a0b5c0bd82c502fa06c432a822b17ca087420281f1155a108c3be8021064e2b041ac878e8efb0154484804906b22b02211caad137206e659781b8880b2f9410e8add036205ec225844f02fa1df401089251a4633dc21189dd161a1014455492597ca087456e8055058a0b4c55689091e92167c584828f124309ec4534909843a01f475f85fd097a342c56081b9124919564fc88f7029e269c48a84ef1a3a0b5c16681ed03c63d341294603921224744fc814f11ee269c48a8411073e180c56b837f12962b6c5c34603921224741cf89f911ee236c0a789a7122a1044229817b08961114227817d1a2a14e45c386031bd62bb410e8ce90caa361c490460388a6112c222844f02fa05e402a838d071e29444cf821d01f201f411b8602970f2e1c4a5491d82f605f40b48d15118124264d389091a3a0e3448e4d1d93f210440a788f7134e14e448a4ce982fa05e448c82611b3e26225c3c38d12c12b6e1c78d7312512b5e55e8539148929de56889850dd2298a522c38d15a124564ab891515fa2b9446d805506be00940bd817d02f20dfc5648d151492087403e85ff0ca60e3c6dd8994934f053c6838a16932301f46ac8d96925b14e42084925809226e2488c0531b8a365a482cb0506d62b4247dc1190ff523de0a78f47142d23a653d8a67072625f2472c24f15312306012802b128d223e5008359140d1e3e25e8ebe82d300a40128938829f10440b4853d029d070e6f281c306e20d9453b41c392120d5c482414f882205a428b814f05ae05ec162817d0c16132468a822b0a5105a60a7817b02fa05a40e18d150c17182c1b883771581182e48683691209070e0b4814f13f205f40bc81c311ca247447b890d043a3a5c08586350ca6246413088e9046e048407741c386f20ddc1b288db15f2253c5c38b0517ca2b7410e8e970c6a18e43298d8704c208fc5358ce90ece27720b4c14f13f2104416b82c502d208ac47d837906e20d940e189531272251c4a5802909923b2c19b8cff125a0f8c447892912ca013c75141c391de287c67f878f0386291430589908f1f28f43058984838733fc16282d30992352c024833707c60a540e189a712de182e10e8e9715d224620e1c2d7059a33fc12984fd02ee182c10e8979048202cc0e188848c17041c01289110c16342c74b8979012e013c12080b50f1e)) (q (ReplayFast.packedGroup 6 0x2592200c4dd029e01340028405143601f42fd8d8701ee1b446c88401047e352c6c68a868803053c02684dd080a01f42fd8d3d05ae0b34036824f00d6034403b816d02f22bb44f48347080203d4090839d1d55156e0a7804d080a2a544ab8a73164600944c841dd829e00143fe81dd12e22b920eec36503b9055e50d8517029e037c035806d0916013400284050a7a225c44381570caa08dc4b88405029e013424580df00da01ac0ab88ef12ae24f43d884db1b22156c07b89650d9237da477c14f009a1014012807d0bf603dc0a780df00da013450b8d9113e9221e0a780df00da122c0098015080a01dc50d81770952132c29387fd0402242444380b31151225e278889714ce2bd44ec48978f62009444b8a7313c60a9c594489786ca3a523d8c931127a0a9c4b4465581be286c29e807702f229da0abcae512962b7401283771d29037e24580df02ae2b944c4894b03ba37ec6ea460d8ff21ffc0ec880a83bb0dc46868abc82af055c50d81dd004a24a41c9838f12c214f44a741dd829e0d9402684051d2905a627386ae82af265457e8a1a81bf122c0a7804d080a286c16b82cd02f235740b487fd00fa17f42fd8d0b1a7a195419181dd046e093403881d901be2a545248957132a278c0d48ebf043a025c28c8487112e055c1a340df880a053c026816900fa17ec3068d3d09b60d1c3d889791272272c04b815b01bd1ec620289be8cab2b94545878f0d5229020eec7b1080a077432a89bf1115195650d853d137e19545f241dd829e01dc10081dd00e2101402681691436122c3fe807d0bf634f42fe8d0b00262a545248957132a278c7628ebf07261aac56484bb16462ca46fe8b268ffb053c0028a5912e22b944a5837715ba14f447747b19aba122c0a78005143605e43fe892511f625c43c789890f6222924b8c36506b2352c56448fb880a122c3fe8453089601dc222844f11f638444928d5d029e0134202817912123ae410e87b1132924967a98a8a8ffb01dc713477d8a7a286a245c405029e01dc50d807500de122c100877d02361ff4492477d80ee053c03a848b04020b3403782d7049a01340028a1b0a7a352c3be8a731462297449e897114c51df60a7804d0efa2a745918a5112c22b444b8c3711d711df60b48d5d029e0134202899d0c86361c03e8971048a22944e8877d06e226f24e8ca9506e22a1a4cec4e31b2e075c3c8c2451301122e0a7806f00ea01cc02684051436122c29e8d0d0f222a745438a5d13022a544a083711cc91e463c889d1133a26544be8df51309274655085fb1b0e03dc36889a30d6239bc59149a394e629ec6e68a628f23343446089710f220dc453189d50d62190c6c387668f2325c4460895713c629cc3c889a292e326541b88984891701dc0a78075059a01bc16b824d00e60134202811b13a225c4245899506ee2632245caa506ee27744a78a6b004a025c11e848a954b255c4f18a730f2200944d1c0970917122c2fd876692e301bc0398075009a25c44ab89e3132a29cc3c88d1492e301d403789711eba202a4d0c98d13ba253c5358aa1004a025c11e8cf892e3004c50d85170996005427984a900de01cc03a804d154a25f44b8892909ba009403e8d870da20a9c28089a3095e156c4d04aa580ea2a842fd80f71b2627d2550cdd5126927460a7806f00ea01cc0098a1b14ba260454a894113a22a3c26e802506ee399c6ea8a9d1b0e145c27986d106fe0a9c5438aa50d5a37dc5504e27943614f408d87fc95fb0e4c1c78b230a7a2bf2709c53d151d37160218dc4921b28e44864e11911637aa6e2c4cb0452073a4b6c80112da0e4c5824dbd99b636ee088814e95eb0a9c57a4d9f800a00e40a74d7380c62a3c4b689809aa3053c0318069163d34762d582909a2b00946ea809719f3122c2fd4cf7808a3592674c2d7058a05dc0be80c70196010c1164ce7822e00e40464cb382f605f40d8807500412e1e25e8037165f354469d448b8356183407b81d701be122c0aa800296230e3c5034a9980de2a62586c60b1ec62b02574ca8f160a365c5354ad785e61712556ccb3061d29de09080f494b32a541b28a8a948b22c406e8898947325b440049a780ea397a4ccc5d70b8925b61c8895d871e2bb2400c45308961114227898d133e0e344c447fd8a76101416282cd12ba200451683190bb61ff24aec53b08961114240492582f21fdc22982d708960b34222844f04a61fec06e8981131a267c7ae838d00ea2622484cce712ad201674b8ae904c11ec606e88968f3708f445245c9847e36f46cb441187fa19f2202c14f13f224d407f810712ea018c479414f880a104416282d7029e172401e822b0a7a236c40289f9059a24d450f87b104a6093c67f81f3123a1e6a3d8c03d13e208744ae897501fe0904492479b942e24d44f88e8b143d1d5e3cd875706ae0db4570479b957a2b241b08ac48eaf242457245c9882210142a3893502fa05ec2e48021065210440a7840511b620144fc82c5059a1ec429e85490eae07bc0f583150f361df43c7821d149228e452c835706121f123cdc4230f35222e528839312f11d5e16b8177059a093c4ae8f5d0eae02cc7ab47b1926a05f40bd85c900420ca4208814f080a236c40289f905ae0b141668217045607ac44587b1157a14f41278ad112ba33aa445c53d06522b9416b82cd049e) (ReplayFast.packedGroup 6 0xcfc4008a39054629aa283c10d0a0d180e00a8d5e8b170154202807d0bf603dc0a789f9017e01dc50d85390c16162c19f8405029e05e408d86030c1a2002305ca1b0a8e02fa301c33f11d23d74760458b80da122e50f8d9713e9114e6758ad0888b070c6c4863881bf286c05f80df07aa151c49643d5817e14e450d42a380a60754080807d0bf603dc6cb895d15d1090e121835906d62b72121cabd06be2b020eec4bd0545070e25e8e5682af1f9c09a87dc81bf001468380bf80ee286c16b82cd01be02fc6f189d1142e0d941b8860b157a055c002802303862b4467f8253130a04044888ddb14c5055e1948a1b02ee05f46598d65019a298c0898217045213744c28a3d0d5e00a433886a8817f285c06f8077143602fc19481dd004600ac01480271966378c0ab41dd891602fc06f8a1b03ba090c1ea877d14360ca465980450a7a2b021eac0df017e0774121832907aa32cc0228043150e162c07d810119b626121eac0df017e122c0ee82431436378c531844500a62a1c4c2810100fa2a1c7ae84528487286c052816d02ee05f4002804d00ea01bc0668d65045203ec6a58a3d00fa298c121898483bb122c05f80df143605dc0be832f07aa0774002804d00de1ac429e8d65019a03ec10b822900fa2e1c51a860308a51ac654786b114d507761ea848b143607743bec53d14d6014c3c884dd0efa398c358c98d02022c0435847919c26286a0eec3d509620cbc24580bf0652037c03b82d7059a093c0ee8a5d153a014c3fe8043040233fc3c888b08ffb05ec0bb817d1aca008406680fb035e085c5c38a3483bb11147ae81dd009e114c3d8c10100f9114e2fd8d8701ee1b446c889a283bb25f40ee80530d89111603b80d119b6077407d811309ae29ac0298b0c87ab122c05f832901be01d4659804108a603ec4fc810107aa336c4b743d58cf203ec27d80750202077422284d70da2373c6c383d500fe336c59a467980ea3792283c1011319114e05f83291966037c021865500ea122c03b8177010217f46858453159a1df45f286a9042e3a72229c07505ae0b3422982531bb5114e06884459b9a0776229844b088a113c4cf81dd1609122e06f848b000a141c339c5050cab3af4368458b82f228f42598ad109ae14043688d870ece2cb2283c17901f604340818d631301122e05f83291966122c06f817702fa03346b2821701f6141c35486391b0e01f42adc05313e9141e6b280fb143605f40bb80cd04520ca46598a351462014c03e85fb01ee1ac42ad8d90891702fc19480df143605dc0be80230052122c659810d019a085c1148a310a0e35342adc55b046e2a620abca3d1362132c6e2822903a60a1c10240bf81be286c0ab858b017e008c015802902ee05f406682291bc628f205fc17702fa02fc32a80fb018d195632a80bf0ce6015403e85fd1a16286c0bb817d019a085c11486a90a7a2f92339ca1b02ee05f456e8d65022603344c482170452013c520807d0c661aa232ac0bf021a19542fe88d08cab04340528a1b08a605dc2258445089e05f46728d0b0ce62804066821704521aa432a8dea8ce7378c50d40bf8ce6010c0028217017e19e468586a913e119e633c85fd00fd19e60be817900aa014c0278a671312092c07746738086010402280a502ee05e406580fb0ce617f403e805500a2360c4ec4673962e33942588655136a290415184b90ce62aa457885a315c119560b6805509b601f42fd8d871a7a1b4444383468b17286c0bb817d151601542c5848b00fa17f46c38d0b0da219540668f671af5195650d821704521aa451a448b82ee05f4245458b80aa05dc0be80fb0b16008c063458b81f605dc0be80c701f6136c052816d02ee01140218a87146a032c10b86a90c6218e469e8679068e0e8c742415781be055c07d858b15162a7402a8d650046136c052816d02ee01140218a87146a0e3406582170d5218c431c8d3d0cf219522c5c0fb08a6112c222844f020204342c587b1133e35940028cda8f63136c0bb87b11aca032c01180450086085c51e84b31c6d1ec626d8055014a05b40158dcd0d961b246728d3d0cab3a141a3458b82ee2bb46b28cf70196008c0218abd042e29046e68d0f0d51055e06f817b02f2055c0d887b10b162bb426b86551b9a1b446c3807d009a01440b089d88cab286c0bd817d157a0c9c02280210caa0134747458b943605dc0be805509b601f42fe85fb1b0e33946858d3d0da20d1c3fe88970b161aa4477c2170199221e26d8886912f136c052816d008a2b44443c4b11cba39f23feca1b07260e346e689bf0ffa01140218b168ffb05dc0be855b018e0334089822917c91ec60d88a1b02f605dc0be8023005600a42c586550726156c0368021064e100458b465588a605dc2258445089e05f42008dea8b1705dc0be840114a1156e0bb817d080225e2245c023091507760898cda82af037c16b82cd049e055c5458a9d072607744c0448b805228d4200c229019907760bc8ead022603d20abc15701be287c029817702fa365c2e48643042e361c03e80230199055e06f8a1b02ee05f453389bf146208a402180cc81bf286c0a78405000a013424580df00da055c0ee8401127a009403e8d870da2352c4d14401829e037c03681571436122c0ee855b00d610040128941129624c43d889611c020a7425789450b16)))) (q (q (ReplayFast.packedGroup 6 0x34623d4c45b0f5125b6057896987460e224a0c523128125962fc830e92c303540cd495d8cd60c424a7c2e71a5e252e37885f90621200617e8800928b056c0cc423385a208ca2b2c5650d8525060578224927b123c2c14939839207fa498c4f10b0524b617e818e839b0bec0e68929841e08b2492c5330a6a12a248ec0331d45245626e8d9a8cdb0b9c336490d85de3b52484c05300fd24161b18f548ed700bc3b548ff897a38fa47dc4db1cb923de0f68e6091df0da46a448e9899a0cda472c0e71e6d23461d083888ecf009c3b348c185f63c321e0c3791c31083601a8e3a82e70164671412982e604a20bac3250781026e0ba809a835b06b410648af85de3d1244bc2f30309222e0348ce6910f018476044b9806a12e2406c2f11e55202e17f8ecc9003116c77846ab80be1aaa0d2c1790349074e26581d28ffb012c71643e783f20f9a3fcc04b1af11eb665886f30b9a06642bc815308391eae6868de304551ea60c78191013a33ba0c9c14103251e46179861b196a060c7838de88f1f0bcc0c1478385c60974185477d99621bcc3abc19905421732373c5d908cd1b560ec81ff03fa14e403182508d631abc25485b904da3302357c1db0a6a3362306c95512a61152305c4670bdf349c2e6458b834611a2160c2d105820704116455b849e094c04e8efe8a0f0bec779828e88a70bec15c81c11de63c32227c0ad0309112e0e08206884714c446c41d3808608a40e94405805612c436a440180a636421eacce51a16377a18ac06703e63702151c037097a0cd20bec0651a2d05b66ec81d681bf01ac0b540bf817e23cc0b680df00c636ea06fca1b01be05f4151806911b60b32151cd9f029e36c41518de31a060c545708add06ce2af218ac315158a0d6c560431586aa0d4c57c42cd9402284c1aa8a0682fb05b46cf817b02fa0c540a782a312ea2834166802106522c42166c9f912ea0b340d88f410f5a08f44fa4315810a21020b6c0df062a053c202816d00d2286c3f588db0ead05b618a814f00d2112c22780df00ca106c166806705ae018c1268405143614e40b68f5d07aa07e43fd416d80d205b21eac14f00d2018c166806705ae09342028f5d07aa202c40683410f1d0c566cf8d6485a712f401b842281bf100406f80691b3e23da06fc0bf11e6037c1698a07141a0e3c6de897485a7037c6cf845314360b5c16282cd05a605e40338063049a0c542ad8a6715ba26246c9823d020a1904283865315b609842648d8f0dce378c10b878f07ca073c0e981f50521156e031897508a6037c18a82cd00ce0b5c031824d00ca01346cf817702fa05e42ad8a450a0e021406384048ab70c8c50d835706ba2b0453589dd09921b9c6f181ab1b260f944a7863f1afa26e2283ca45010a122e3fc880a862b018c58f40df9b3e037c50d82d7059a236c1518315029e019c031824d0a0e122c4fc450780c625d2245c067123a27d4722823d010a202a229c0df142d108e25c827f0bdd100605f88f287ab101416b82c510061fec0fc822a8547045c6b24243806e12f469d416d95162a740318f5081bf142450d85390a8a151c05f80df029e090c0b68d6500723d2a121c8e5124a239416b82cd049e053c0bd82c502fa3d2c7ae80390632090c0fd84230f521eac010424382f605f43bf8783004105b67a5814f05ae0b3408881f304a6078a06fca1b0a72151c2a280bf000a037c6b2816d00ce01b4486416d82da35cc47f416d85ae0b341278f4b00c63d7416282cd010a0c642d58423115d037e50d8539059a151c05f82d7080a23cc0318067049a35447ae8d5510160f541cf8b04817f286c05f80df02da0a8c2a38d4b04850f560bc80f5147220041c98adc862b03ec6b2840485470ca406f8cb307aa053c50d80bf00e605b46a582a314c6273c1b78a6f0b2616ac54082a114bd0a8e05f89f902da0ca406f8cb307aa10140a7807300de286c16682d7049a14e46a582a309da3d74225844f062a10042ca841d06911006200836f12222b42200c9df053a2aba18ac40500ee0b1416685a50b560c5408c842310110f5605f8e6b143602fc29c816d1436378c3058905141a0dac1c8898482db286c05f854702da281c1ea89f901be02fc50d8329196636b4200845319b603ec2ad8a0102fa05dc015807d0bfe194c54c8237019a085c13044538652037c659845300a6013c4be44538652037c65989f902fa05ec2008021035e0f5405f8a1b1b5a14e4229440187aa02fc50d8dad0652037c65989f902ee05f4026806f0a721004229c50708a605dc0be8a5115a223bc5c3445382ee05f447785c914622e1c53143d581be27e40b6814f080a0f54026801515ba32cc039806f13410f560a78015080a27e406f8a1b017e01dc16b82cd07aa32cc037824d0236202c29c8f5c87ab053c026840502da27e405f8a1b1296009403e85fb01ee14e40268aed1b2e299c0368a3882db037c50d816d054700a4015817702fa352c4608401147905b602a80df143605dc0be858b07aa05b46a58d650226033407d82170452222c5c3845282db0f542c5833f13f2037c05f82a312da286c24581b1014a05ec0be817900da358c01080fb064e245402a807d0bf634f42fe8ce502da2c145608be509c212f473e8346891707b46e242a380aa0b5c1668179049e0a8c07a80fb00fa17ec07b848a8547) (q (ReplayFast.packedGroup 6 0x8c40238f108c3b0bcc30d8cb5112e1714052861c888b00ac222463380fe18cc69d40ef80e233d206fc0ef01bd2b760778adc94a30ae452840fd96ea2cfc07e8bb09603001c00280f0811300f404440ef802e0044077465d81ae19724dac4611369235e17b830111ad064e22d82ff0186064a140c26705012be617385c48bcb15fc2c08f248abb13dc2ae42e984160ba42f24a4985f2382a32ec5310731171e17685c68557099c187865d0555143e52489608a17143c2854ac58a220812140c2eb050222b2375c019002603ba30ec51b045d157e17588ad0c3a1baa138c55f079609c2137c5b904de0b72509ccb10de6284a545c8ad19ae3c824b2c2f30dee1bfc4658964947306bc0d881fe87330e8c1cc4281826a0a024e7c303132b0bdc18c498d854e17324c4c13516dd253e27684a891970bcc46549398afa35a4773456f898a07421e2c56f0789235e10788a30dee189c50948cb8c3632d40c1827d1bd11bae09a86ea917313bc4c648ad85d604d40c148a385e6186c65a889719aa1712314c04b1c650ab60ad82ad0c520662140c61d050120361798ac5112d1f4600c800b018d1e0e0818b3e8c9b0c2c54580c88b830a44023828e8617003c00280c885831df430c424786160b0412382b90bae2622185c247057222e415b824796220c2c32682c1108e21543e889d905fa0c140bc85d315f2175c28885c10a6a203412387830496231449c89ce901b0bf41828cb9033e10f4230818f02fa04e410281d902cd170628880fb0b811f46160885516220bc4439825d15c2265441247838f9e1f44135880d1342158c46b430b96020ac458282c1057222b418587831146227e2eb894e8f070ac445c8a390f050c2e16088cb113e0b9c51c830a960b0adc580c83716222c14160885505e221cc5808bff15c21df43344b118c9a0bd46b04b0d8ac63c02582c5d710e52c06439825d10a922b645688b895fb14ac068825093ab175c4ec480d919627544064a45948a173a4e7c9cf0e9612a257cc5d70fa12bd62eb87ce95e306cc0d8824e95db076c1284ae98afa17424e7c5bb1a9d08263798f2702e232c4379819b054a0344330820904a525f60f2807104990a962e682a5033123162dc897c80870104021829283cb094c0f2824c8c9b193415c88469113329c35dc2e30621193632688610d7622220a1c57508b6050a444c861058219342e985df118a273c465464d91120b0404988c514de19324e7ca6b1a3119361608093118a193446548d785fa04fc1498043031522261608093118a222446b48c5918a273c46b414382862b6a572c6fd0ba1199e3338388939f096c12c88ca844b273c1124ae18bae0c4256ec06b02c12b6e2198cb695a332fc6f446bb8ba61aea566c5f70df917a62f4807e959314442aa4ac58c462b1254ec619196225e254accc9061d29ce17d81cb14e52a3e17d81cb152927d654785ae912b02b40c042c1953a225418082c110e52606179844e912b0b04777898105f62a741648acd03820a341658cc7008208b4460856315920b0477788d70f9e1f444fa8895027202ec010806d00ce081c29c80d70a622ef2566c2c11dde22e2564c2c11dde26041608eef13be22e22b0c3c90afe15c42b04ac197fa0a7c60c4a9d85822b0445c82b915392b1637885c695830adc54e4abd818e08aa557c15100d632e2554c2fb027e030c0c54aa58dca2a863798ee6848b2fbc5d882451811142e28584a8953b0b0417d831310e52a6601c808a946b3b9c0ad8a3493eb0bcc28d89f50b8d2a5601c822a951f15e42e84a7794ee066a545c00902cd2a1e18183129503094c6f0824c94f7019c0414a77995e173a0e6c527039929ce061822a8583211c0e082c105f603ec15c851113be081c033808b018600ec66382d1051929be17385d7062229ae3348a638de63be24ccc3810b890b0616082e7041e0bec41288470382331c11680a50a36225c31186f113310b06160825b10c10b0616088898bae3032160c2c10572174c531866b0c360b9c44442c18bae298c3358cb50c360b9c42382c10262060c4124a6784d604ac1464a6386220b944124a5f85ce170a52ec64b0c5529660e0822e94a315cc0e48292949336942274a4592ca1bfa520c3f5083d28f62888552947319a46588960946b32bc0cc4a3185ce113a4aec61b04ba257250dc5110a99285e0da899e9427173c67e819a93f3335c44b49f58dde17dc22742118b76084416e49f18a56153a4f4c6e50de21df44b249e380c60232160c2fb03820b021d3c3a706820e5a2e0c3b50aa50b0614682930582158c28d85c093bf14440e081fe93bb05ec1358cc093a30bcc4e88182934303b44d049d99a5e2756768896c93a3335c6f449cf8c96187a4e5c1cb1acd25d665c809d12e9078e03881e2937b04e409f802092db148c4b649b9877210ea4dac15f02a126c616882c305ae08524d1c2d105860a3a4d0c0eb004115861368560839f0a3c1488047039d267e1358020933b0964326c20b05e2148c05789410c9a199c4b449958cd6186c79c48ad84ba22b24c8c24f131a094a10acccf042a0b72462c25b04ba23124c6c06d01052626456898584ba253a4c0c2b9117104260848b7492fb09b416e497981a6066a119c23305292226227888892eb054465c806b01e525c603381e085070a0c16e496f84b6) (ReplayFast.packedGroup 6 0x2db4365821f1a160baa446c4b317222e3410f84db1a260baa3fac7f517222db45c4840f1a1a12c45ce47f5895a1fd45c68b69081f016420747f596c612b402d8b73081f08f40b6425f9bce0ecc0658b750a7a150c75d87f5081e097c5b884db01960e7425985010d961b246728d0b1a7a0bac10f895b16da016c1a3888d006e39f2446c0670d9b0dec5ce42eb911a06ec69d824305d600cc76d838684bf1fd45d18ba116d22e1410f8505100e22a436680d703de194c5ca830904bd103e5bc8357081d1fd6033803d03d60232207c40f007e2dda207c06701150dee01f808a830f0ecc0658b7516a60ecc06585410a7a0e74295837b00aa103c4a984db030e04045bf889516e5061e26d805500ee032c40387f50ffe0bbc1008d0d1d0e0e1c5ce868f1d6a188c0138186912b12b448a816d0d92096469e88950db5254e1d98541128f032c5be440f86ca2df21bdc3b3019615045ac8b7909e637941a4800f000a11741bd894712b2255c2078ba506de2d6c5cd440f88e6103a4a3c37106f2254c2398431067225244a3840e92a711745cc895512a62d6e19c833b07d2133465b4b598766032c1ce8b59100e1fd429183890d1e188c4574b5982022de47588b6296a70ecc0658d9516f20ecc0658b750766150c29e854101962df41b284db073a14ac5a9810116b22dfc25685010d9234f4476889504ba09645b1824b0dea234a5accb7f02020d9426d852b095a14043648d3d11da22545ac81e90dd22d8a44ac88d073205bc349861b0d0e181c44a83870772373a5acc21f1d762d925a9c365137e1ffc4038b5303d2148c5c44b5386ca01dc1038d0d0dea203c5a98eb500562e7c1848b9296a72ea41848b9696a317642e64b4f8bbe0adc7014b3d85f2062a572c4e909ea08020b6c4dd02d918b669885310c5a2b920d1c6e703460c3a59ac2f7114518ce06a83a90c49164e22f830302a1161e01584b50669122610f8632869b01946db40238a22008a18bc4890ad9008e275834d000a020c2c6859318fa0d3418b8049007e161c2ca804b052601140118005169e151c2a0822f16a22cf459a8b6116be2d4c13d821f114d2cd659a836300aa328463b8bd3174e041c48e4b3598e6319c5d18b35192d2d3e1498b59067e20f463f8c6b06ea2d8413d8b4e96b32d645ad8c9306be32625adc36306ea32425accb5b16b20d6c5ab4b3d969e318c1b18c60862f0d3400284eb0b26163418b8d03116b32246488c8506ce324a18bc34d167a00e42a3803d045e161c2ca803b0526164c1f8800518fa16345a88c5f17ba0c5c13c827b17a90c5e45a88a7043e0c5a5eecc7718e60d546384b5189d6340a59ec4eb069a00142c9858d1abe2cf46818b50869b14342c68593069a37c463e8d69167a2d441fa835117be319414e8bdc97bf0dbc5ef4b51990a0dbc6494b3d8b1a2d5c738858d16a231f41a8829d167935a619d8d5e9ac301b473b4d5f9abe2d6c1ac8c8a9abf0d541b18b54869b164c2c68df1069a31146aec355184d18f6030823f1b2e18f412f4c899912322c1a98c9899130cfc1ad8c8898bf317c631434d89d616341a68c329aab1e1c15987849aa3018c0454d4f804a372a6a6c02900f9328e029807c8db7139c36d4c7d8b1a165460c4c7b98fa0d5463d4c8999120d546484c9f843e06ea64ecf3115c131ae649835107ea2f7e5ef829d18d5323e22b83ed088e11ea18bc317194531fe5f28c9d04f631fa18bcc9f07a6323a164c2f505920c5a62fcc6106aa317a4dac303136932de22b8431196d08ce17d81c10465352617384690d6e1ae435f86f3196a17e42e685c3061e15e42b182b10b650c36159830c93bf037465e43df9e4215ac1ef49058572277a16bc02912090b1616b80bf0a360b14118415980c20562694c06b1c2d285e01b8e808ab72bc42ad429585fa26f450b8294952b21b4216886e84df0b9454a417b82f609ba693cd2908cd3466421842d108134561f5828c99f30bc42e14cf785de061266bc9e91a5d32ce007800501991f5e215842d0fad2a5654a8184995b335c69747918f22225c1688cac96771ae4234478389f612a207ec0fd0f062cec0838b62976f33dc3f54285850a32cc59d810d176d2ffe5ff83388bdf17bc23442c985920afc14749cb835e33e21e3c2fb045a272c11840438086359a135c3c704d533fe4de818e99fb0b940c24cf9836608b2570c2e715c133de21687ec967f146c05f43379a1a0cdc2f584cd0525130626084c5051d1b7e59f8338855f1b7c1574ceb90de109c4384bff80962ffa59fc2fd027e01140c54109967e0422671c2fd142e0a4414781af1379336e173830e99832d1461b8c29137e2f920fec1af03f92fe619d800b095109ae1358df88933123c24c4287850e2fe2659c285020204145a24c0d8efe095c3bd41fd836207f2604c00b01993016264833697630ac41874783820203fc59c408980d20222142cbb10f063012141c28505052ffe17d8045009208ca59fcb3f16f6041c5a24b3f8216043459c4109980a042459f4bf99a1a0a241f8499f999e267c16e4bef848208f45fc4b878d1a11a24a5c2e71296297a312c4690c4a066a064c09d0072032259ac10712212cb612b883a9653096c41d4b2784b609744244b23801e385258fc52305e23b3a58bcd2f10992c4622d880a915b22b46d28944960b))) (q (q (ReplayFast.packedGroup 6 0x2040e4855d069601cc03488f111fa0a9c493434b84360dc40d7808103920db414588fd0b760ca4224844308a20b6c2ae892712260d2c15388f0851701f4769428980b21722040c21b06da0dc4725807300ea01a447888fd12260a9c0408926843728640d784c5129d02062dc84f7082501f603e8d95010228220e4c5bb0b720ca43c140818392020447a41d3871a247c27a85bb071e14dc12588ea8103020403e81ed143102061b2850501020d943688d8700aa01fc0128ea9126d0206202808115aa0d9426d805503a6086c47641d38d061a0430286d100fe347c6cd802712922b3c4d9828b03a5086e1fb808115aa01f41b280550512275c1bd8ad91b522b1c26789490a0a1b446c3807f004e26cc145821a899f0d94727437b8b7213e42c1428987fa1aac563858915b10206501836500aa37243688d87165501f64fb81c911ea01f407b86c90c7e33945af8ac506f6343404085b90512133c2bb83cd09e2145625883711b4d13c656383790d790dee6868ac50b4601f407b86c916be020626e837b09fd01f60298b5f158a01f41b88365057202021e0ca911b26365c1e0408189e2020454444f19b2e020455f8b6315a5020604087f887832c1c56f8eb1131d020602582d9058e2d8203ecb5f158a02041e0807d0d790f0601583c081032d7c04084f100fa1454511407d80a62d7c04089fb0da2361c6a786c91a7a365c6c98401046e2b4c4c38949013a159415389d700d6199c55f86db1b5e0fdc07d8d1700fa009c4d946678b76255a2b2cad30b76254c56c451596be020427886cb19ca0dec26e81ab0642369c2b28b5f010227ec27886d11b0e00ac651810d00a6353c20082391b2e1474333851489e30dec75343c1896216e414484cf0aee0f3419a8cdd1d4d02064fd805316be365c5b28081160e043433941098a02371c651408196be14145af8ac500a6364c5b2894709e2276c20082371bf602041538d4f0d9234f436d83c107ee0ae45af8ac503ee24bc084892b16b619c2497c9e116b624ca084c1f703921124167806b1b72345c49780fb12ea0422497c07d004e24bc4dd8b5b83a62d6a040cb0f021a02024edc94709e213cc6c9898b15ee2b7c153810d13b637ec03580531a9e01f44a68027013a3b0c4db4b6580a6365c5b286d11b0e353c5b38ac505b20b1c29e8ea904620ae43fc43c18db60fdc26e8dd1078236a44f789c5134a01ac68b4b6789a236ac4b14b658a0a2d7a5b1c5bb05b20b3c2798eb1049a14da5b0cea91a9608c25afcac503ee28625adc5a90aa92d6608385c8929f16ec2dc8329129d24be0128027125d2b160e48ac496570dc474644138826160a592c36506e22afa589c5d719392ace58983651225264e4c98ac706d22bea53fcab106c22aaa4c9c36d06e62b0a0e4c1c903ea07ac1a7c9ff13920a744fb41c994fe0d2c4c981c914fe0d441a781f503d625541b68a0294ff072453f834e952f160420c44a18942282253fc99314060d5c50449ab93560d741b48abe93572b7c1ab8ac2932700f4268833a92ab29c4558829f1639132e265835706c22b1a265cae306da2afa250c3611429105e46d8b30869f07e450c41c983f2072420b834f15cd105e0e481f912aa03dc0f58a75152e34f403088870db6365c11b8a7f07ee1284592434f839207e44aa80f703ea2acc0f58a75152e0a744f285b9069e265c0b9829f09aa105c595434f83f207ac0fa81c906522acc53a829d13ca00f42dd845105b6112422181af069e264c265829f0aba2caa265c4cb0a9d0d3e1a88b5a8393255469e80f703ea16ec4fd81c9135613746c9834f16b216e4224844d13a625cc14f89ef16be276c20d80610b06365c27889ea96bf13dc6bf434f96be274c1a7829f13dd0d3e1a789db00c2221c36d8d97046e0fdc25089ea96bf13742dd8b5980ba0a7415381d71b2e2adc55d823712a507260f585050d9633945ac84d509ba072448a4b5992aa27ec2dc8b5f135629fc5ac84f7082f105c2c14b599a7a03dc6cb81d7046e16e45ac858309e228825acc5bb07ee0d1c5b14a7f83ea2d624d5c1eb13ed07260f58329007a16ec2dc8443089a06bc4a384a914ca133c0e48a7f097226ac0be812b082a381a5afcb5f06a22d825b1c95315dd2d860f58a0900c227da5afc1eb03ea2d644fb4b5b83ea394c19481f90b7616e40d784f31e5212a25acc9ff16a70a7c514499380ca256e08a808a92af13cc29b495583f21b242828a1892a713c429b49478b7616e40d7832709a212a248ac4db09ba29a23fac8db15d51b3646d8b148ce329c45498d9313250dee25884af15a90bae27381730ce2090a0c3c06703de0232003c541000e0ecc4a34007830e0ecc06580071671097e030816c800f0ecc065853d1bce097c175806306f61b343fa8b91173a12c400347f5895a032c3668b73000f137428086c900c6032c5bc80071b5d1b36031837b0d9a1fd45c6835717151fd65bc84dd095a19143fa488d843e34ea3fac063110e08dc0798007800e022a366cba106ae1b32175c25f1bce0ecc0658b750a7a0bac4468915007e0cec3fa84ab17422e4426d8894922b2de41ab8b768feb12b46f387f5171a137444a47f589b60d5c1b08b770fea2e3c44ac6451b2522365b4835706c22d9c5b587f5807e10dc19c42eb8766032c1ce87f50966223426e840f0a02) (ReplayFast.packedGroup 6 0xc9c2d0859507660fc420f845492670db41aa8329185922d623a832d06521f240fd87db06aa0db461647db86520c9c610836118351f263e48475065230cc1938d5c8fb3117c3ebc45908fd1f2623a83290f9230441938355181d1f2618483270f920d5460047c98652300a23bc47508ee0ca41aa8367185111de1948327116a11d419687bf0f9211dc0068015065a11d419483271b0a36dc2d08595083e0fc424184548f931efc194832703f611de23b830918da0d6c63747bf86520c9c3df8c8306e632023dfc36106b6321a23bc329064e31ec1ad8c7888eb11dc28884748e2f087c121456d86621f2223bc00d002a023c1964475864e307c23a8357187d11d61948c2a88e31a741ee44558fae1f6c21487d8865b0c9c196845506c611be1aa8b4088ab0cb422a8329064e0dbc60d445586522d0a196c329064e0cae60f8c2b06b22d1a166c305197108ce1c68c52812f00b400f809708b21d8204bc2330bba30f41948c33059a007c016809706560cb422a831f88be1dd41c7838d14ed0b362ee8a2e8467007c01680970ec20ecc38a89d90f420bfc310813305b201f45178549045904ce01683b30e2a11644eb801506560cb409984551266117c5e080d50ee9025e0bb8760805b0ca4193802c803f0ca41938741003e00b60168233012e0b34503835308f108ce1948a0906ae0d4c5608a18812f025c016832b065a04cc119846f08ea1152119c329165e2b0447a413386560cb4238847708a9025e016832918662c941aa8479188900b64b98329064e280c6138c1b14020d6c3df8c1e803f1d041948327169e2b0400f8c1b183a30841b28361168215b43a7846b0d72186c65a878f1bd22b5c2b1851b005a04c405283270652306c18f8015001a022c047811518022ecc110805b012e2d2438b85ed02661cd4119872c8e2f06ac0d487169693190c31c8d931d2e1c5e5f881eb17c115b600f83270652306c3a08b4f158230841b28b41183a00540068b77022e022a00fc741169e2b0400a801f06b20d541ab8c37169215b460a8b5b014a045c44b864f0c36188c5e486b90de211ac6f4827d0e2d2d6e3a0801f06ae2d3c5608c3718962df41c18549188d15b600a800d0116023c08b811503ea07bc6038b7d17762f9c5fb821d05d5007e3a08329169e30a45608c2d18660dc45a1836d18560ca400a800d0b1e16a42cd8c31182230bc047855709b212c40bf8329003e2f8c0f58c0317e615b4194800d1a720a745eb456d89620ca408a88951769007e194801f001a00dc13d8e690c6e1b5c6df856d1c0a2f0a560c329158230a42a58c3295832d6c006835906aa2d7c6228b4d004616ac62c8c19158236141508bda958307cc5604b5f96b60d542d2854b18692d6e1938c270a9630725a7c74106520c9c5928b2b0b4a2cbc60d835b183d2cbe1b3835318552cae19483271656306c1ae8c2096570d4c1b48c2c964b0ca41938c2706a630ca56cccad115d2b1655b8980941b0bd45a7447988f2283450787bf18792afe2d38c12956f02b47714973956e25cc193847108ee280c5008cc4956f0c9c60e47bf88ea11bc66247178e2e091c3df4a9f85e6186c65a8999112d29f635c8a2d874211a24fcc38d0b9d27462b1813113a1279649b8cc493b7188c21d447988f228b44ebc47908da11cc5178cc493a72a8435b49b38a3602944c1c9f915ad25ce1938c26891312dc244497180ce36da4a9c05112a5255e02a8029165d254e014807e8f0f07f43c3461787b212e413e8616928f0be4775493388b2358c497c45f08fd23d647a8c3f186a0d7461543fd87fa2f5c1ff8c3087fb0ff41fd8bd892570e3c5df488d896e223247ac8f5186e0d8461448f586e60d6c616447d88ae11f219ac037066923b627c85b2917737444e947fd85e6332c56b47f9871a2a7a084c4dd021a04223c1cd9514f11af62d48ae28d030a9c5144673847e1002333c237047e269c47e462980d2023a2e4cd9516c51086699842081030df457f407d810201f4420458980ce38ac08a81e512e115961fb817c8abb177c45b44f780aa374a209c8bb0ad622ca1f7c009000a059a118c0471ce5020620984f700fa18a4744823101020fbc6d18a0911ea0d8c50a44f784620204278ca0911ea0d6450143ef858e110c16a844d0aea34741f7441388262862275cb2512160d5c4834413810208c41f3ca0906ca23d2145cd47121e0d9456f42318516018c0408231002a16ec2dc81af1a1a26ac2098adf13162b9c26283e70951104e1458081046234344d580150b7616e40d78413098a13a628484a887cf13a41c88aee8463020403e82d9058e024408b8a0907ce0d5c50187fd11b608c21f3c0810516018c033806500fa024408b8a0905b200542dd85b9058e06bc27b89e507ce131411884a911b613ac27489d706aa13c42d589e089ef28242dd85b9035e13dc53a897f098a12a4274839314f913de2dd85b9035e13dc4cb84c5095213ac15389a489ef28242dd85b9035e286426284a909d20e4c51044f189e227ac1c9897289e313c44bf829d130513c62788a6105422a0a278c393053a2ada267cae708272b2c1a98afe8697339c08a80a285b70dcc1ad8ae68437086c16d8ae306a62bea16dc36706aa2b7a10dcabf15860d6c5634081810234345014081865216ec22882db0892110c0d7821b06e2)) (q (ReplayFast.packedGroup 6 0x1cb6110810b02c60ddc1b98740844301f43968221149d1cb610f821d12bd058e2a78163100d0f0619f807d17ca243c4a881071d2e15b4318823701ee0f046ed8a6c8783014c1e04421830e16ec2648528830f01f416c82c70456378c00d40818b4e28640408a2f00fa16ec3a78be5158600dc29d8b0709ae061c3968529098e2c2c2108760830f01f45f28ac3006e0b64163821704561aa431a8d0b0ca61b2c6e689ab06e2243c01c8069030e022c53680fb047e09823bac591161d1d862d48afa8e9f02045178a030a7628843a7875d80fa27ca3a7c4d706d212c42dd8e1b0d96342c12182170a52131c3938a228e8316a44894187801a00e416a844d036207bc4b88067030e361409780b88103169c517807d01021d042ce84d28e832b2c396800d159601f451f8acf043e12dc56182d9058e08b42dd85b90f3a22a41c0854f09522b944a48d5b1a6a299420789868e5b16a44c940818b4e28bc03e872d096a1d04269874f01020df45f2802d006e3d6a3a7c00d0b7616e426a84a9010206c426e837d14d91d062ce8a2e8e7b12d401b821f1c6d1cb65818b2106d216740068b2100fa16ec2dc84d316621cb426a84dd095206c453c472d80fa293c01b84210b522c522d3c5a7145d0886110893a8d031a044f5872d13cd1cd63fc8a908e6322a41a088aa8e5b08fc10f88a48e4f00dc6728d0b066a15ac0df471d899a072238ac117153103fe07f856c8e2322c423988988e0f0f0c21883ec8c7b0b44161828c8adb087440244f1801a02f46964147816e051a24ec843108e109c422449599d621ca23ccc2307b23132239cef9195e34c2193c6bf0bf20c7e173877d061d025e1d4831c801b003418f8472801b025c24a800d0e7a0c9c38384790e5a09744eb44798dce1c9c35c86bf196a17e41738a5f0b8a0c3c2b1851b0566114c39a447781d20c146764455860a3b5a196c46105990c9e18f874f0e820cb422a83a10baa109423286b70de60c9c56089730a921c4445a847888ab1c7418f84550e9d0c7e006831f0e790ca62be860a864f2c943ba401f81a2007a122c30119b1007e5f78244801b11dc0064015818208aa006c00d0e9e15b41d08015093a0c9c2ef84f119ea085c183801f0652324463a8c9b0c7a31a22b6c5df001a1d3c278839d08d21adc379847889e33c2c19344a38baa34ba24ac425065a1d02193c477001a1d3c193839d092a2e1c37744958bbe007c25184950a521534049856d09e11c46799872c8adb16ac19644f19a5e1e8223ccef90e6111de00684738baa1d3a236c5f10b890c9e00f89fd0bbe15420a7c5df149103c629880d71de900b603e8be5043e2a42006c5e10019006e16c8a00801b003407884730ad90036078847908da0ecc016801b001a031c0a7839d08ee24d4193876088f3007c23c80f0864f0ca419384f1111e3312016c177005a3314078846d0adb007c23cc5530b56024a016c2f9059e0c6200fc4a3093a2a1c3a7801f005a178c595435b99a634ba04bc0970e9d00b639e8a870e9e0d6c2eb802c86b72a1c3a787c5063f175c04b401f803e0c7c543874f0bc603c41d9847308da0d6c66282cf058e0c6218fca870e9e007c2f184a3093a0c7c7858536863f007c25184950a522a1c3a785e301e215542d586f4803f2a1c3a7800d0036007c3ae831f018e1c440568935075a1f1218fc01f063e0e7c3e2431f950e1d3c1d980f106520c9c21a84370ad9007e23c801f0e29053e00a814f198a0b1c16c807d0455007e543874f076627942eb802d003e0c7c24049e5950e17743a7431f865200b418f8c328e2b2a1c3a784790746175c016871488f32a1c3a780f10bae11e249ac0f116f611cc236893513c92a1e2ea83a1150d1f362ef89468adb15b43e68c808adb15b43e24b398bb234aa597c46307692cae4a38536950f14ac6954a0796aa281c5ab42cd81d20b32503c35716b9280603e822c911f0ca4193888e93b301f416c82c70459275e173831a92e72cac1948327183a30a41ab8c368f9b25cc3e64775864e1dd461348b585fe22d24b9c3410f8923ce2ed8a5e911f223c4794933887a0fca486c161083d22d60608ccc8fb70cc460e47d599a6173a3e4c2f5056e2a1a0c1ccc903051efe1d08f328eeb0ca46198ac106ae312a3b0c76101661e821ccc3990cee186223fc523121907461d78468826715e45a840f181e2120c2e9809681e30744099832d0652005400d854b076611fc38a845d08be1f54078877502e203544b08bb9176a189c1fc860683a30cb422c87610266125400a800d00363c542ee85110e2a031c2418547011a02b45bf85230f4208bc0e88e4901e603f23c5c1f903a10d6e00a800d1aca053a00fc459003e1d82099c5dd06b60cb424183b30e2a1f14099878b015a02bc3b086210f411e2e24183b306520054006832716fa2de45bb840501162ce2099c4830766003400d8d65018e116423f84490bae04ca1adc6f5065a0aec3c5432d86b60cb42ef8477802a0034242808e88eb0c0c74f435b86b61cf222ac5d5003d0d9e1808d4486b711542e9847508ee0d6c1b387c915821efa3e4c47508ee0d841b38455064e152c6104477864e0d9c1948c1a86cf11542e9847506aa0db41b38329158230b222ac47508ee22d43ed84550f911f6e49987da88ab0cb400a8db7001a361404684750652) (ReplayFast.packedGroup 6 0x13a21a5c00d03fa142a111cab1154e0dbc481421b80fa0b1c16a821a81f328640168a2f00fa0b1c16a80f90437166414740f9945e00b450c80f90b4a37cc00682c70b72088c03e85bb05b2110c2a2854b0a1a1444284822d04360d3425481a9031e006460440f9945e00b41a5858d01f10d2e2d28a2e84471694139859903a600ec221844d0b1a088c095814d1be60fb2111c27301f1088603e8a85146e09ec55140f9801a1134224841d0db20b3c0a882c7062601f42dd82d90b7214fc2a2854b0a1a14442848991045a29ec2548603003203e436082210e6a2a32110c6811aaa29820e9c07d03a628ec52a827d1351086e4638797129e086a0e9cd4304f609fc4d741a980fa088451b894304462a6a0b6c06703e636da06fc4ef03e629ea03bc07d14ae09e44e2402d805a169c50c402d835227ec06f8a2f0b3a16442d4824b005a0de42078b1d14e2172426c8b190c8a19ca016ca2f035227ec03e85a701be01dc100802d0a860b64167824f116205b42ae418780a635320b6c2c704ae22a42a4801a81bf06a44fd802d0b4e28bc06f85c900fa16742c8824b030e0b6c0e9896b150605b452b41d38b92092c16c82cf049e01f426c84ff0d96074c68584211465074e26c82d9058e01f411580690496172436586c91a1603dc2a4822103a60d2c74b8d3b12c600046cb434b835601f45298a55047e144c2ab87930d850b6e034871483a701f45278e970e2a257a0c3c24b05b20b3c127807d11fa0804493891f124606ac26e86670aae13fc3c086cb0d861524289891a81bf27ec0d4802d145e037c0c3859d0b52092c1a584cb122a01f401f81d3148629a427f86cb0d92342c07b8e971b2625344c581171add074e265803f122a01f42288449088611341b08a4709fe1b2c3648d0b01ee3a5c338860d00c6074a0b1c07d148e087c0b14187830e0e020b1c6cd0995037e4fd81a9005a169c517891500fa1124167844d0b3a16442d4824b0832058c36586c91a1603dc69e82db124e2a0c52b8b1d15ee364c4438e971ba2269411b896b13de04544ba80de85b71134224841905b61134224841900fa058c36586c91a1603dc2458a4314d23a5c6c9894d1316045c01c8d50891734f407b86ab091629c433889e1022a34a2245c07d07f6367436d804d14661c54210ce97127d0b6e03e82011216244c1fd88bc835327ec016839d0b4e28bc03e859105b6365421088f9124e242c0d484b309b20c8c1a5859d0b5235ec49189130d961b242ab83fb1a7a1b0c1a3805b0a5a3bd2210ca2f1b2a103c51785910b5201f44f98a29141228542598da91b323d7a1a5c34b1215103e1bc83650d790d2e1b0874085b707bc04881ef00ce339c16d82d9059e04541a589a71aae02141c0c5a909950d2e2a1825285b700340f7897100ce06c416c8451059e0b54226803f1c4216241a58e0c849701f425984af14a9058e753850309b22a0a016c02d13f502064d584ce805b02040b1803f1a9600b20b6ce9709ba388a042c75d144228647458936805b02040b1803f005a0214125816d03de023a125c03f08920b3c0458cb9001a00fc0c385bb0b72112416780e902220384110815106761e74461848f02be14c429b88cd0b0615f459b416d805a169c040875d030e0b64167816d046e093c126852b01a23ac4125821f16422bac53c84b304bd092e53b889c82db169c04081630eba0214016803f030e0b6c0b6824b1c8e0e0411e838f1186087c5754381871e29a20b6ce4702d90b6e0e98a1d141e0e0449b416d932e25fc4cd898b0966087c030816d08e62272042c02d0b4e058c3ae82d908920b3c033806500c6069c1268711010a25dc12581050915092e57f8a6d0966103a016ca2f0b4e02040b1875d030e0b6422482cf05b6019c034806500c610840d3824d049612b411e8505005a087c1c78aea8a0b200c06a889a895b12b44cb424b8eba01a4033842105b20b3c031824d089201940c3844d010a16a4125841b114a1cc411e898a85b728bc2d385a905b512b64c7835d1315108653a8a6906ba29b216dce4711e9092e016821f05b62c520e9c1110115058e04081870b4e28bc03e8163078210840e98be5149623e452183771152153c100838f049625ea0e9c07d095a0a2c45482010a0a1b2c68586a90052243c0e9890a8e9f136c70d44ad95fe2c8448b8ae7021a12dc1af8956878301f41e08de30a7612b45f28a43071a294a256c21d12b22544473894d021a26fa1e0c07d005a1cb408683c1149e2c844df8aea87831cb4086807d043e292c5218377095a195447d424b8b7613d4125853682c702042d38a2f00fa10840b1872d0782292c10f8b208e5b01f447c821f12350f0651785a7010210840b1802d00fa0ddc1e08a4f096600a40848782878300b41bb807d095a087c6ca8a33081e153c758897a805b00b4581416380fa058c1e08be5121e12cc01486a91a161b2c27f84d90ee90f0621083c11d62153a1e0c163030e10841e08d9511d601f416c82cf040209343cd88fc87830ddc08688070a9e3ac408f416382c6108403e8a4b15fe2c8448b84b7021a00a469d86350ca609840068045030e0b1c19d8339092e123c1e0899700de02743d480cc878308dc11e8a7500ea33d20b1c42102c62bfc590838112b1058e2108221030e0f040b1872d11cd058e1bb810d02c5))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c16c808d03a60f94024833d091e2642046c0f907ce22ca040c00d059e01dc16a8001145e166c0d882d9089a019c6db8de104a602046ee803f025e038c0464081858e110c0338db7005a074c03e82d5051e28bc07c8d9509fa11341f981470a9202044594147858e03e427e807d05b208b42a78ce70352232446383311405031627e807d05b20b1c29d8543045a134c14583c1115101de0068a2f005a03e400081d90b7216ec0d881db0952163c02d804d05b20b3c129807709fa01f410382d5058e166c1478443028e193c0888191029610dc00d80c4828f00b4163807d05aa0004517859b051e074c2ee80c5801a03e40008d950b7216ec0d884a9084a13f42a784c91e4a020447187bf118d01de27e807d040e166c12582c70886045432781d3031e152427f84d312521b2c01f8d0b018a06a40dd89f280b7365475d8a2f0a862824507838f12ed013626c84d7166d00061018d950001006e11189f28003003410c81c902c6080c0d880f909fa00b403e85bb08a216e42248443089a00046f584db003601dc0a384f909521ab425581d31af601243648d3d1ba20d1c4e6804d00b6079c095897b134233ca0a3c00d089a114403e8449088637ac00d81b10b7616e420c88bd0b6613346ad84a914a6076c211407784060864000844d08a201f422484431bd6006c01680f90392058c27e82c705aa01dc2bc841911c234542d94077801a080c10c8001089a114403e8449088637ac00d80f909b60c8c01681c902c606c40ea85bb0b720b1c16a8a5709f212a435684ab09920a3c6bd8a4f0f722384364841b02a6079c49488c7055e147c13485e6803701f41fb83fb06f6295a000c00d005a03e410181c902c606c403e85bb0b720b1c22482d5089a12cc00d84cd07d612a414684d509f2140c20c86cb1a16000447081bf006615f44e24001801a03e4259802d0406058c2dc85bb0362072400d84cd0952135428186c91a7a1b2c68583eb089a112427c84190ac6086403b81471b3a0fec00088bd0d52076c67c88d90437298c3724147955609e44db407780ee2aea00dc00d01f200b410181c9036213f42dd85b90036132447684a8803700b407c84b30406058c27e801b156a2bac59884db1af609ec36586c91a1634f42d981bf00020d1c1fb837a803701f416a82c7005a0a3c07c84b3040608640e48163003608840e984db1af6012436586c90da2342c69e8d87037a37444ff800d036209ec16b896713da248c038812b0042051c045401b80fa0b54163802d051e03e40b184fd0b6615e410d801b118d086e0b18a2f043e177c46e88890b9908660e4816301f200b403e84510892110c2268a47156212cc1898ae31af61b2c68586dd13760fac58d834b1cd206ec017860d1bc608620e4c163040603e401681c9158e365403e8a47096616e457188ff1af609cc1a586cb19ca342c19a8243079a15dc2638219962a087c54941c982c603e40168a2f06261d7450181c91556136c25984051af608d448186cb0d9226bc1a78d3d11750726259821903920dcc2028af306a200dc25985b919ca342c19a8243037e0f341398577098e086c5754373896616e4485892311fe35ec13986cb19ca342c19a8243079a15dc2638523123507260e48a0886a31b2c7af858515ed072671e8219096616e426d88ff1af609cc36586c919ca34f419a8dd1079a0d444e185850aee131c0e4435193920d3e095803b07a90c4e6ca8202839327044d689c509b21cf20b1c20301f20d44517802d01f2080c0e4856300fa12bc1898a470696365457184db1c462b8c27e8ab300fa291c0dd816315250c4e0e4856300fa12bc1bc836106e63654521838112162b7c46d8aeb0a862bbc26b86e10d96342c0dd821b843e2a320e4c1b104362ac453f8ab906da07242668aa684370c4c10d81b1069e0d841b684210826105c24581c90fea132a245c4cd098e2b3a20bc41715a910861b68361036210840e4848b099a1724599448b8b922b4a210c00d0b7616e42658af315de13346ad4413869e0d8403e84d71b2a132c5798a4307d626dc3708d0f0db90d3e58d834f06a33654265434f801a01f452384b3036216ec2dc84cd07d612a44dd84d51c490c4e0d8837906ca0dc458d8ae30e3a2b1a10dc1b11226248c1b0836d12161c74483420381f200b41898203069e086c558837912050d3e47e837914e1086e1a7891306c2086c4858351053a23c21a7c37906ca2b8c4aa8351053a2782101c02d01f213f403e831304062102189c0f9005a0c4c1a784a113ee27fc1a88b5286270b3c01682c7062601f407c84fd03fe22dc209834d069d104e173802d00fa0b1c16a828d1166074c2b18a5f0de2103e2fc83d385660c3a1c0c34b06c208821a5cab104f62c6a111c9ff04f6288a110caf304f62aaa10dc92712060a7c47e40f9943228bc07c85a50b7228bc016821b0b3201f42dd82d9058e110c226834b0702130c25f83ed045a088c5498aa30442240454483d306de237a111c44d08860fb403e840f044610845238a55147e0dbc2094223889a110c1f68ab90446104a210c421043e2c545678b3106de0862210c8a9114e09ec56a836f1635103e03e890311f21cb44908922870316e42dd834b043601f416c82c7059e14fc1c08af10a8a177c116840f181a1e1a207cd5515090e0600685b90b76) (q (ReplayFast.packedGroup 6 0x187435c80128037006c38c81af08a1058e00583d90e72058c15f81b3035e08ac052851b03fa08ec17385c50de2113c3bf423b84b61c2417384c683fb06cc0d78015036b260c38c41638a3606cc0d78163002a1c644c180a504560bec228801a82c7146c0b1801905fe07f20b1c1b5036602fc000816305ba0bfc3aa41fd8e320b940b7851b036206bc56b87fd0dca1bbc15885f7051a1e3c00d827504f2198411c823b18ba14ec62d41638e1602b44c140198a3602fc66781b113ee28bc11f853b09d5004e3e083ab08d1002e00583d9036206cc0d780130032091414782f706ce2764115853b067900660d781b3002a122c3ac876f036206bc30e86f70c4e12fa009c3d9036206cc00981af0032091414782f706ce27641158d63050214ec52440198e72002e1ec800b060e0ac40fe400b82c605fc183800b036606bc00c824f057e2af2127c16302fe0c1c11b81b10366093c0d787d1045e14e429d853d18962fb45c18c3d021615b20b1c49f092e06c40d984a7036a1c640bb82ff1396105c12781630a7628ba20bc3050e420b9c2244307836606bc00a8719089a06bc0d98015060e106c15882fb082d113617281af089911461728450891b0ac43fe447993d22be2224c1b109b1005617f801487b31dec0a684ad0f310cf60d88bfd035e2fb407d80130226044461e8b4d067a312c29c8c51096e354c7588c32867b00a4259833d02110f5e15c827e867b0d946f28c32863b2ef411f8bae80bb01746cb82a718a50a3e18084788407176418e401b80361eda0c1c5d51dcd00762b485670919006e00d87190f7a00741588448803b176c17281af15b211343cb401b851e10d438c83070036007420b82fb04e6060c2eb84ad09d1060e38c81498bae2b6200ec28f0e32175c15882e5003a158c261401d860e006c2ee85d705620b9424b800b003a080c19e81490996060c26184a507b20f5c64544a595b21e8a101c4a5093e125c253845704061c1a275c1b3036a287c51082dc89d31e143bd828d85f60a32265c1b5035e3682147c3070036132c158841705f6175c2568724851b06d40d7828f13a20a32265c71909960c1c00d84e905721e32274c30700361c6417281af0bae130c58681828997175c17284cb061d1366187866919621bcc25f44d58566134e1738ccb0b85133e28d8af8899b146c4e544cb954219a2256c4ad05721082256c4ad0e52148c263caf90de2113e2fc844f061d130e568830e897f066c57e85ce8813054c204447b873a046a218c45d086211ea245c1b103660c1424544ad85c20b8c3cb44ab8cde1a340e844a985761082250c52b0aa105362ef814c891703a41264479836606d417b89cb167e0b72211c2ed0a1d0a0617b800b036606bc00c8abc84ff006c2f0814d890a1c9200dc4a5092e002c00e84a7035e0a0422c801b084615dc0a6818f05fe14a423c827f0a461ca213fcbe904fe313223ccbcb179a15ac29187a280370a0400d870d1e263c8c3cb84a5092e002c00e84a70aee05343dd833d0a52148c23c8bca85030a04211c01b1e461c0a195c5dd0fb1006e24b800b003610dc00e814d094e15dc2ee81af0e661ce42eb8c56803703ec00580130116129424f8497094e108c101801b0f1206c40d785110401006e00d832a85030a043a1446f81aa2f02228c2b30899113e1588420889b187474941fd83fa1c92156c57d0559112621087848847127c0098d0285031ccc38c87390ad60a02210c5111471106e39982b30e71105e005801d036a06bc147828d0aea0522209cd03083d07f60058013011607f2140c2b305010fee1298af10351003e0078005018d0fce556819887cf07ac53d43df815a09ba1ccc399089d0f5618280e9033d0c5e182831687830cc4613421b84363c82008c0170022078a1c0c2e71e320c42055c2e50156257467b437b8baa0dce2f88f2086a31764305418385ca060c6a0434b8a6234aa19ac25b14dd0c5e22f8d21001a0542189c9df1a610b562eb886e858f0274020800c855f32e414ac2bf03210a2e02c8d9684d3145c294424b809e1ec2111c06f1a09040e61d8bbf02062d2a110c5dd147908660898d6e801b003465d4215801a26d2101c00d17f1079e0068cfe83c7003467141e1801a0a520e9c00d133d072600689bc837f00342f241a9801a26820b1c00d0429057e00689b0828f00343d4412f801a156a07cc00d0d6103160068f2481730034492408d801a057a042c00d19dd020600680b880ef00342544021801a008202dc11513c5013625783171bed00b601e878a8037006c2378b4280370dbc1b18c1a800300b400d8001145e27dc4ff829f0b1e28a200dc0f909fa00b403e804d040e01dc02d81e309ea006c45885311441016e07c84fd005a01f40268207003601dc22482cf03c201b40d38710809b019c00d80f91b2a13f402d804d0e2a2824510838d141d013604289fa803701f40168001145e166c00d80f9009a3654040404d945e03e4000859b0496163c2a18549009a13fc3658d0b00fa27ec4f98c9f14390206504835d141d01de0068001145e166c07c8d950b7616e403b8081011a356c06289fa81c70ee41ef408d81f228bc000858f009a00b4163859b049601f416a828f09fe1b2c672808d09d622cc5118a030ad6145439388f8811b28bc01682cf058e01f416a80010b36) (ReplayFast.packedGroup 6 0x312404d80c98966136c27f40619a1a2fac01b8bfb004e31245e7803300c2090462984f5046e132419d800519e9018601b8bfb01fe2e04030809b9b2a30c2030c4db0966378c6278e231119012e14e8bd8804f2f3c0308bbf1816026c6188dc31696009c0808e7117f600dc5f5804b1a0e3a2403983cd17b2049414e8767182e17f40fb8615026e15ba04dc061177e026c03c8c3a8137018449540798a82018e1c98c5280c32f3c030806b00c601bc0368bd9169630c45fd80270822045c6214061979e03245f58e7717f6341c618809b00c2310c74483e318aa302c07981f903ee2d2c60b802704fa39fc5c0810700f2180432f85a5056a3162079c0c917d6012c04d8c43181639dc5fd8d0718620184720821701e6314c1198c3b1cfe016c5c08b59169503ce605853f0b56316460b8093061220fa04dcd071862302c0648beb020a2d2c73b8bfb179e009c0298a25082219f41b18bd907ee0fe403f85fb01ee293462980f300a601fc2fd80f7110e08e419181ab01a20e740b38d29024604842f480a50136198a082c04b03f2023a064cbcf01162fec6058e7f1cd62e04618821d00660c545a5810700aa38d40f881b9182d02760898c168117302c01bc08b186202745a58dc3189203245df8eb118a608fc01b80fb022215b45c04037806e309404e8b4b011630c401f82dc819302745a5808b186200dc6128dc31892032461d823d1b2603fc08286411702194c6f182610213087c62740c9813a2d2c0458c311b86312426e84b3019222545df40c9813a2d2c0458c31006e309401f806912b500de04e8b4b02122efc0648c3b022a00da064c109177e022c61880c91d62314a064c109177e02745a584e301920dfc5c080390222387c1bb8c488193022c618809d169601a41b482be806f04245df8037013a2d2c0458c311cd6379c6248c5301921aa43188d0b01ee1b2c02e8dcd17b20db47298c428193085c10e80c91701042604e8b4b011630c40348109187623bc15fcd071891042604e8b4b02122e0404582db1861042602c809d1696022c6188ec50c6203dc6cb80fd9bce314a04ec109189202746128029011630c407e82899cd62efa07ec10101f9042604e8c25097a00a402984dd06e21cf43628109189e314c0fdc53d18750276029808b1862027462481fb1b2e364c6298eb1177d07ee014863f1a163a5c44681d79702378c627409d8052014c04e81fb177e08f412585fd0bf6342c07b888d03ae313c2438de31cb22e020fdc08b02e739ac618409d82e6310c1ba809d187505ce0458c3109da18ec5ec8117853a16ac60b40fd847a03f44468c4f022e312429c854718a630ec1b582be822f13741b8840101ee10c2089c5ab188503f602986310c7203dc6c38d971b26092c6298c4906d603ce2a08c3a813b022c6188e6b177e370c73f80fd17020874144809c8117022c0798113169600a41af83591876309473f8b81020e2d2c2a0891118a5044e079808b09ce01840898c25006e0d4c1aa8c3b1886045c6c08c1702e618fc0decd0b1cd2061e2cf8c5482e7075c0b9829d046e2efc5ec80631bae34e2089cdf3011503ce045806102262d2c0fd8c3b030e309446d8e7f189e2e040de80f30c61061e0458113169607ec61d8117063a0f646c08c168227061c0898c3a830f00a4045838d021a314c0c385fd1a160baa089c0290116044c318830b911a05662a38c4e82270184079c0f71b2e02762a08c528117018462484b3011603cc5a580290212058c04e8c3a81e7312404584e703f630ec58480f281173124273836506ba0d5c5a58c3b184a045c079803f01163a5c0318631177e03dc0b940f398922e0404e836506ae0d845a58c251886045c01c808b001e0c2c74c845b05fe0f940c7409d970212cc2738061144a105c5a58029086203dc0b48401177e08dc089809d01e601ac5ec815900fd10c625986d2882f12cc6ff838f81ee396c6c98bbe83f7139c1c78bbf03f6312425988fb16121b2472d8b8083f70e3c5df8063082e2e0401c8e5b022218c450b8c251bc6388462781fb096e223410f8c17006606ec5e7827b08370fac62a441786fe37cc61242eb911a14e4627411789ce045c08a8b81177e0874017817305d618fc6128d0b1be61aa462443d987b22f3c1698e3d18aa167c62143d9869e19fc2b286da86ef34e418ecd8106390cf620f83fd11790c765ec8307853a305a16ec06901150b665df806d071a341c61842bf830e3564526428b89ae04341bb86550a0108a60f5822918162fec69a828b177d0aae6e88bd8852b2f3c1a786ca851f0014682428d8b62008c2db42838342067c21e8294850300ac1b78eae849f0b84127427f80a6353a13cc4d70dc1004622b843080130024008427583de25c200dc2cb003500b6262802c81f3073407c424f85660aaa11dcb230c9907f60b88efa83cf30145ff41b585fa079a0d9c2f11281058e0178ebe82bf200436f401f80fa0a0a00dc2d902bd00662f18a488027178c4e7400b87b2002c00982f7139606cc0d7822b00360304777851b036200643d282ed0b8a1b9465886f30bbe2ff4524876d131a066200cc1b100320c0c37581630a76007c18e416397fa08f45e0401b836606bc17b822b014a272c28d81b480270f640d981af02c6272c65582ff003606bc4e582ff0eb206cc655827f0f9e))) (q (q (ReplayFast.packedGroup 6 0xa462185ab001a2d2c0148c431caa2f640168bcf024a00946128035005e305c30b8186805b00345a58e5517b2009c0358bfa8053009c5fd800d1696370c61884e7005a09cc0178025184a00a40328bd91ba219fc30a8db500d62f3a014c00d169600f4014808e805f00bc014c00d1696009c0148bfa805f00345a5804d17d600f40178629186100be0068b4b009a2fac01e8025184a0d4c61d854100b600ba006c00d182e0094612802717f6012c02982810091012e04e800d804e2fec0298025184a00ac025800d1b12190a025c025184a009c5fd835906de30c46218db3009500360138bfb00a60094612802b0cea0034618804f1cda2f62027c02700fd00360138bfb004a3094015800d0d061814484400d804e2fec14c8887053a01345f586db001a313c29c8c53149a302a006c053004a309401581ab0b0e00342fe8908801b2f640d78025184a0c8451283b9066619942f9840b041a2f3c02780470a32025406d800d177d013e1dd8129087501360648027804a309401381f303da07c45a58beb1816305c015804d06b20dbc6188c431cd62efc15e81bd0bf901360278bcf004a309401381ed17d612f40f98b4b0056302c0d8804d186201540b18b8100c217f4685888d00a2313c61d8539046501860128c250056092c4a9806080a30094612802703da2fac60581f3169600ac185404d804a309401381f3169600ac0f88c17181607b45f580510bfa17fc6858653111a39a46278c550b3214e462c8c53061201e40138c0b03e630ec031804d0482098a028c025184a009c0f98b4b0056302c1258288809f0094612802703e62d2c01581f1182e302c0f68beb038618e46c382bd177e05cc1ac84f6804f302c0288beb009e390c5a58025184a009c5e78101177e39ac618835900aa11141698049182d01460278e431696302c0808d61177d013e7218b4b004a30940138bcf006a302c45c8bbf009e19ec30282bc809f01440ac8e43169622e45df804f004e2f3c0128c25096a3a94621859f18aa12e448e835917d630c403a8e7680a3390c5a58025184a009c5e78c3b06d6018c0288c1703ba2fac6b08c3b1c86018c5a5802500da3092031cc3b1696043460540519c862d2c6918bd900a20094612836b004e2f3c01a807b0bfa339425c8048804f009c61d8025184a0df4627853918a60e44026c025184a0df4627853905b2314a017c063177d009e0138c430b3e31542a38c4f0b4a0412013c16d16960094612802707ee35dc61883590a8e313c0d883fd00e239dc0178beb177e1dac0264079804a30942a38c0b0e2e313a024c5a118a9009e0128c251c862d2c01380491876040c036c36b023e1ffa024c027177e00be03c809a804f390c5a58025184a01b43748e771816314c5f58027187639ac2a38c31189e0d6402a84e10e2e34fc1a340278dd2314c1c6809a804b00945a5802f1892009c06f8bfa804f302c013802f189200945a58049069a2f6401b8beb00d739d41834049805e31240128b4b005307e407f4025805e31240798bd9004a39b46184025804e00bc624802917d6289c02480f317b223dc5fd812b1b46310c0d78a29020e2efc03582c7001a2e0405080250cfa0fdc0b5819d07d23a22083c02917d600bc624802701e62f6447b8bfb1b46310c1b18c0b02d2040475e864281e7009c0178c491b46310c0148beb1cea305c0a980f3083e0ff414e8bfb03da2112079c027005e31240148beb1cea305c738807f853a2fea014c02f189200a46188e71019100a6013802f1892368c621836300aa00a40798bd900fe17f42fd8d0b1a7a37442708c5305d6302a079c08b17f6009c0178c491b46310c6918c17083612ec01482d704f63a82030cbd9058e2efa026c2c7170100be013804907d63154257806101e600bc5a5810717d600a47348d0b0d96013478d8c4f04f2314c0898d7b0211044e1b281098cf230c2026c10717d6018401383eb18aa00bc5a580291cd2342c36586370dae09ec1e683e5009a0de46214107804e0fac03082b109fa3a241f285b2805f03cc013804900ce00bc5f581eb011d00be0838c4301e6018401383eb18aa12bc089802707d6315413d8e69037600bc5c08de30212302a089cd0b0d961acc04d41079d06009a079cbfb004e03cc1f28e8901ff022c5f540f380c20ac427e802707d616ca030c02707d631542578c1701e62fac0d78e8900c20f341f281f503d2310c6058b4b17f60de40298ea70d8a1b2436786d118a603dc3538d871b2609fc5df8b811d620b1c1fe842e81e7305c013808b17f63a0c07981ef169600a460580ff004e041c5ec80511d7212240eb410782563cb4038816708c217ac1f08d95083103fe07980c903de2d2c1b2809a81e703cc5a5802707d6315402480ff07ca3c6c62785a9020b16f462c40ff98860de442040f3804e09d4064c08b17f501862688230804f009c60540339b2a2fea013c0271a1a2faa013c061177e009c6248bcf006612cc0648b4b01fe313c26480f30d96342c74b86a91702085c022821904d230ec1458c5281e72d2c624810501e630c2082c0370f2a2fea07fcb4b006e2fec6248033111a342c36580f30f2a30c2079c3650e9d032601b8bfb189203cc68586cb0f2a032461840f39d2e1aa470e8b8080c334345f5803717f62f3c0198061189e223468586cb004e) (ReplayFast.packedGroup 6 0x122086c3cb02ba04e45d6410986460e5a083c0e50505040e3b4852307161a2c37684a281cb0394070802081fb176c06440c581021d342be85d50189032619281711c1d03161928323080e17cc37c40b985ce068a04ec5d9061d026e1908325167a04c42ea83dd0d3a1192040c09d013603140b780fd010210a4064408181021a8c08487730b26054c05c40fd813603140b780810205031604d8109013a0c8419280c502e203f434286890d421a7c0838459003237bc3b9813108520f72083c109013a0c94191875f0ea210a4204859281fb0434083810906420e141c38523014a3b243a989cf0ea10316086810702120c8407e8685070a0e1c28d8523014a3b243a982f71c5e265204dc09b02221d9404d810900321de40b88ec9014a041c19083250189044608681070212026c191816f01021a4c1cb839501a214ac29887b5060233c4775410d8bc20422083c1090bc20e7404d839f0fa6041c04d87d30906109422c810d0ebd041e24184250212027419083250646043438d8def02620f7434d86a1020d04360b780c98afa032207ec3250c8d0326192832301f90276088809d01921f1c3ad809d01361f2c21b87c302261dc40b88f150e1e035408683a6822710dc19540c982221784064845f00323b743b140c981921c8a086c0810d25032606485e104aa1d12064c39d01920432088c1090e8a178421b8edd08be3c0c0b78723064a181c31389610e09042604e873a820f15f420341038c4e251204dc435013503c62e783910335026e04d845d1e5e02743e184590eb63c5438783ad020d026e22e809b0bc21f5a04dc321013603c42f08c45184e3b646928339189600fc1bc8b4c81e3042404d875f15b21e7c08182f70bc61c4c77580f10f5d04261ce8d6c813711742e987d7013604242e98483021b0ecc382410986422b1438d410786422b12082c3211e2e34ba081c5e11e05040621b847c81b70ffc2e6409d81b6027439140f98bf23502031c2ff0c4202ec0c780c300c503de19083251e4215ac1ed40db81b6040407b85dd0fb21c6c07c870481b7040438985dd01ee1f64241875f073a036a080c0f71e29032606a80c881ff0e7c61440fd81023a6a07cc3ad01b503de21b84350bae177419083231866309c147833881e7178c4ca40df88be116424040db86422adc51840c9864633ec0cd40c59cf20e1a05cc325064615f420640a181aa3bda04ec5d705ce05c419286070dee189c33585cd03320a84187409b873a120a04ac4611e11023603c88588117022c64683591929022e1b88365190902262ea81d0810b15842ba804d08a50206192860680ff066c313862b0d0e18442fa8387021e0d641cb407b8ae200da03cc3a9069501de59a86b880eb0b8c101406d85fe0642035c57d06a1009e432881f026a21d2005c00b004d01a600582c680c7002c18b4061801613c202fc00b0429017600581b480b7002c0f040598016072202ac00b037d014e00581a880a3002c0a3404f801603e2026c00b0189012e00580b88093002c046403d8016020201bc00b00ed00860058020806b146c4f8402f8a8e08b2005c7250016108425483d7005e0ac439c84ad0e9619b417f84cc8017053438c80350e721c9417281af00160c44335861d0959002e0058217095900d6392802f07ae1082019c51b130500be2ea8af4805b3bf4790402b875230f2014c1c51251009e22d808515b500962a985170aa900360068c49004a30940138357186200a42588645001a31240128c25004e0dc45a58357186200ac5f58c0b1bce0db4621802d082a2f6402e8bfb09f60f9a016c00d18920094612802706e22d2c1ab8ded186100ae0138025184a0034624836918760d5c6188371169601a438a8b81181600346248025184a009c1b88b4b06ae30c46f38c530962396401b821d0c6a2fec32984fb123235fc5df4027805a302c3688d870d9203dc0178c31004a30940138b4b00560034624824b177e3ac46bf8c5309f619cc5fd402f804a30940138b4b001a1014624402d804a30940068c49096235ec2818c310053003462484dd0065009e016802717f6019c0178db7179e302c0148c31001a31240128c250dc61b2c67284b918aa168c2cd8c171d663162017cc0b001a31240148c3109b6009c5fd8025184a07ac0f78beb182e00bc3718e29052900be0f58beb17b2017c0068c4909b60094612873d144a1b8c36586c919ca342c69e82a31d2e090c1a383b91702085c69a892b1cf500b60068c49005230c426d802717f600946128c43005a07ac0f78beb182e38f43718bcf0d961b241a78d3d055500b6621800d189200a461884db004a309419e834d046a2f3a014c033004f009c627800d1892009461284b1181600a46188e0118a607ec0068c49004a309425888fb0d920dfc1c78b808053022c5f58c0b007a0094612802f177e00b4014805b17020dfc61d402f804a30940068c490962016436280fc805b01a40458beb004e313c01e800d189200946128eb118a6373436480f704522e041bf895b1875009e0458beb007a003462484dd004a309425885010d9203dc1c18b81004e30c401481f51816305c6c9829d177e2f640888d38805300346248025184a022444581111876302c4778bbe804f0094612800d18921374258850107062e04364838f181500360138bfb01fe)) (q (ReplayFast.packedGroup 6 0x11c08a8197029606345e2859b0b5230e4609827d10c5065e0238115152a065a08ac0470356052c0c68bc50b4a166c2d480271872304c13e81af022a0c140b5803f02b906be2308cb9060a04520d5c047031a011c0a58197178a009c216886705662afc6a441a98936123c2c085770b5906360a58c3d031a2f420d2c1a50fd21fac3ee82e50fce0acc1d5858b0139069621981a5075e11a435c861b130220720d2c1a5076211a435c86bf0c3617e45188d4912de144444241a585ce0ebc101825b10b5068e0448892833b0224448403f985230dc1ab8365183a00fc5a2419782962f1c61a818d8762009a0abc1570fd9037606e8f3a80a307046554047808e063402882e70fbe28b40b6c6b70d7e1df42fc809c82871b9c0b681a280a301440238143031a0b9c5db81a3031f0acc3f3418d808e1fa20b6c77d0d6d050e0238143030e050c0b680471022203c19883ab08c60ed460e4187976e061a0c4c425030f1b9c35c8cb514be2be42b1851b08a61f820c2c80907420d2a0bbc43f1c9905ce29b854c82db23a40f3408b8116281a051c441014505ae6ca8eb119b1057e17083d2804302ec01040478c66011a0acc46901870c9c35b40478186011c0978433075e35242888826825f20cc0e886b9196a2be44798f21104e146c2b184531059030e4178047825e014417f815f01862aa40c5804702b2344408a415985fe34440ac415f825e05740af816a822b045442b416b83a2057435f85f90d7232d40b582e70b86171457085630a36114c594416b92de215a0afc05102b305ac17083af0406096c42e412f825e0bfc0af80c31552062c0238d1102b1057e097815d00a205640af807911a9057e1d4846302be0ed460e833100f2234a0aec461060a32e40a8815d00a504be02881d10d7232d417f82ed0b8a146c09780c30316011c117412f87520bb423084690d7232d479085c50a3634ac03c852b11aa0c141078ccd02a20574097416b9e421a940e84169856615ac269416381ba044a028c2ff08b610cc0368051031d056609088ce81e303c4126414d9cee0942010c0c30041051e35f82e1081d050628d850681f31ae435f88cb01f102264c08ce1011104ee1988386812f176c173809681a7034c08b413788d21a9469741358c361e42096ca9d130104ae2ee8ac8825325e431585f50cb9048e295822081571fbc02e80ab0bae04a441a82e7130a214c42289e914be2be42b1851b0bba114c28888690a9a0acc09141298bae2614429812110be01044118a3107be186431182b10de61bc44228de90ac617342bc85dd0a2216ba031c1a502a2059c11d812b0319010622c8062803b010400e40038082000a08bc0410d3103ce02086c281a701042f640ab815621c402e87ef0172208c1798301141a21a4069850f1069034e22f8ee501e6034a055c87100ba1fbc42f80ab1046043c41a830301e62674429410f85e6143a069c8531dc221ea055c0191d923ba441a80a5026214c4069865d02420e8c34986970bea195c343862f0df60e240cb85d11dde16fc2de82a1198621a203bc259041606ca03ac19b1d8e043a02ec87f00ee045c3f780ab10e20b9c2ed811510be0ea40e886bf0bf2017403a885280bb017443482b30139049629785cb09ca0e5202ec20f05fe0c140bc81cd118a29cc025825307f603b4075805d13b9048e2958a4480eb097403a405d88860172055c0770fde21c441185db0156214c091885f03a21ae435f88a30bf20bec6a088cb10d1048e173825b04060ec443b41098a22346a03bc0770bbe042404941218cba1a5477c40778242045c3f781230baa3cf40e8807710a504863f7812110bd048e0a788228243175403c411790fe1fbc41a85d50c6504562ed84ab12dd04462ef8f0a82130aec45f41058742040e69880dd0a6232f207ec5e11e1503c609680f081ef0b8c77c8257195100d623680351a4d03c6038816681c30e842988b38819334bc3528a2c818b171428d8a1a812b05c404a40b98bc6251a037c301041e284c037409f99621bcc078409599621bcc1528660810309bc1608cfc80df1adc51640698c321adc3728897133211a202cc5df139d010602082f3008202040348623030a01641928f3f0d7211a40b786130dde2662034c04102de0c9421d40598baa0202020c041010101460c4814100b201a4028806f0129017e4e984688083010438d405988c20f0c22d8177034232e41578049059e027a020c5d500b20104395852302090106020805f0e0a2c443a2842d0e7d017e21285d5064a0ea423486b70c8e28ac505854b0bbe352439d4041818a1c6c04085d50e8e010406487228083010438285d500be1cec23a80d1075e119435b86770211017e19283231c1e182c05c8a11140a0a8420a89c68083010402f872b01370bfc782405f8baa1efa020c5d5008204c408b874508b604ec0a0873b01fa1c8c23080e5034204441574059874a1cfa020c131064a01040b88647022a1b94251874516221caa020c32100822cf405280c1017a017a020c32100b2029402080c100bf02dc02f810280b31a4422d80590eee0e8404d405988b610f409885d5060611d41968aaf01a2038402c80f70f66044e29883a11de903de07b81130f4e298c34d411786420c942388466822b0c947288112810302043a6411386420c941ee4111816e) (ReplayFast.packedGroup 6 0x5f408c403585f23bac07482cd07aa10f46f7817d1a2e01c408e811e800b2314025400387aa03a418289cf19a20d9c676803f00e214d404140018baa0e8409b80030002001423188390a22034c21283b50069000e0018001000a04dc426814f145a1ae430d87e31302205a02bc1c7040d00060018461059a0002001c00300ae20bc2ec800300ae20bc03780050fbe261441440a3828e28b2037c00300ae000403780c9105101be41783a1042e0b9c07d871f046e045c59c86c708d2137c35c8cb50b8617142ab85210a3a03cc328826080af17540008003022220a42918d2f0dda1a2c2ef8947102602cc46840038baa01bc0018005074211a406180a2800701bc1d0800108d21adc35f85f900060c7c051400388d234ac2f786250d6e32c40cc8057016205fc35f85f90d721a1c10b88b50a360c7c02b80fb0e6e055400140b18d6e32c40cc86b9196a186c26f80c3103a1cdc0aa80b080df000418085df19be01bc0648301102e0bcc104806881b314d457640b582ae052c5b740318de632c40cc84bf02a62902014c1df04a1000e06c88d1070a00c400180b48043291428d84a0802b083c01480150602192466f82f9116a008429d824480530304014411d8a860942034c2f300d100e608e811f007203320a6c813105a3b844194141915e02cc112413f85e2148c45780b30c32187c40686610c9609da09ac6271a6104be2888025804a155200ac2f9018200545828b3c824f040c41440018baa0e84000402589320092023c3b70c8d0006000834b1676011c2ef8cb51a5e20ac4e784851149011e23486b71962177c2f781990af2054c0238425083e36541538bfc808f177c62284331dde011a08bc5d90bdd04362ed894a820f109c23340ef800a02aa014ccd1041e0c0416282f70051034e2ed8d48818f176c4eb40b7857207040a0403585ce00d2000c3a10baa00041a580b702b220aa05bc34b10b102c66f48557014f225c56b80b1014e147429080d2816b182405a40a3826e2132000c0a30bb6028c00080e1026e2122000c0a3016e0004588804901c221740b48856816f0fdc07088190e5e05bc59c85ef145a14b429786b70d72191c30d8cb50ab2329457c8a5f024e14841e880b6817f146c09740bd8562024a05dc2570d7502de0ba81168147216429885d51a550126230810d014602f405b80e500920682051c461021a028c083804901ca0222051c2fd027e062a044ccb90596028c1574005800200140448f0a805f02fc01782c4800b000405d8089000a12142ea80c6817702244e78000812732d4049403b8382112c01d81ff00ce078c05d8084807700ec31e8a8e818f1fec23987f681273c3c09a404d9a1a1eac11640218d5e083c0f481d91a2224a4010817b009902362988398807f083c17b8d6b06ce14ec0f4822c805f146c6744029803e08aa002c00101123c2c00284330112000404982b7057600fa002c0010112024c00082bb056e022417b84630122031c28685090b2a00a418c800501ea0b2c2b7802f050900a617b817908c20c0c014808d0839031e15d8091056e031c0d483c3076a16042a984f3152e107c2308add0509031e1da8024811b39b420c40898bbe0002042c1c11346331a012c553004a14da023c85d06f6215a01fc83d108634641bd402b90ba10b442d4029879209c41088036800b00146c184128047376c2d2858d09de03bc20f40018baa000200bc5270922123c01481728003000400b8023008e1fcc17982fb145a1adc35c86f30c3632d477c88970b8a335440440018056008c0008085002e0bec023803f01121fcc4518a7c807f10cc1078461060a32e40ae80c7078d00060428023002e000440880470fe60bec45186b908ce10b44074001802e0ea40118085008e118c00083b5033a063423586b7007e30d42d4882f0efa304a01fc3b5039a1584025820f060a277412983fb02d60f1c2a2803e810b021400b8184810b005c046400f841e0bec724822d078e1534007814c802f005c04280230ac207340258b2f00f3154c2a885090099005e01180790312068c0428023041e01e4023801700aa15140c38d1b0aea0f0c17d87ab050e0fc4704822b027a05dc0078160818f0bec0cb4017839a1584025820f05f63924028822d078e003c0e58251018e020c1fa80170b0224320d1c047004602140e685610096083c03c8461060a057465c8cd903962a3c1e385490a8a013427d83a11981021604280790312008a042c0790046068c2c080850349068e03c8023034a068c084c2b90211069603c8463176e0ed41d08c34810b02140d1c0e10ff500ae23183b50055065e3d58e3880f301e40e886b90c3628c2097c56308a501e602381d10d7232d4319802300f2297c57c85630a36114c44040798046158402381d10d7232d403c820f060a07340258253099e0f1a03cc079103104561d083968047008c3f483a100461f9c0a3846880470ea408a8047004604bc044c6330112220a097c4330c6611a435c861b146235242888880822b008c08a8633025d0276465809c831b10b40d141158c6620ba011c3a9022a10cc023818d078611840cb8305197205ac20c8463076a067401188f4831b04541e1843308c2065c1828cb902d6106402a8463076a30f42c6818d0a9d065e02381a4822b0ea423183b5022906362958b38822b)))) (q (q (ReplayFast.packedGroup 6 0x19dc34583b712d2146c00e852b19b2094c50d88b90a9900761ca8ae90ba20cfc0558579086a106200bc00f00221fa400e82df05fe005a00ec00f02e200443f483a301aa2584313862b0c0e17d41db8397067e21b403f83a70061005e287881c802320fc1d985dd00da3c4c40e8edf105e1444110804b007a218c00882b11b1610dc21a808110dd004613380990abe21c4008886e801f083c2ee8021005e007400b85d7104e010418287e10076073417d88c5009601e40078991012201342a38d010116210201dcd0907be205200bc5dd041e175c02382b3002e00ec182804f1436014429587e71036173c5668a30809f0b9c28d85250b8a013c37787e7103617dc518403b856214441078d7500a20704663844b0daa2a6200bc2b10a22177410782ff0082005c6ba8051038200ec292809500f5011e2eb82e7061e2914335852b196a133c50d401d8042177417385d7003a28d44f480ab14be117421a8563008e19a466d82b1051a2102023c171008e1eb200ec5d705ce177410b8063073a030c38089e914be2be42b1851b0a3a114c00e87e6806302940558ccd08ba10d402a84188043083c1d98edf1e26175c0108813006220b401988268063175c4b288270246173a010c5d71e260ecc03180210562205468482fb01261bdc31387568043175c17385dd00420c3c1f98a450cd2056c295882300f210d42bf8030807b083c17d8cc7007a2412019c03313660142036c50d0a4e1552033c00b000e019c42c80890fd21774059882f08be0e8c32e86930c361a1c4c0881d08b201b476e80a510da04ec43740b382521fa2044c3b3016620bc22f8088816721642988313073e21b2044c5dd1dba21b4073886f073e1f6a033c00b000e019c044883b01120cd43f040898bba144404480b310561f942eb80c5103202b451889830c32146c3798f270a99031642d845f0a22177422c82ff002e01b476e8dab07822172059c3350bae3be437b86ff196a17e404240898bba065407987e50bae03d4237408585ce17142e1830f0a36158c229818e80cf002c03385dd0766175c61e839f108100862eb82e700421ff2033c3b300c704ac110851b0a56175c3ea8af880672964019851b091900ce0e08cc7010a274431e4007801602240338007109a1fa42ee896d0d0a1a3c658862312c2260441780631039001e03385dd01661f8c17385d710720e8c061882900c602bc40b8033000d018e182845f08b23bb403140c392c203543138ef5196a14ac06240b380ce227c17185dd04ba1f8429185d70a222be41ad86f10bf217341878579056216d421a857d0155001e2ee812b000e286a04ac50903b603641008b011aa1019e76f83b300ce213441781710a461774061881d115e02cc56c861f0c462034345809481870ecc22c8f3510da030c438834101fd019e03380de8187030c1a440f79dbe22b441440e7980a34942aa40df8766175c2ee8c3d073e213a033cedf00ce175c56c811d102502f642289b91085026613382ac812b158c1c5843b065e0f3c16a8437191d019e76f83b308b2175c69786e519621bcc03385dd1e6a30f468289f91865019e07388e5023e209c03384be80c30bf4496813900c20642044c089012a216442489d50fc9025604a884d133a1fa204ac0f7066a1f8a044c00b076602242ee80df012a216442481491031025604483b30bba037c22f8101012a2134428884f102e0b9c2eb8a8b066230f44258c27153e0cdc3358bb0812b022478a84350766177406f845f020203dc437881d10e20ee40b789db115d02261d985dd0112216442485230bae0e040978b2c8113022442680f3105102262ee82f10a46082c07b882f02e2022440e88af0166050409f8619101a218c65886f30ac620fc0cd8511057209044fa40898bba1164776887110da0e7c0fe4081915a21c2005c00b01020444005808100b2218441b853101120c4a040c00b0102215429187cd104a02cc457861f0d160e24044c39f10f102060058081106e02243e4886a8113020441b885510c2082c005814f104a05bc09f408190aa218400580811dde21aa040c17104ce0ba409a407792f2297403b400b90e602f4044820f010220dc0bc8305001621ac0e682fb048e23143f8804b08ed002e0408837060a175c173820f0566057c26a856b148a19a42b1887d0a561bcc23b82531dce1fc407580ed10fe0f7c00588248103175c17382170e9227a457c8a5f0a36147400e886b048e39243f880a501820204412401d8bae0b9c11b82b302be136433481d519620254127819b013215ec0d6801c811302f411b887310aa04dc0a3886b048e1fc42eb8d2f01121b920a3c5d71a5e32fc0af413790aa21cc41b811d85c6175c66b40bd90e62184173811d01ee21542eb813710d60bec12387f1014e02f441240a78092029a09bc5d714d6057a07bc5d701ed04764398861106e03ce2eb847281131bcc04440bd8a623be452280bd0ded0396425898910a100f610781d9049205ec01e40c3844613cc6ca8250815f030c05780ad102d030e3ee80b30fc502261968ee710fe3b7c42f400985fa170400481e300c203940c8843d011102c617782f505920a440db81310302187c3258226814f0bfc06080a68107020c1ca40a79552202c0c5843d0272039401f4083868a0d0c1de80a680df274c0e8403f8342) (q (ReplayFast.packedGroup 6 0x214a012c11d10a5007e41984271069006e51a8870801b34bc414400984e6283400c40058baa09cc00c8009001a0014000817905f6083c2ba8305003603ac0768025003e08ac014819300b500a66b3814507de01140a884471265009607680eb004a064c0f1402585f6083c0218f590049006e00d82b90099006e00085750035009617d820f060a05e400d80eb01da014c0e9826b00fa299a00dc20f060a067c020802b1181003600682b9001209cc00c8305009603a4400804f0076017c1ce8213100203a401c400d800209cc00c800d01d20144055400d80122004027800104e600642ba830500360a5c00681a7088e10f402a810907da009419d400d84e6006400d80d90a2200242ba8297009620040008305164600ac00680cd049a094c038852b0a66059c09e829314a207ac01b811b078a0e742bc8046803700240258801009e09cc00c8575060a00ec161802f006100362ba82c3052205f435a8204801309cc00c804b000a03a4000830508c600a422a824d0a5614d400d800d0572076402e8579126200f4136800900ae013a02ec511087216ca02bc10710422b64428404788d200f635b86f30b9500ee0f28a8100be32cc23d402984e6006402580e900020c1416882c3001a0ae428880d900360a44014819f001205f40ec8204805309cc00c804b001a0ae407480d900360b4416182910a2200ec023400d84e600640258a0d01d20004182823708c6015c0cf82cd07de10f4030802900ca01c4039801b023e09441ce85430a8214ac21c8339007a022c006405784e60064000804b000a013c1948463093900c6000827300320c1401885b300ab109419440518742017a027c00100410136107804080970e84024c00100be02aa023c0cf07a9006e2b985710036012c22a400d987e30ac5fa800d18810106182897d033d00f659c8a948077021c02b4031804a073c168826d1262094a017c2d1058613040e74005860a05e410781cd05f6001423b40298a6a00a2015c2d101e100860108822804b124c49e401d946a20ca00cceef004a176c00e8a350031009e213842b10e900660088025003a006401388330aea00ac215883080570b9c373831b0d72095c65a8827105202dc57c402785ce041c21386b9063632d412b8af914be209c05f8828804b175400c8011105e007406e842b10d9008e4a2882e80432b64429401d9dde00640088001003a20d42ed8162803b0414450401990ae3bbc00c85db10b1006600888591056007440c80190002217c0348cb10de6036c0cc401d8022216400c88010055006617381431055004600c80110f92215a008c0190022216200cc01d003235c441e401d8032004443140198022006400e87c90baa207440084630092125405387bf1099007600885d50f9204843f440198baa00443e485311df21bdc37d86fd0bea1a3400088710742119479f83f907290046070885701c20044000801d103220042ec8019014e1efc424401d80021764009885e80332174213885e802f3b9c2be86f7022e186c0858cfc80273b9c3798068802300443f2801305ce176c35b86bf0de617e40c1831101de2c9a009c7e50bb60742008c0110562006400e810d018e158c2128013002d007612d8e308033176c0778ee70afa1bdc37f8b13196a17e412d80850fc1005e2ed87e3107225bc28886690b661bcc099401385620b9c2ed84630176095c10586690de6060c5a8805d0af20a7c14d85b30b6219840118a5a80230b9c2ed8463061e19a4379818300020172007c0cd02310036257825e80172a9469740078016001c00780fd0026003400b80111056204c3ef80d705e60232008c019003a04b40088102803b043c40c401982e21f9432c819b0c5a14c4315862f087615e42be85f5076e02ac1cd845d086a3c7a00bc00d002603d417b85e308b23b2405289950dea3bb416582bb0042005c413400d8026178c1d98f131e061bd421b84350b56165c7778553001a14ac00c8025003a15f441a40258afa217a00ecd310626189c1cf861b004e1e3a00cc57d1045005e1d1896101aa18ac03a85f5009a19741cb8bb306b2216a007c0070016003c50680b9002e032c0578019102e1f8c01784231095006600780b9002e02bc50680cb0bc60074457861f0d1600944b68018804b22bc311861f0d160bbc057850f0de205bc3f385231dc2171c21d87ed0ac60e2c1db8457086e3c7200ec0af0fba206c008896d163e1a142b58cb11042258422b8437125e204a00bc00f0172178c7818eeb05ea121421b84351dbe007400b814c803b205c425885101ee214a00bc171102a22bc31180bc801f007400b80cb015e003c0178025103220ac291845f0f92203477288570ad62172017c8171052117c3e48ee502960392012c01904b22dd200cc7df08be1f2477280b4801f178c0078819021e1f92007c0af001e205c09687e2801f05c410580770fba0bcc2918897101a04fc00786190ac61f9c15d866104ca02c200bc01d0bc6116400c8eed0156005c0108025133a20aa012c07710b6056c1d68341014100860b280f50cb234dc5d5401d8bc60ecc78186f50b560092007c2ef0416003c3f040179092049c1d187e280230e8c3ee400f84b20502003c00b000e019c107800f00221fa42ee8017105e117c0208305103a05bc05689810746186430f86470de6) (ReplayFast.packedGroup 4 0x964268ad91039007e51686b70de63be435f85f90d720bb442c809d1031006e0a78011000220cc00f8372801f0044000800f10be086c43d400f8022003c01383a1005a3ccc428400f8002026c060880b026210f401f80d10036044c42e40038f9a000c409811108fe20a2001c003000200d41ea80e907de2c8c00780651ae2023a005c001004a34bc37286f300163b9c018400b8002009469786f10bf21bb434586e50cb619dc379852301f60e84799800b10ee23441c282b304ce00bc09280a906aa0aa43078114804b214c012884c8033334c58b401180320044416403385ce11e2018c00110e100be170830c803309cc00c402b81f228b2004c2e502be0024334402584ce0acc49c40239dce329c0af401b884e038a004c16d013e11a2002c5d5002e00941398019000a00240008023100222d428d802b003619b417385c50efa1b92015c001106a20bc00f806a804700941398019000a083c0008009003a006c51a80230066208a011ca351089007600088350026204a00bc5d5000a09cc00c8025141a03bc00b8801003a109c08386b7196201ac0114017804a09cc00c800501de0bec506802b146a1f7c4098017012d00ae011881d1146189a012c5d504e600645068005004a28d4006caa5001900960008835004a21c2014c0010192))) (q (q (ReplayFast.packedGroup 3 0xa006c00308e6000c000885f001705c41d084690bde1adc3238cb108060662001c00d0006002a006c00b0022003c000883500362c440064011803a003e00780510051003e02c800b8016001441680a3105d002e0088005001e0b3421e880b00160324425400b8022003c166843d10160f540a9800a801f007c018800f00323b9a00fc00100a2038442f400f80222c440074011802220bc4098005005620b2008c00500220094431881b003e2b64425401f88ee14ac00f4025804e009401580010046208a013c4770a56007c39b8031103a0e8451680690d723cfc33b861b196a0efc041401f87422ce2008c01f0021) (ReplayFast.packedGroup 2 0x1fac1d280d30a221f82002c0050baa05a43f6400b8fd200142ea80228013175451a4005802e1f9a001c00500060004005800910be003400a8028801b008446b88228013058c0014005800a000c51a8030800b0014000800f001a002c01480030002002441188b50a3600ca004c0090005003e434800b8016)) (q (ReplayFast.packedGroup 1 0x4a002c00101561754002806f0fb9001600283a9000a03ec2ea8048800b1754001800500021fba002c0050012053c3ef40058fd2002c3f780050866) (ReplayFast.packedGroup 0 0x385d50006000405580050baa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24829 : (runProg 6 (evenMask 217) (s24829,get4 s24829 0) p24829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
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
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h27 h38 h39 h62 h63 h76 h80 h88 h91 h100 h102 h103 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s24829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4794 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1038 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2204,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2204,Z2204⟩,Z3355⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z5057 u20 20),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1330,Z6442,Z1330,Z1330⟩,⟨(R Z2485 u80 80),Z7733,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3649⟩,⟨⟨Z359,(R Z5984 u88 88),Z359,Z359⟩,⟨(R u93 Z1581 93),Z6610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z6122 u88 88),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u38 Z1940 38),(R (R Z6944 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u124 Z3033 124),(R Z4259 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4914 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R (R Z6336 u16 16) u80 80),Z1111,Z1111⟩,⟨Z2240,(R (R Z7447 u16 16) u80 80),Z2240,Z2240⟩,Z3456⟩,⟨⟨(R u65 Z233 65),Z5262,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1370 27),(R Z6482 u88 88),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u113 Z2515 113),Z7831,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6018,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u62 (R u38 Z2751 38) 62),(R (R Z4054 u12 12) u76 76)⟩,⟨⟨(R Z772 u80 80),Z6158,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u39 (R u38 Z2032 38) 39),Z7004,(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,(R u124 Z3093 124),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4942 u12 12) u20 20) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6366,Z1158,Z1158⟩,⟨(R u109 Z2315 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3501⟩,⟨⟨Z287,Z5418,Z287,Z287⟩,⟨(R u93 Z1485 93),Z6538,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2550 113),Z3765⟩,⟨⟨Z503,(R Z6054 u88 88),Z503,Z503⟩,⟨(R u39 Z1770 39),(R (R Z6783 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u120 Z2872 120),(R (R (R Z4084 u12 12) u76 76) u100 100)⟩,⟨⟨Z920,Z6216,Z920,Z920⟩,⟨Z2107,(R (R Z7081 u16 16) u80 80),Z2107,Z2107⟩,(R u62 (R Z3180 u61 61) 62),(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4974 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6408,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2421 109),Z7538,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩,⟨⟨Z328,(R Z5611 u100 100),Z328,Z328⟩,⟨(R u29 Z1501 29),Z6574,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2587 49),Z3866⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z6086,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1826,Z6882,Z1826,Z1826⟩,Z2942,(R Z4152 u100 100)⟩,⟨⟨(R Z983 u91 91),Z6268,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z2171,(R (R Z7401 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3309 124),(R (R (R Z4735 u12 12) u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4815,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z6316 u16 16) u80 80),Z1042,Z1042⟩,⟨(R Z2211 u47 47),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3372⟩,⟨⟨(R Z188 u76 76),(R Z5083 u20 20),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1348,(R Z6456 u88 88),Z1348,Z1348⟩,⟨(R u49 Z2496 49),Z7747,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3674⟩,⟨⟨Z366,Z5994,Z366,Z366⟩,⟨Z1624,Z6618,Z1624,Z1624⟩,(R u124 (R u120 Z2659 120) 124),(R Z3986 u20 20)⟩,⟨⟨Z714,Z6134,Z714,Z714⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u46 46),Z6954,(R (R u38 (R Z1948 u37 37) 38) u46 46),(R (R u38 (R Z1948 u37 37) 38) u46 46)⟩,(R u124 Z3081 124),(R (R Z4274 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4922 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R (R Z6344 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2244,(R (R Z7453 u16 16) u80 80),Z2244,Z2244⟩,Z3463⟩,⟨⟨(R u38 Z257 38),(R (R Z5317 u20 20) u100 100),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨(R (R u27 Z1381 27) u31 31),Z6498,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,(R u113 Z2521 113),Z3733⟩,⟨⟨Z429,Z6030,Z429,Z429⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6666,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6180,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z2039 39),Z7030,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3097 124),Z4378⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4952 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z6378,Z1192,Z1192⟩,⟨(R u109 Z2320 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3527⟩,⟨⟨(R Z296 u102 102),Z5436,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1489 93),Z6546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2554 113),Z3793⟩,⟨⟨(R Z507 u76 76),Z6064,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6787 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u120 Z2880 120),(R (R Z4101 u12 12) u76 76)⟩,⟨⟨Z924,(R (R Z6236 u16 16) u80 80),Z924,Z924⟩,⟨(R u109 Z2121 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 Z3216 63),Z4528⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4985 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z6416,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z7611,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,Z3614⟩,⟨⟨Z334,Z5958,Z334,Z334⟩,⟨(R u29 Z1505 29),Z6582,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2602 113),Z3875⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z6094,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,(R u62 Z2964 62),Z4195⟩,⟨⟨Z1017,Z6278,Z1017,Z1017⟩,⟨Z2180,(R (R Z7406 u16 16) u80 80),Z2180,Z2180⟩,Z3319,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2220,(R (R Z7435 u16 16) u80 80),Z2220,Z2220⟩,Z3395⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z5138 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1356,(R Z6464 u88 88),Z1356,Z1356⟩,⟨(R u113 Z2507 113),Z7775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨Z380,Z6002,Z380,Z380⟩,⟨(R (R Z1630 u16 16) u31 31),Z6630,(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,(R u124 (R u120 Z2672 120) 124),Z4008⟩,⟨⟨(R Z721 u80 80),Z6142,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1987 39),Z6966,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3085 124),Z4314⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4927 u12 12) u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z6350,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2269,(R (R Z7459 u16 16) u80 80),Z2269,Z2269⟩,Z3488⟩,⟨⟨(R u38 Z265 38),(R (R Z5330 u20 20) u100 100),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1413,Z6508,Z1413,Z1413⟩,(R u49 Z2525 49),Z3739⟩,⟨⟨Z459,Z6038,Z459,Z459⟩,⟨(R u38 Z1723 38),Z6680,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z4068 u12 12) u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6194,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2048,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2048,Z2048⟩,(R u124 Z3101 124),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4959 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z6386,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2325 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3546⟩,⟨⟨Z300,(R Z5511 u100 100),Z300,Z300⟩,⟨(R u93 Z1493 93),Z6554,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨(R Z511 u76 76),Z6072,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1817 u103 103),Z6817,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R Z2890 u88 88) 120),Z4123⟩,⟨⟨Z933,(R Z6246 u88 88),Z933,Z933⟩,⟨Z2146,(R (R Z7201 u16 16) u80 80),Z2146,Z2146⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5006 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u91 91),Z6424,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2469,(R Z7651 u88 88),Z2469,Z2469⟩,Z3619⟩,⟨⟨(R Z348 u103 103),Z5968,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6590,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2612 113),Z3879⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6106,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1834,(R (R Z6932 u16 16) u80 80),Z1834,Z1834⟩,(R u124 Z2976 124),Z4211⟩,⟨⟨Z1024,(R (R Z6294 u16 16) u80 80),Z1024,Z1024⟩,⟨Z2186,(R (R Z7413 u16 16) u80 80),Z2186,Z2186⟩,Z3331,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4907 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,(R (R Z6328 u16 16) u80 80),Z1096,Z1096⟩,⟨Z2236,(R (R Z7443 u16 16) u80 80),Z2236,Z2236⟩,Z3451⟩,⟨⟨(R u1 Z206 1),(R (R Z5198 u20 20) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z1362 27),(R Z6474 u88 88),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u113 Z2511 113),Z7802,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3704⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6010,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6640,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2719 113),(R (R Z4050 u12 12) u76 76)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z6150,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6994,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,(R u124 Z3089 124),Z4326⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,Z6358,Z1149,Z1149⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z7465 u16 16) u80 80),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3495⟩,⟨⟨Z276,(R Z5368 u20 20),Z276,Z276⟩,⟨(R u124 Z1454 124),Z6524,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u49 Z2530 49),Z3759⟩,⟨⟨Z491,Z6046,Z491,Z491⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6716 u16 16) u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u120 Z2867 120),(R (R Z4078 u12 12) u76 76)⟩,⟨⟨(R Z904 u20 20),Z6202,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u45 Z2084 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4429 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4968 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1204,Z6398,Z1204,Z1204⟩,⟨(R u109 Z2359 109),(R (R Z7488 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3566⟩,⟨⟨(R u39 Z315 39),(R Z5545 u100 100),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1497 93),Z6564,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2577 49),Z3830⟩,⟨⟨(R u27 Z528 27),Z6080,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1822,Z6862,Z1822,Z1822⟩,(R u49 Z2907 49),Z4146⟩,⟨⟨Z968,Z6258,Z968,Z968⟩,⟨Z2156,(R (R Z7305 u16 16) u80 80),Z2156,Z2156⟩,(R u63 Z3274 63),Z4656⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5016 u12 12) u76 76) u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1321,Z6432,Z1321,Z1321⟩,⟨Z2478,Z7688,Z2478,Z2478⟩,Z3639⟩,⟨⟨(R Z352 u103 103),Z5976,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1529 93),Z6602,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2616 113),Z3883⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6114,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1838,(R (R Z6937 u16 16) u80 80),Z1838,Z1838⟩,Z2999,Z4231⟩,⟨⟨Z1031,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1031,Z1031⟩,⟨Z2191,(R (R Z7419 u16 16) u80 80),Z2191,Z2191⟩,Z3339,(R Z4774 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1039,(R (R Z6312 u16 16) u80 80),Z1039,Z1039⟩,⟨Z2205,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2205,Z2205⟩,Z3357⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z5062,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1335,Z6444,Z1335,Z1335⟩,⟨(R Z2486 u80 80),Z7735,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3651⟩,⟨⟨Z360,Z5988,Z360,Z360⟩,⟨(R u93 Z1582 93),Z6612,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6128,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u38 Z1943 38),(R (R Z6945 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R (R Z3051 u91 91) u127 127),(R Z4260 u20 20)⟩⟩,⟨⟨⟨Z35,(R (R Z4915 u12 12) u76 76),Z35,Z35⟩,⟨Z1114,(R (R Z6340 u16 16) u80 80),Z1114,Z1114⟩,⟨Z2241,(R (R Z7448 u16 16) u80 80),Z2241,Z2241⟩,Z3458⟩,⟨⟨Z244,Z5263,Z244,Z244⟩,⟨(R u27 Z1374 27),(R Z6484 u88 88),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u113 Z2516 113),Z7847,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3718⟩,⟨⟨Z406,Z6020,Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 (R u38 Z2754 38) 62),(R (R Z4055 u12 12) u76 76)⟩,⟨⟨(R Z773 u80 80),Z6162,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 (R u38 Z2034 38) 39),Z7008,(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,(R u124 Z3094 124),Z4342⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,Z6368,Z1160,Z1160⟩,⟨(R u109 Z2316 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3505⟩,⟨⟨Z290,(R Z5421 u100 100),Z290,Z290⟩,⟨(R u93 Z1486 93),Z6540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2551 113),Z3767⟩,⟨⟨Z504,(R Z6056 u88 88),Z504,Z504⟩,⟨(R u39 Z1782 39),(R (R Z6784 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u120 Z2874 120),(R (R Z4094 u12 12) u76 76)⟩,⟨⟨Z921,Z6224,Z921,Z921⟩,⟨(R u109 Z2110 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R Z4515 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4980 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1226 u20 20) u56 56),Z6410,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2435,Z7551,Z2435,Z2435⟩,Z3591⟩,⟨⟨Z329,(R Z5612 u100 100),Z329,Z329⟩,⟨(R u29 Z1502 29),Z6576,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2588 49),Z3868⟩,⟨⟨(R Z560 u76 76),Z6088,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1827,(R (R Z6886 u16 16) u80 80),Z1827,Z1827⟩,Z2946,Z4163⟩,⟨⟨Z985,Z6270,Z985,Z985⟩,⟨Z2176,(R (R Z7402 u16 16) u80 80),Z2176,Z2176⟩,(R u120 Z3310 120),(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4816 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R (R Z6317 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2212 u47 47),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3373⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z5089,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1353,(R Z6458 u88 88),Z1353,Z1353⟩,⟨(R u49 Z2497 49),Z7753,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3675⟩,⟨⟨Z369,Z5996,Z369,Z369⟩,⟨(R (R Z1627 u16 16) u31 31),Z6620,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,(R u120 Z2661 120),Z3994⟩,⟨⟨(R Z718 u80 80),Z6136,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u38 (R Z1949 u37 37) 38) u46 46),Z6961,(R (R u38 (R Z1949 u37 37) 38) u46 46),(R (R u38 (R Z1949 u37 37) 38) u46 46)⟩,(R u124 Z3082 124),(R (R Z4276 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4923 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R (R Z6345 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2247,(R (R Z7454 u16 16) u80 80),Z2247,Z2247⟩,Z3464⟩,⟨⟨Z261,(R Z5321 u20 20),Z261,Z261⟩,⟨(R (R u27 Z1382 27) u31 31),Z6500,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,Z2522,Z3735⟩,⟨⟨(R u65 Z434 65),Z6032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2787,(R (R Z4063 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6184,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z2041 38),(R (R Z7053 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u124 Z3098 124),Z4380⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4953 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z6380,Z1193,Z1193⟩,⟨(R u109 Z2321 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3531⟩,⟨⟨(R Z297 u102 102),Z5459,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1490 93),Z6548,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2555 113),Z3794⟩,⟨⟨(R Z508 u76 76),Z6066,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6791 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u120 Z2883 120),(R (R Z4102 u12 12) u76 76)⟩,⟨⟨Z926,Z6238,Z926,Z926⟩,⟨(R u109 Z2122 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R (R Z3232 u47 47) u61 61) 63),Z4531⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4986 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z6418,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2460 u16 16) u47 47),Z7617,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3615⟩,⟨⟨Z340,Z5960,Z340,Z340⟩,⟨(R u29 Z1506 29),Z6584,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2603 113),Z3876⟩,⟨⟨(R Z564 u91 91),Z6096,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1831,Z6894,Z1831,Z1831⟩,(R u62 Z2965 62),Z4196⟩,⟨⟨Z1018,Z6280,Z1018,Z1018⟩,⟨Z2182,(R (R Z7409 u16 16) u80 80),Z2182,Z2182⟩,Z3320,(R (R (R Z4741 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4904 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2223,(R (R Z7436 u16 16) u80 80),Z2223,Z2223⟩,Z3410⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z5141,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1357,(R Z6468 u88 88),Z1357,Z1357⟩,⟨(R u113 Z2508 113),Z7781,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨Z383,Z6004,Z383,Z383⟩,⟨(R (R Z1653 u80 80) u88 88),Z6632,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2682 49),(R Z4011 u100 100)⟩,⟨⟨Z722,Z6144,Z722,Z722⟩,⟨(R u39 Z1996 39),Z6982,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3086 124),Z4315⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4930 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,Z6352,Z1146,Z1146⟩,⟨(R u124 Z2271 124),(R (R Z7460 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3489⟩,⟨⟨(R u38 Z267 38),(R (R Z5342 u20 20) u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u27 Z1414 27),Z6512,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u49 Z2526 49),Z3741⟩,⟨⟨Z465,Z6040,Z465,Z465⟩,⟨(R u38 Z1729 38),Z6692,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u120 Z2817 120),(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6196,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u120 Z2076 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z3102 124),Z4395⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4960 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z6388,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2326 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3547⟩,⟨⟨Z308,(R Z5532 u100 100),Z308,Z308⟩,⟨(R u93 Z1494 93),Z6556,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2574,Z3800⟩,⟨⟨Z512,Z6074,Z512,Z512⟩,⟨Z1819,(R Z6828 u88 88),Z1819,Z1819⟩,(R u120 (R Z2891 u88 88) 120),Z4131⟩,⟨⟨Z934,Z6252,Z934,Z934⟩,⟨Z2150,Z7277,Z2150,Z2150⟩,Z3264,(R Z4567 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5007 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z6426,Z1307,Z1307⟩,⟨Z2472,(R Z7659 u88 88),Z2472,Z2472⟩,Z3620⟩,⟨⟨(R Z349 u103 103),(R (R Z5970 u16 16) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6592,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2613 113),Z3880⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6108,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1835,(R (R Z6933 u16 16) u80 80),Z1835,Z1835⟩,(R u124 Z2987 124),(R Z4215 u100 100)⟩,⟨⟨Z1025,(R (R Z6296 u16 16) u80 80),Z1025,Z1025⟩,⟨Z2187,(R (R Z7414 u16 16) u80 80),Z2187,Z2187⟩,Z3333,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4908 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R (R Z6330 u16 16) u80 80),Z1106,Z1106⟩,⟨Z2237,(R (R Z7444 u16 16) u80 80),Z2237,Z2237⟩,Z3452⟩,⟨⟨(R Z218 u37 37),Z5208,(R Z218 u37 37),(R Z218 u37 37)⟩,⟨(R u27 Z1364 27),(R Z6476 u88 88),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u113 Z2512 113),Z7814,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨(R Z402 u88 88),Z6012,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6644,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2734,(R (R Z4051 u12 12) u76 76)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z6152,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),Z6995,(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,(R u124 Z3090 124),Z4328⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,Z6360,Z1152,Z1152⟩,⟨(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),(R (R Z7466 u16 16) u80 80),(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61)⟩,Z3496⟩,⟨⟨Z281,(R (R Z5375 u20 20) u100 100),Z281,Z281⟩,⟨(R u124 Z1457 124),Z6528,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u49 Z2531 49),Z3762⟩,⟨⟨Z492,Z6048,Z492,Z492⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6733 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u120 Z2868 120),(R (R Z4079 u12 12) u76 76)⟩,⟨⟨(R Z905 u20 20),Z6208,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u45 Z2090 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u109 (R u93 Z3151 93) 109),Z4442⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4969 u12 12) u76 76) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1209,(R Z6401 u88 88),Z1209,Z1209⟩,⟨(R u109 Z2362 109),Z7497,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3572⟩,⟨⟨(R u39 Z316 39),(R Z5546 u100 100),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1498 93),Z6566,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2578 49),Z3847⟩,⟨⟨(R u27 Z531 27),Z6081,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1823,Z6868,Z1823,Z1823⟩,(R u113 Z2921 113),Z4147⟩,⟨⟨Z969,Z6260,Z969,Z969⟩,⟨(R Z2157 u46 46),(R (R Z7306 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 Z3280 62),Z4676⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5036 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1322,Z6434,Z1322,Z1322⟩,⟨Z2482,Z7689,Z2482,Z2482⟩,Z3641⟩,⟨⟨Z353,Z5978,Z353,Z353⟩,⟨(R u93 Z1531 93),Z6604,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2617 113),Z3884⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6116,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6938 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u63 (R u27 Z3017 27) 63),(R Z4254 u20 20)⟩,⟨⟨Z1035,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1035,Z1035⟩,⟨Z2197,(R (R Z7421 u16 16) u80 80),Z2197,Z2197⟩,Z3351,(R Z4785 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R (R Z6313 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2209,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2209,Z2209⟩,Z3359⟩,⟨⟨Z173,(R Z5074 u20 20),Z173,Z173⟩,⟨Z1344,(R Z6452 u88 88),Z1344,Z1344⟩,⟨(R Z2487 u80 80),Z7740,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3671⟩,⟨⟨Z363,Z5990,Z363,Z363⟩,⟨(R u93 Z1593 93),Z6614,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6130,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u46 46),Z6950,(R (R u38 (R Z1945 u37 37) 38) u46 46),(R (R u38 (R Z1945 u37 37) 38) u46 46)⟩,(R u124 Z3079 124),(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4916 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R Z6341 u16 16) u80 80),Z1119,Z1119⟩,⟨Z2242,(R (R Z7451 u16 16) u80 80),Z2242,Z2242⟩,Z3460⟩,⟨⟨Z247,(R Z5313 u20 20),Z247,Z247⟩,⟨(R u27 Z1376 27),(R Z6486 u88 88),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u113 Z2517 113),Z3719⟩,⟨⟨(R u1 Z408 1),Z6022,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2764 120),(R (R (R Z4058 u12 12) u20 20) u76 76)⟩,⟨⟨(R Z774 u80 80),Z6164,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u39 Z2035 39),Z7016,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3095 124),Z4370⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4946 u12 12) u20 20) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z6374,Z1167,Z1167⟩,⟨(R u109 Z2317 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3506⟩,⟨⟨Z294,Z5426,Z294,Z294⟩,⟨(R u93 Z1487 93),Z6542,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2552 113),Z3773⟩,⟨⟨Z505,Z6058,Z505,Z505⟩,⟨(R u39 Z1783 39),(R (R Z6785 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u120 Z2877 120),(R (R Z4095 u12 12) u76 76)⟩,⟨⟨Z922,Z6228,Z922,Z922⟩,⟨(R u109 Z2115 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4981 u12 12) u76 76) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z6412,Z1254,Z1254⟩,⟨(R (R Z2456 u46 46) u47 47),Z7596,(R (R Z2456 u46 46) u47 47),(R (R Z2456 u46 46) u47 47)⟩,Z3594⟩,⟨⟨Z331,Z5954,Z331,Z331⟩,⟨(R u29 Z1503 29),Z6578,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2589 49),Z3873⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z6090,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1828,Z6887,Z1828,Z1828⟩,(R u62 Z2952 62),Z4167⟩,⟨⟨(R Z986 u91 91),Z6272,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2177,(R (R Z7403 u16 16) u80 80),Z2177,Z2177⟩,Z3317,(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,(R (R Z6318 u16 16) u80 80),Z1065,Z1065⟩,⟨(R Z2215 u47 47),(R (R (R Z7433 u16 16) u80 80) u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3382⟩,⟨⟨(R Z190 u100 100),(R Z5092 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1354,(R Z6460 u88 88),Z1354,Z1354⟩,⟨(R u49 Z2505 49),Z7758,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3677⟩,⟨⟨Z372,Z5998,Z372,Z372⟩,⟨(R Z1628 u31 31),Z6622,(R Z1628 u31 31),(R Z1628 u31 31)⟩,(R u124 (R u120 Z2665 120) 124),Z3998⟩,⟨⟨(R Z719 u80 80),Z6138,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u39 Z1983 39),Z6962,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3083 124),(R Z4290 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4924 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R (R Z6346 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2253,(R (R Z7455 u16 16) u80 80),Z2253,Z2253⟩,Z3465⟩,⟨⟨(R u38 Z262 38),(R Z5322 u20 20),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R u27 Z1383 27) u31 31),Z6502,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,(R u49 Z2523 49),Z3737⟩,⟨⟨(R u65 Z446 65),Z6034,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6674,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 (R u39 Z2801 39) 63),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6188 u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z2043 38),(R (R Z7068 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u124 Z3099 124),(R Z4382 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4955 u12 12) u76 76),Z88,Z88⟩,⟨(R Z1195 u88 88),Z6382,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3533⟩,⟨⟨(R Z298 u102 102),(R Z5467 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1491 93),Z6550,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2556 113),Z3795⟩,⟨⟨(R Z509 u76 76),Z6068,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6792 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4103 u12 12) u76 76)⟩,⟨⟨Z927,Z6240,Z927,Z927⟩,⟨Z2136,(R (R Z7199 u16 16) u80 80),Z2136,Z2136⟩,(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),Z4532⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5002 u12 12) u76 76) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z6420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2466,(R Z7643 u88 88),Z2466,Z2466⟩,Z3616⟩,⟨⟨Z343,Z5962,Z343,Z343⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6586,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2604 113),Z3877⟩,⟨⟨Z618,Z6098,Z618,Z618⟩,⟨Z1832,Z6896,Z1832,Z1832⟩,(R Z2970 u60 60),Z4198⟩,⟨⟨Z1019,Z6284,Z1019,Z1019⟩,⟨Z2183,(R (R Z7410 u16 16) u80 80),Z2183,Z2183⟩,Z3325,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2224,(R (R Z7438 u16 16) u80 80),Z2224,Z2224⟩,Z3413⟩,⟨⟨Z194,Z5143,Z194,Z194⟩,⟨Z1358,(R Z6470 u88 88),Z1358,Z1358⟩,⟨(R u113 Z2509 113),Z7786,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨Z386,Z6006,Z386,Z386⟩,⟨(R Z1654 u88 88),Z6636,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2705 u37 37) u61 61),(R Z4012 u100 100)⟩,⟨⟨Z724,Z6146,Z724,Z724⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z6983,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,(R u124 Z3087 124),Z4316⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4931 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R Z6354 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u124 Z2274 124),(R (R Z7461 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3491⟩,⟨⟨Z268,(R Z5345 u20 20),Z268,Z268⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z6516,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨Z478,(R (R Z6042 u16 16) u80 80),Z478,Z478⟩,⟨Z1736,Z6694,Z1736,Z1736⟩,(R u120 Z2820 120),(R (R Z4072 u12 12) u76 76)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6198,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z7073 u16 16) u80 80),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,(R u124 Z3103 124),Z4399⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4961 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z6392,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2328 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3550⟩,⟨⟨(R u39 Z309 39),Z5535,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1495 93),Z6560,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2575,Z3808⟩,⟨⟨(R u27 Z524 27),Z6076,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1820,Z6847,Z1820,Z1820⟩,(R u120 (R Z2892 u88 88) 120),Z4134⟩,⟨⟨Z936,Z6254,Z936,Z936⟩,⟨Z2151,Z7291,Z2151,Z2151⟩,(R u63 (R u62 Z3267 62) 63),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5014 u12 12) u76 76) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1310,Z6428,Z1310,Z1310⟩,⟨Z2473,(R Z7666 u88 88),Z2473,Z2473⟩,Z3633⟩,⟨⟨(R Z350 u103 103),(R (R Z5972 u16 16) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1527 93),Z6594,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1836,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1836,Z1836⟩,(R u124 Z2988 124),(R Z4216 u100 100)⟩,⟨⟨Z1029,(R (R Z6298 u16 16) u80 80),Z1029,Z1029⟩,⟨Z2188,(R (R Z7416 u16 16) u80 80),Z2188,Z2188⟩,Z3335,(R Z4758 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4910 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z6332 u16 16) u80 80),Z1107,Z1107⟩,⟨Z2238,(R (R Z7445 u16 16) u80 80),Z2238,Z2238⟩,Z3454⟩,⟨⟨(R u65 Z221 65),(R Z5212 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1368 27),(R Z6478 u88 88),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u113 Z2513 113),Z7816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6014,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6648,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u62 (R u38 Z2742 38) 62),(R (R Z4052 u12 12) u76 76)⟩,⟨⟨Z768,Z6154,Z768,Z768⟩,⟨Z2030,Z6996,Z2030,Z2030⟩,(R u124 Z3091 124),(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z6362,Z1154,Z1154⟩,⟨(R u109 Z2313 109),(R (R Z7467 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩,⟨⟨Z284,(R (R Z5376 u20 20) u100 100),Z284,Z284⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6534,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R u49 Z2532 49),Z3763⟩,⟨⟨Z495,Z6050,Z495,Z495⟩,⟨(R Z1762 u100 100),Z6778,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u120 Z2869 120),(R (R Z4080 u12 12) u76 76)⟩,⟨⟨(R Z906 u20 20),Z6210,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z2095 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u62 Z3169 62),Z4450⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4972 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1215,(R Z6402 u88 88),Z1215,Z1215⟩,⟨(R u109 Z2409 109),Z7500,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3575⟩,⟨⟨(R u39 Z320 39),(R Z5598 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1499 93),Z6570,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2579 49),Z3854⟩,⟨⟨Z551,Z6082,Z551,Z551⟩,⟨Z1824,Z6873,Z1824,Z1824⟩,(R u113 Z2933 113),Z4148⟩,⟨⟨Z972,Z6262,Z972,Z972⟩,⟨(R Z2158 u46 46),Z7361,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 (R u120 Z3307 120) 124),(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5037 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1323,Z6436,Z1323,Z1323⟩,⟨(R Z2483 u80 80),Z7697,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3642⟩,⟨⟨Z354,Z5980,Z354,Z354⟩,⟨(R u93 Z1532 93),Z6606,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2628,Z3885⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6118,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u38 Z1936 38),(R (R Z6940 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u63 (R u27 Z3018 27) 63),(R Z4256 u20 20)⟩,⟨⟨(R Z1036 u88 88),(R (R Z6306 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2198,(R (R Z7422 u16 16) u80 80),Z2198,Z2198⟩,Z3352,(R Z4788 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4803 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),(R (R Z6314 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2210 u47 47),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3366⟩,⟨⟨Z179,(R (R Z5078 u20 20) u100 100),Z179,Z179⟩,⟨Z1347,(R Z6454 u88 88),Z1347,Z1347⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩,⟨⟨Z365,Z5992,Z365,Z365⟩,⟨Z1606,Z6616,Z1606,Z1606⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z696 u46 46),Z6132,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u46 46),Z6951,(R (R u38 (R Z1946 u37 37) 38) u46 46),(R (R u38 (R Z1946 u37 37) 38) u46 46)⟩,(R u124 Z3080 124),(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1120,(R (R Z6342 u16 16) u80 80),Z1120,Z1120⟩,⟨Z2243,(R (R Z7452 u16 16) u80 80),Z2243,Z2243⟩,Z3462⟩,⟨⟨(R u38 Z256 38),(R Z5314 u20 20),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u27 Z1380 27),Z6496,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u113 Z2519 113),Z3729⟩,⟨⟨(R u1 Z415 1),Z6024,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2773 120),(R (R (R Z4060 u12 12) u20 20) u76 76)⟩,⟨⟨Z776,Z6178,Z776,Z776⟩,⟨(R u39 Z2037 39),Z7021,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3096 124),Z4371⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4947 u12 12) u20 20) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,Z6376,Z1190,Z1190⟩,⟨(R u109 Z2318 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3525⟩,⟨⟨(R Z295 u102 102),(R Z5433 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1488 93),Z6544,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2553 113),Z3774⟩,⟨⟨(R Z506 u76 76),Z6062,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1789,(R (R Z6786 u16 16) u80 80),Z1789,Z1789⟩,(R u120 Z2878 120),(R (R Z4099 u12 12) u76 76)⟩,⟨⟨Z923,(R (R Z6233 u16 16) u80 80),Z923,Z923⟩,⟨(R u109 Z2116 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62),Z4527⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4984 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6414,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),Z7604,(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩,Z3613⟩,⟨⟨Z332,Z5956,Z332,Z332⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6580,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2591 49),Z3874⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z6092,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1829,Z6891,Z1829,Z1829⟩,(R u62 Z2953 62),Z4194⟩,⟨⟨(R Z988 u91 91),Z6276,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2178,(R (R Z7405 u16 16) u80 80),Z2178,Z2178⟩,Z3318,(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4849 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2217,(R (R Z7434 u16 16) u80 80),Z2217,Z2217⟩,Z3385⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z5105 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1355,(R Z6462 u88 88),Z1355,Z1355⟩,⟨(R u113 Z2506 113),Z7762,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3679⟩,⟨⟨(R Z375 u16 16),Z6000,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1629 u16 16) u31 31),Z6624,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,(R u120 Z2667 120),Z4007⟩,⟨⟨(R Z720 u80 80),Z6140,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u39 Z1984 39),Z6964,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3084 124),Z4313⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4926 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),(R (R Z6348 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7458 u16 16) u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3467⟩,⟨⟨(R u38 Z263 38),(R Z5329 u20 20),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R u27 Z1386 27) u31 31),Z6506,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,(R u49 Z2524 49),Z3738⟩,⟨⟨Z455,Z6036,Z455,Z455⟩,⟨Z1712,Z6678,Z1712,Z1712⟩,(R u63 (R u39 Z2804 39) 63),(R (R Z4065 u12 12) u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6192,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z2045 38),(R (R Z7069 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u124 Z3100 124),(R Z4383 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4956 u12 12) u76 76) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),Z6384,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2324 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3545⟩,⟨⟨(R Z299 u102 102),Z5510,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1492 93),Z6552,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2557 113),Z3797⟩,⟨⟨Z510,Z6070,Z510,Z510⟩,⟨(R Z1815 u100 100),Z6805,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u120 (R Z2889 u88 88) 120),(R (R Z4104 u12 12) u76 76)⟩,⟨⟨Z932,Z6242,Z932,Z932⟩,⟨Z2144,(R (R Z7200 u16 16) u80 80),Z2144,Z2144⟩,(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5005 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),Z6422,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2467,(R Z7644 u88 88),Z2467,Z2467⟩,Z3618⟩,⟨⟨Z347,Z5966,Z347,Z347⟩,⟨(R u29 Z1508 29),Z6588,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2605 113),Z3878⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6102,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1833,(R (R Z6902 u16 16) u80 80),Z1833,Z1833⟩,(R u124 Z2975 124),Z4210⟩,⟨⟨Z1023,Z6288,Z1023,Z1023⟩,⟨Z2185,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2185,Z2185⟩,Z3328,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4906 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z6326 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2235,(R (R Z7442 u16 16) u80 80),Z2235,Z2235⟩,Z3417⟩,⟨⟨(R u1 Z195 1),(R Z5193 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R Z6472 u88 88),Z1359,Z1359⟩,⟨(R u113 Z2510 113),Z7793,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩,⟨⟨Z392,Z6008,Z392,Z392⟩,⟨(R Z1655 u80 80),Z6638,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2708 113),Z4032⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6148,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z6987,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,(R u124 Z3088 124),Z4318⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4932 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z6356 u88 88),Z1148,Z1148⟩,⟨(R u124 Z2280 124),(R (R Z7462 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3493⟩,⟨⟨Z275,(R (R Z5363 u20 20) u100 100),Z275,Z275⟩,⟨(R u124 Z1452 124),Z6520,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2529 49),Z3758⟩,⟨⟨(R Z483 u12 12),(R (R Z6044 u16 16) u80 80),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6696,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4077 u12 12) u76 76)⟩,⟨⟨Z883,Z6200,Z883,Z883⟩,⟨Z2083,(R (R Z7074 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z3104 124),Z4426⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4966 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z6396,Z1203,Z1203⟩,⟨(R u109 Z2356 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩,⟨⟨(R u39 Z310 39),Z5537,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1496 93),Z6562,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨Z525,Z6078,Z525,Z525⟩,⟨Z1821,Z6855,Z1821,Z1821⟩,(R u49 Z2895 49),Z4136⟩,⟨⟨(R Z959 u20 20),Z6256,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2152,(R (R Z7298 u16 16) u80 80),Z2152,Z2152⟩,(R u63 (R u62 Z3268 62) 63),Z4652⟩⟩,⟨⟨⟨Z141,(R (R (R Z5015 u12 12) u76 76) u100 100),Z141,Z141⟩,⟨Z1316,Z6430,Z1316,Z1316⟩,⟨Z2475,(R Z7672 u88 88),Z2475,Z2475⟩,Z3637⟩,⟨⟨(R Z351 u103 103),Z5974,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1528 93),Z6596,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2615 113),Z3882⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6112 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1837,(R (R Z6936 u16 16) u80 80),Z1837,Z1837⟩,(R Z2997 u126 126),Z4227⟩,⟨⟨Z1030,(R (R Z6300 u16 16) u80 80),Z1030,Z1030⟩,⟨Z2189,(R (R Z7417 u16 16) u80 80),Z2189,Z2189⟩,Z3337,(R Z4768 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4911 u12 12) u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z6334 u16 16) u80 80),Z1108,Z1108⟩,⟨Z2239,(R (R Z7446 u16 16) u80 80),Z2239,Z2239⟩,Z3455⟩,⟨⟨(R u65 Z227 65),Z5217,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1369 27),(R Z6480 u88 88),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u113 Z2514 113),Z7826,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6016,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,(R u62 Z2743 62),(R (R Z4053 u12 12) u76 76)⟩,⟨⟨(R Z771 u80 80),Z6156,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u39 (R u38 Z2031 38) 39),Z7000,(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,(R u124 Z3092 124),(R Z4331 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z6364,Z1155,Z1155⟩,⟨(R u109 Z2314 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩,⟨⟨Z285,(R Z5403 u20 20),Z285,Z285⟩,⟨(R u93 Z1484 93),Z6536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2549 113),Z3764⟩,⟨⟨Z502,Z6052,Z502,Z502⟩,⟨Z1765,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1765,Z1765⟩,(R u120 Z2871 120),(R (R (R Z4083 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z907 u20 20),Z6214,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z2096 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u62 Z3173 62),Z4452⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4973 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6406,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2412 109),Z7530,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3585⟩,⟨⟨Z321,(R Z5610 u100 100),Z321,Z321⟩,⟨Z1500,Z6572,Z1500,Z1500⟩,(R u49 Z2586 49),Z3861⟩,⟨⟨Z556,Z6084,Z556,Z556⟩,⟨Z1825,Z6877,Z1825,Z1825⟩,(R u113 Z2939 113),(R Z4151 u100 100)⟩,⟨⟨Z981,Z6266,Z981,Z981⟩,⟨(R Z2159 u46 46),Z7382,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R u120 Z3308 120) 124),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5042 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1327,Z6440,Z1327,Z1327⟩,⟨(R Z2484 u80 80),Z7711,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3644⟩,⟨⟨Z356,(R Z5982 u88 88),Z356,Z356⟩,⟨(R u93 Z1534 93),Z6608,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3886⟩,⟨⟨Z671,Z6120,Z671,Z671⟩,⟨(R u38 Z1937 38),(R (R Z6941 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u124 Z3028 124),(R Z4258 u20 20)⟩,⟨⟨(R Z1037 u88 88),(R (R Z6308 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2199,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2199,Z2199⟩,Z3353,(R (R Z4789 u20 20) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24829 ok24829)
