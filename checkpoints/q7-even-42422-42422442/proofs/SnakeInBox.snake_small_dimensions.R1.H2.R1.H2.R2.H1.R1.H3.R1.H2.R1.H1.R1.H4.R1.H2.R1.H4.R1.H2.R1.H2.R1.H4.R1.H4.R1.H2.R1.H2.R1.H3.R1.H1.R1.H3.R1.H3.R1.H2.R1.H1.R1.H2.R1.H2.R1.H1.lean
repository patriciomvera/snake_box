import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s26879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 90671650296583557193433100) (lf 9298239963929923944478) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 1071941932995690510) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 114359276011542) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 98966985670684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 112161863598126) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530437) (lf 101165472088112) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058031) (lf 936857587298123844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116560313360530) (lf 954868679756505152) (lf 116560313360530) (lf 116560313360530)) (node (lf 2056371) (lf 8265105225299742343240) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 138005219770486) (lf 778315) (lf 778315)) (lf 7986667575)) (node (node (lf 1335331) (lf 918829986595848220) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 138003205521416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 7969660049559096819724) (lf 843877) (lf 843877)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 7379562415175108132908) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1130522263658627092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 7969885242734605287460) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 918841536971112478) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 105565196386356) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 138005084799024) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107217) (lf 1098992671576195142) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782210711) (lf 13422362691) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 963886874261880910) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 675616911396012040) (lf 1663131) (lf 1663131)) (lf 14020088509751603462204)) (node (node (lf 15369347237) (lf 954868679756480540) (lf 15369347237) (lf 15369347237)) (node (lf 56630151012359) (lf 738675560435449868) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990851) (lf 9076861010750892507148) (lf 1990851) (lf 1990851)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 1080958476085739564) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339913230) (lf 1071941933532561430) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016382146554406048989228) (lf 972891879862108198) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 1080958479508570156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 138550545711156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1130512371275055172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 1108016364176457838) (lf 16443662515) (lf 16443662515))) (node (node (lf 5973155861) (lf 1080980471888609364) (lf 5973155861) (lf 5973155861)) (node (lf 516127) (lf 138552827412566) (lf 516127) (lf 516127)) (node (lf 16980353237) (lf 1062931982679457800) (lf 16980353237) (lf 16980353237)) (lf 16107962560)) (node (node (lf 15503581351) (lf 1008922871206674460) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 1044920335097200652) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 1062963870799069198) (lf 16443580645) (lf 16443580645)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 8855247898978539700270) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130537657895387172) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167084) (lf 130855843250224) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 954862087988478004) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 138550679928886) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 1130533262130511942) (lf 5973401673) (lf 5973401673)) (lf 134706483601589)) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581245) (lf 137998641561608) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 114362497417224) (lf 1843297) (lf 1843297)) (lf 3391755)) (node (node (lf 15570763940) (lf 95668115193886) (lf 15570763940) (lf 15570763940)) (node (lf 8560262142083443769540) (lf 1130494775464869902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 8707691946493453205524) (lf 7449927751) (lf 7449927751)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 7895990184446622285868) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601103884) (lf 1130538755930636302) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1621353597059760200) (lf 8707691947592964833302) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3020136461) (lf 13086867484) (lf 3020136461) (lf 3020136461)) (node (lf 134702322458773) (lf 11677581358) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 108862053597232) (lf 121510599237781) (lf 121510599237781)) (node (lf 131957436268718) (lf 1044949475913433156) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1237015) (lf 12885426211) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 963882476215320652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 1130537661385048152) (lf 1810643) (lf 1810643)) (lf 135805928259798)) (node (node (lf 417827) (lf 11677319196) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 138004547862536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 7969732107153134878732) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 9298023798844391161900) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 85222217875478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 1062963872275464228) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 783720904101576748) (lf 5301723143) (lf 5301723143)) (node (lf 93696104703966975552176150) (lf 8855355988668131672116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 8781623065464292442182) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870386419851410) (lf 112163272900684) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 14362001486) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 972855590743293960) (lf 8389402717) (lf 8389402717)) (lf 210014640652382)) (node (node (lf 99517413499013) (lf 1135017065582231580) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 85221546786828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 7969732108252646506510) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 116559775957036) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 90170355744804) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 1107999868683468838) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288440841) (lf 11543273516) (lf 3288440841) (lf 3288440841)) (node (lf 9076653868811560468630) (lf 8855337975369133785142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130522266879852612) (lf 135804116066455) (lf 135804116066455)) (lf 9224480056519836713138)) (node (node (lf 1261056277933637652) (lf 1135023665269669972) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819292335) (lf 138554572243056) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 101158828245000) (lf 6510338127) (lf 6510338127)) (lf 3195139)) (node (node (lf 100617059360903) (lf 1008923970718318620) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1071941932861472780) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 9076861011850404134926) (lf 15906676933) (lf 15906676933)) (lf 3522881))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 819750794927980590) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 1130511269750145062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007367613317292) (lf 1098997064119550000) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1946329107) (lf 12080930868) (lf 1946329107) (lf 1946329107)) (node (lf 11584834534455200006170) (lf 12885540928) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288969) (lf 1107994370387132486) (lf 6510288969) (lf 6510288969)) (lf 134705544077493)) (node (node (lf 1302559) (lf 810734797835190300) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 137999849668616) (lf 581699) (lf 581699)) (node (lf 193520556818524) (lf 127557308317704) (lf 193520556818524) (lf 193520556818524)) (lf 3522833)) (node (node (lf 11611234443) (lf 100066161770526) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874766045382) (lf 1130504671069667342) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 6912794663) (lf 972891878654148628) (lf 6912794663) (lf 6912794663)) (lf 3539277)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674276) (lf 8855247897879028072492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 85222083657748) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 972891878788366358) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835723) (lf 131954482479132) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 8855446057362144362542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 118757658394672) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1107999870696734788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838725143) (lf 1135012667535679552) (lf 5838725143) (lf 5838725143)) (node (lf 8389140541) (lf 8265105227498765598796) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (lf 135805122822326)) (node (node (lf 1466531) (lf 12080021532) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 138005084798984) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1062926485121531916) (lf 1876131) (lf 1876131)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 7822338316140471222316) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 882790749182656534) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478797) (lf 8707836070477622345764) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863667727) (lf 900814494413422636) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 12080234548) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 1130522266074546232) (lf 135804250415315) (lf 135804250415315)) (node (lf 1085498367919587536) (lf 1062968273274765400) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675913) (lf 13690830915) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 1135039055815114830) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 972858889278226440) (lf 6241820701) (lf 6241820701)) (lf 16980517089)) (node (node (lf 1368103) (lf 1080976068271767580) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 882790748511567884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 1071934784022118414) (lf 7047258149) (lf 7047258149)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678124) (lf 123156845821996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131956429430988) (lf 1130511269615927332) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091597) (lf 972878680487821360) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 149536802717704) (lf 900827139535339566) (lf 149536802717704) (lf 149536802717704)) (node (lf 4362543157) (lf 9298077847537477845046) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 1130534361507938372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 64329148440629)) (node (node (lf 237595) (lf 14362894422) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 16846028827) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778327) (lf 972878680487821320) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 15637733541) (lf 15033171996) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 1107962482066153484) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 7969669061156398088212) (lf 15369543845) (lf 15369543845)) (lf 3293509))) (node (node (node (lf 73733) (lf 3473791) (lf 73733) (lf 73733)) (node (lf 93089501971846011145191444) (lf 7527136368864564609070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 138002669289510) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584210991) (lf 936857586492817464) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704491029) (lf 963877534855512118) (lf 5704491029) (lf 5704491029)) (node (lf 1548443) (lf 131954281152576) (lf 1548443) (lf 1548443)) (node (lf 123709622493385) (lf 138003206504536) (lf 123709622493385) (lf 123709622493385)) (lf 1103514964915290292)) (node (node (lf 12819095695) (lf 783720896249823260) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 138001057775624) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 135253889826824) (lf 15101321425) (lf 15101321425)) (lf 3375385)) (node (node (lf 8633859947400709554314) (lf 8855355976573503766558) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 1130512367651176462) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 9076897043945958047764) (lf 15638257831) (lf 15638257831)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 1062952877763625100) (lf 7822239236948668891180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 1130511268542185492) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145161) (lf 972867685371478052) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 138546787147804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508531) (lf 7896026217641687826484) (lf 65424767508531) (lf 65424767508531)) (node (lf 9002984002601856041108) (lf 129752774836272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662171696) (lf 972891882009591878) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 2056427)) (node (node (lf 10773348927598900822020) (lf 963870381587218460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 698139315498287116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1062963870664851468) (lf 1892515) (lf 1892515)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 9298077842039919706156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 138002669158422) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792429645) (lf 936849888703348774) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86871016292486) (lf 94568939372588) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1130534360702631992) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986896979) (lf 1062977069367787624) (lf 7986896979) (lf 7986896979))) (node (node (lf 5972877321) (lf 639011) (lf 5972877321) (lf 5972877321)) (node (lf 4228309023) (lf 131955623329876) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 828744798566531080) (lf 15101305045) (lf 15101305045)) (lf 16913400032)) (node (node (lf 10847144912192639614982) (lf 117653516173340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 114359612309516) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 7969876223440722624526) (lf 7852564549) (lf 7852564549)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 7379508373079091216430) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 138002669273124) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 972886377069330480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82814444134824463330082835) (lf 13087653934) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 117659958689846) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 138002669551686) (lf 48934106603593) (lf 48934106603593)) (lf 13724936101522781798452)) (node (node (lf 1302683) (lf 16107044899) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 137998104625160) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778271) (lf 891820483057057800) (lf 778271) (lf 778271)) (lf 3482023)) (node (node (lf 127555698213028) (lf 7895981169550786134046) (lf 127555698213028) (lf 127555698213028)) (node (lf 119311039013061) (lf 1130484879860072462) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 828743699055116308) (lf 7986815079) (lf 7986815079)) (lf 3293511))) (node (node (node (lf 11476770955) (lf 1335363) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 8855337970971087274030) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 1130534359494672422) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927759) (lf 1071971072872398904) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283283) (lf 918839882200670272) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 1080973869248528456) (lf 1564827) (lf 1564827)) (node (lf 123159866671304) (lf 138004548681836) (lf 123159866671304) (lf 123159866671304)) (lf 7986896983)) (node (node (lf 1573022) (lf 900814488306286620) (lf 1573022) (lf 1573022)) (node (lf 46734412161093) (lf 138001997414408) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 936826797213990924) (lf 15101272273) (lf 15101272273)) (lf 3522841)) (node (node (lf 26941055082509) (lf 116558836432926) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1130522263255973902) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 9076536757075279380502) (lf 16577781959) (lf 16577781959)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 138549069316126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052438445024641036) (lf 1130534357884059662) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960349040712) (lf 972859988790083606) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 105557613084700) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9298077843139431333934) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 138001057775664) (lf 134704738771155) (lf 134704738771155)) (node (lf 131957436268774) (lf 7969885260326791331908) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954862087049461892) (lf 963875879145463872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 123158724870216) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 1130531064315183192) (lf 680011) (lf 680011)) (lf 13798700558169410289718)) (node (node (lf 303139) (lf 95662746484764) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 127553751547912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 675616913140924428) (lf 942181) (lf 942181)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 7527136367765052981292) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 1130537656821645332) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 9076689887159191650340) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497675) (lf 10603749406) (lf 2080497675) (lf 2080497675)) (node (lf 65424633258007) (lf 8265042163909842763828) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 135250333057072) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 1107999870830952518) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 1080980466318344270) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 114358604627976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980549869)) (node (node (lf 12148056197) (lf 12885426204) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1130493675819008012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 936830095883141134) (lf 1990819) (lf 1990819)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 11543363628) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 1130534358420930582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 1062963872409681958) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739465) (lf 1080971124496269356) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 114362363895876) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 9076861052532334362712) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155849) (lf 14228414548) (lf 5973155849) (lf 5973155849)) (node (lf 12953575607) (lf 131956428636256) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 114360215437320) (lf 16980353229) (lf 16980353229)) (lf 138554573062336)) (node (node (lf 12282290311) (lf 1080980466318344220) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 1130531059214909452) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1071971070053826574) (lf 15638241477) (lf 15638241477)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 91269867372582) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 134154378182704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 954870335466537012) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 7896107289032050409536) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 1071965573368102982) (lf 53332287332425) (lf 53332287332425)) (lf 139104664461525)) (node (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581241) (lf 137998775795720) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348696) (lf 972886377069330440) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490059)) (node (node (lf 1400875) (lf 98966650126366) (lf 1400875) (lf 1400875)) (node (lf 972891882211819716) (lf 85221681004558) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927719) (lf 936856484565254164) (lf 7449927719) (lf 7449927719)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 8855220876281263800364) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 1130485979774369812) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445551800392) (lf 936856484699471894) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5167620109) (lf 116559171977244) (lf 5167620109) (lf 5167620109)) (node (lf 6936804533563976614036) (lf 116559910174766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 138001997414448) (lf 134704738771141) (lf 134704738771141)) (node (lf 131957436235950) (lf 1062963874422947908) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2080563219) (lf 12886237248) (lf 2080563219) (lf 2080563219)) (node (lf 4362575925) (lf 13690847308) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1130538760896692312) (lf 1810635) (lf 1810635)) (lf 135805928259766)) (node (node (lf 1351843) (lf 819754091852234780) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 130852286480392) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 6789149493632830849036) (lf 1925349) (lf 1925349)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 900814488709169196) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 137998776008726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 1071971071530221604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 878297596391964716) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407757334) (lf 112162266251316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 1130512370469748792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057856721) (lf 9076770970644182138950) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870385950048390) (lf 954875284275494988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 1080987063388209230) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 675621309442588680) (lf 6510321693) (lf 6510321693)) (lf 210014640652350)) (node (node (lf 125906229502117) (lf 954875276826345500) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 137998104920076) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726437) (lf 936839991487938574) (lf 7315726437) (lf 7315726437)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 4362477613) (lf 9298113870836938735660) (lf 4362477613) (lf 4362477613)) (node (lf 132506252353737) (lf 137999715532836) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307900154029) (lf 9076770953051996094502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225005487863463944) (lf 13087637548) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1130531062973005892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007157)) (node (node (lf 1261056277933637640) (lf 1135023667417153620) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819292319) (lf 137998641618964) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 13959036936) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 127005875364007) (lf 1080981565829988380) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 1130534357749841932) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 675621311187435540) (lf 15906676901) (lf 15906676901)) (lf 3547567))) (node (node (node (lf 891803995751956615) (lf 3383707) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64325255864357) (lf 7822239238048180518958) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 891803996086911014) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1108004263508508720) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564861) (lf 116561118134336) (lf 1564861) (lf 1564861)) (node (lf 123709622509781) (lf 1130538759688732742) (lf 123709622509781) (lf 123709622509781)) (lf 1135041812513980628)) (node (node (lf 10551960982613777399830) (lf 918821190502694940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 10402267144) (lf 614467) (lf 614467)) (node (lf 193520556818520) (lf 129756331606024) (lf 193520556818520) (lf 193520556818520)) (lf 3358995)) (node (node (lf 15772000427) (lf 7379562407478526738462) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874766045380) (lf 882790748645785614) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040927463) (lf 1071971070456479764) (lf 16040927463) (lf 16040927463)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 137998641790996) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 9076861016248450646038) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835717) (lf 1335324) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 123156980039726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 138003205521456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 8560262135479863541828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838921751) (lf 918844288233209928) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 8855401037858544992332) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1108015258624950299) (lf 1827019) (lf 1827019)) (lf 1112522164304265398)) (node (node (lf 1351717) (lf 1135006070465789980) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 135250333057032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 936849886958518284) (lf 1925351) (lf 1925351)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 131404458745999) (lf 8265060173910305767468) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 1130511268676403222) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 9076770951952484466724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911371) (lf 900827139401121836) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 1135006070466002996) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1130531062167699512) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 1071975472529522776) (lf 1990771) (lf 1990771))) (node (node (lf 3825393685) (lf 13691805772) (lf 3825393685) (lf 3825393685)) (node (lf 4362592287) (lf 16912449614) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 1062930883167813640) (lf 8389369933) (lf 8389369933)) (lf 16980517057)) (node (node (lf 10846928735012479320070) (lf 13690830876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 1130511268005314572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 936849887092736014) (lf 7852630117) (lf 7852630117)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3342711) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 131956429430984) (lf 891802896575283236) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104396091565) (lf 114362363183152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 149536802701320) (lf 107214061289518) (lf 149536802701320) (lf 149536802701320)) (node (lf 106115288719541) (lf 12214452278) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 1130537660042870852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727329300533)) (node (node (lf 253979) (lf 15033172003) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 138003205521435) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 1044936275599491080) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 15637880999) (lf 16107044892) (lf 15637880999) (lf 15637880999)) (node (lf 119311039013063) (lf 1107970729880502284) (lf 119311039013063) (lf 119311039013063)) (node (lf 9003074085041038983332) (lf 8707538824106122330132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661))) (node (node (node (lf 598025) (lf 3506559) (lf 598025) (lf 598025)) (node (lf 93091568025198314593337364) (lf 7822284274044454305838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1130522264866586662) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856700463) (lf 972891881070067768) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704687637) (lf 12215148598) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 138551351017536) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638600) (lf 127557308735592) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9298262528114529304756)) (node (node (lf 14966579343) (lf 810742494416699420) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 107762541953032) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1044953867785797640) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 114359612325902) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 7305649325995941199894) (lf 16577847527) (lf 16577847527)) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1130512368053829652) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 936849888569131044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112161729912970) (lf 774708756708950046) (lf 112161729912970) (lf 112161729912970)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 138004547862576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662138928) (lf 1044949476047650886) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118209782145171) (lf 1080973869248479267) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 131955086458956) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1108016360619688046) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 88255274414894044026257412) (lf 1008906378532012060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1071971069919608844) (lf 1990891) (lf 1990891)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 954857684640317484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 1130522263792844822) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792233005) (lf 936856485773213734) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 107213927071788) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 123157382692916) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1130537659237564472) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896947) (lf 1099008065410072684) (lf 7986896947) (lf 7986896947))) (node (node (lf 5973155863) (lf 1335374) (lf 5973155863) (lf 5973155863)) (node (lf 516151) (lf 138552693194836) (lf 516151) (lf 516151)) (node (lf 15101305037) (lf 891795194289242120) (lf 15101305037) (lf 15101305037)) (lf 16913400000)) (node (node (lf 88859811120685952352403462) (lf 639004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 138002669076492) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 8781532962685419290638) (lf 7852564517) (lf 7852564517)) (lf 3277117))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 810743595673223214) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 1062939682415673380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307497500845) (lf 118761215164464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 918833285130780707) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 8855446061760190873654) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401685) (lf 972886381565771846) (lf 5973401685) (lf 5973401685)) (lf 13724904574675183108148)) (node (node (lf 1269907) (lf 16107462768) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 85221680726024) (lf 12953575609) (lf 12953575609)) (node (lf 15101321431) (lf 114362363183112) (lf 15101321431) (lf 15101321431)) (lf 3514795)) (node (node (lf 15570616484) (lf 8855211861385427648542) (lf 15570616484) (lf 15570616484)) (node (lf 128107132035269) (lf 698140415144149006) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 972858889278455828) (lf 7047274567) (lf 7047274567)) (lf 3342663))) (node (node (node (lf 13624254603) (lf 89620801110044) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 109962840309806) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1130537658029604902) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449927727) (lf 1098992670636671032) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136283269) (lf 918841539252813888) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 13422411848) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 130855843618926) (lf 778333) (lf 778333)) (lf 7986896951)) (node (node (lf 1835166) (lf 1008900880973791260) (lf 1835166) (lf 1835166)) (node (lf 97926681115943860034904130) (lf 13959913480) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101272273) (lf 7969633027961332547596) (lf 15101272273) (lf 15101272273)) (lf 3375389)) (node (node (lf 59926672416805) (lf 117658348077086) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 1044920335231418382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 7305658333195195957270) (lf 16577781927) (lf 16577781927)) (lf 3359063))))) (node (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 7379481350381815316524) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 1130537656418992142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1621357445551800420) (lf 936849887629606934) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1946263563) (lf 112163272884252) (lf 1946263563) (lf 1946263563)) (node (lf 134702591025317) (lf 963865983540903982) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 107762541953072) (lf 134704470319253) (lf 134704470319253)) (node (lf 1080995317913796782) (lf 8560181070686570725444) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087049461892) (lf 963877535526600768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 131954818023496) (lf 2056363) (lf 2056363)) (node (lf 12765570287955020955674) (lf 1062968269717995608) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 135805995245751)) (node (node (lf 319523) (lf 963865983540641820) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 138004279394312) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 7969669056758351577100) (lf 942187) (lf 942187)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 7822284272944942678060) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1130538756333289492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 972891879727890468) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 13087522846) (lf 3154239499) (lf 3154239499)) (node (lf 65424633159703) (lf 109963242962996) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 138005219033136) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074449) (lf 8560262136579375169606) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819742003734659206) (lf 1135017070347386952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980123837) (lf 14227767374) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 972854491231649800) (lf 6510321749) (lf 6510321749)) (lf 16980484317)) (node (node (lf 15369412773) (lf 1135012667535654940) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 747682759690207244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 936831195394785294) (lf 1597603) (lf 1597603)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 1135001672419491884) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 1130537656955863062) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873069) (lf 1071971071664439334) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288457229) (lf 11543085091) (lf 3288457229) (lf 3288457229)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 138002669535300) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880243) (lf 9076861061328427384936) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038683465875464) (lf 14227767363) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575599) (lf 9298240000213807661152) (lf 12953575599) (lf 12953575599)) (node (lf 1135030266232471756) (lf 891803990382395400) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 15503646887) (lf 14227767324) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 1062934733606715404) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 8707836058382994440206) (lf 15638241445) (lf 15638241445)) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 7084369475098456277038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 137999849750566) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368015970476) (lf 135253889826864) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516123) (lf 109964048269376) (lf 516123) (lf 516123)) (node (lf 6510288981) (lf 1130534361642156102) (lf 6510288981) (lf 6510288981)) (lf 139104664461493)) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1597507) (lf 90170355646472) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1044943972181000200) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408145)) (node (node (lf 3154485291) (lf 9297969747952281223198) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 137998239137806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798663) (lf 9002893894868871446548) (lf 7986798663) (lf 7986798663)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1130493676355878932) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551784008) (lf 7969876227838769135638) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5167751181) (lf 116553870237724) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759972) (lf 8855401021365870575662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 13959913520) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407344877742) (lf 1071971073677705284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3691175955) (lf 12885450816) (lf 3691175955) (lf 3691175955)) (node (lf 4362575917) (lf 8855392030659290234956) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1071986464089030764) (lf 2056413) (lf 2056413)) (lf 135805928128694)) (node (node (lf 1368227) (lf 1008905279020367900) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 138004682096648) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 114358604922892) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 7896107278036934131756) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 828747553654112278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1098992669294493732) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 878300894926897196) (lf 5301854223) (lf 5301854223)) (node (lf 101717107859607) (lf 9298077846437966217268) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 114361558589496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177937) (lf 9076861042636729712710) (lf 16175177937) (lf 16175177937))) (node (node (lf 963870386419851398) (lf 1080976068271767619) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 15033172046) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 81367081844744) (lf 6241820749) (lf 6241820749)) (lf 210014640521278)) (node (node (lf 125906229436549) (lf 963882476215304220) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 828747552983023628) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852597349) (lf 114358739140622) (lf 7852597349) (lf 7852597349)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3309941) (lf 1543577607) (lf 1543577607)) (node (lf 7583703085) (lf 117659287601196) (lf 7583703085) (lf 7583703085)) (node (lf 123159329734856) (lf 1130504672546062372) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057823949) (lf 9076861025044543668262) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 149534520999944) (lf 1135014320024813612) (lf 149534520999944) (lf 149534520999944)) (node (lf 3825655861) (lf 8855355989767643299894) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1130533261996294212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329415253)) (node (node (lf 1261056277933621256) (lf 14362632278) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819226783) (lf 137999849668635) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 118753161773064) (lf 6510338079) (lf 6510338079)) (lf 3293443)) (node (node (lf 8486322024707295297670) (lf 14362001436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 1098963530625744908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 6789077440436839301140) (lf 16443547845) (lf 16443547845)) (lf 3178821))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 64325255864341) (lf 7896026214343152943150) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1130512369261789222) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856897103) (lf 1108015258624950320) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1946329093) (lf 878307492667850806) (lf 1946329093) (lf 1946329093)) (node (lf 1548467) (lf 117660629778496) (lf 1548467) (lf 1548467)) (node (lf 119311441764553) (lf 118761215164443) (lf 119311441764553) (lf 119311441764553)) (lf 1135041812513980596)) (node (node (lf 10551960982613777399822) (lf 963857187447488540) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 16844718088) (lf 680003) (lf 680003)) (node (lf 193520556802136) (lf 130855843250184) (lf 193520556802136) (lf 193520556802136)) (lf 3391763)) (node (node (lf 11745452171) (lf 105563719991326) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1130511268139532302) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9002983966861419020308) (lf 16577798375) (lf 16577798375)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674252) (lf 9297969755648862617644) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323589) (lf 1130504671472320532) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 936839992964333604) (lf 16175145189) (lf 16175145189))) (node (node (lf 94567463469188) (lf 548892) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424645268) (lf 131953073193006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 127553751547952) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 9076770969544670511172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 109962102161480) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 117661435084876) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 1108015261108060268) (lf 2056415) (lf 2056415)) (lf 2072827)) (node (node (lf 10773132750418740527108) (lf 918834384642424860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7822338331541218279556) (lf 138005219033096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 936857583540027404) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 8855355984270085161004) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271330887) (lf 1130512368188047382) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727060930605) (lf 9076861023945032040484) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 918828892922937388) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418983) (lf 8265096207105371308084) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 1130533261190987832) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913395) (lf 1098997070293794904) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877333) (lf 1135019269370642508) (lf 5972877333) (lf 5972877333)) (node (lf 532543) (lf 117661971955796) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 747680004065902600) (lf 6241755165) (lf 6241755165)) (lf 16980385985)) (node (node (lf 10847144912193109418018) (lf 1135019264605519900) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 891797947766325260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 8781478919489890746382) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 131952938975276) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898653896) (lf 1130512369127571492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057627309) (lf 972885277557686320) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 1080971124630487086) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 116560447045686) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130538759554515012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329169461)) (node (node (lf 221203) (lf 15033172035) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 138005084799003) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778319) (lf 1062950674377408520) (lf 778319) (lf 778319)) (lf 3416479)) (node (node (lf 15637880997) (lf 16912449564) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035271) (lf 1130538755796418572) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 936838892378947604) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 80396297311661228071944203) (lf 3539327) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1130533259983028262) (lf 64327403610133) (lf 64327403610133)) (node (lf 7449960527) (lf 1044949475108126776) (lf 7449960527) (lf 7449960527))) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564851) (lf 112163608428616) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 138004280246376) (lf 123159866687700) (lf 123159866687700)) (lf 1135041811574325428)) (node (node (lf 8191210140077751713934) (lf 819749693805658140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 138001863180296) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 1108004263508508680) (lf 15101305049) (lf 15101305049)) (lf 3424537)) (node (node (lf 26941055131685) (lf 9298077834343338311710) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 138002669092878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 936838892513165334) (lf 16040911047) (lf 16040911047)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 100067101294636) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 114359612375060) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 936856485638996004) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 878296495940796446) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508519) (lf 9297978767246163886132) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 130852286480432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 1062963874557165638) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488007) (lf 1080973874818842696) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 9298239989218691383372) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 1130538762373087342) (lf 1728667) (lf 1728667)) (lf 1711436585662906428)) (node (node (lf 12148121765) (lf 12214255644) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 698140415009931276) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1098992667683880972) (lf 1925315) (lf 1925315)) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 963864884029276204) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920480632667160590) (lf 1130531059885998102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 110016824881924623630630988) (lf 936857585284857894) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95668115988618) (lf 954857689941966892) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968320663) (lf 131953475846196) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1130538758749208632) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 1108015264664830060) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825377289) (lf 639043) (lf 3825377289) (lf 3825377289)) (node (lf 4228243487) (lf 123159664394326) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 114359275798536) (lf 16980386013) (lf 16980386013)) (lf 16913268928)) (node (node (lf 12282355879) (lf 138546787237916) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 972862741059141644) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 972891878251495438) (lf 6778560549) (lf 6778560549)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 7822230230848925761582) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130533259848810532) (lf 14430150867) (lf 14430150867)) (node (lf 139104127393965) (lf 127557308317744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 918841538447507508) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 123157516910646) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 1130522267014070342) (lf 53332287348809) (lf 53332287348809)) (lf 139104664576213)) (node (node (lf 1269899) (lf 16107044931) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 137998238859272) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 972885277557686280) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 127555698213028) (lf 94568603549726) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906181) (lf 738675560569667598) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 1071938082557001748) (lf 7047274535) (lf 7047274535)) (lf 3162443))) (node (node (node (lf 11476787339) (lf 94568939094044) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 7896125293534955274286) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 1107976778201088038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449731119) (lf 1107999869891428408) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 105558351306816) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466539) (lf 8855392028460266979400) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 138004682899566) (lf 761939) (lf 761939)) (lf 7986798679)) (node (node (lf 15033958558) (lf 11543085084) (lf 15033958558) (lf 15033958558)) (node (lf 97926090784102505085681668) (lf 16846028808) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843417) (lf 5534689831825006821388) (lf 1843417) (lf 1843417)) (lf 3391773)) (node (node (lf 59926672416781) (lf 123155906297886) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 936839992024809494) (lf 15503777959) (lf 15503777959)) (lf 3424599))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 7822203208151649861676) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 1107970730014720014) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282160193960349040712) (lf 7969822184643240591382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5167489035) (lf 5235040284) (lf 5167489035) (lf 5167489035)) (node (lf 134702591025301) (lf 1008901980485697582) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 138001863180336) (lf 134705007239381) (lf 134705007239381)) (node (lf 1080995317913796782) (lf 972891881875374148) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 116560313360516) (lf 1080969474624847936) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056347) (lf 138551887888456) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 1130534362850115672) (lf 1827037) (lf 1827037)) (lf 135805189939383)) (node (node (lf 352291) (lf 1080959575597105180) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 129752774836232) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 936838891842076684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 105564659515436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 1130494776001740822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 1044949473765949476) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 1134996726899245086) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 9298059832039456702516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 882806692436803640) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194321) (lf 8707836089169320017990) (lf 16175194321) (lf 16175194321))) (node (node (lf 963857191810515078) (lf 112155421147203) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 1080981565829988430) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 114358738862088) (lf 6510321741) (lf 6510321741)) (lf 9335178535360133824700)) (node (node (lf 15369281669) (lf 13422362652) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 1130494775330652172) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 936838891976294414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3178869) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 8855392013067104190508) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579145) (lf 1130538756467507222) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639757) (lf 1098992669428711462) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288457225) (lf 11544059948) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 972885282054144068) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309182643) (lf 9076870070726705397868) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056275651919880) (lf 14228676692) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575583) (lf 138553498501216) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 114360349671432) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 15503515783) (lf 1135023662652096540) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1130533258238197772) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 8781623034677966864398) (lf 16443613413) (lf 16443613413)) (lf 3506497))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 7527091332868290822190) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1130504672680280102) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 1062968266563715120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 112163071557696) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 1130537660177088582) (lf 5973385289) (lf 5973385289)) (lf 139104664330421)) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 91269867290632) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 118761215164424) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457297)) (node (node (lf 11745468587) (lf 7379517371482252951582) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 828747553117241358) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 936857584076898324) (lf 7986798631) (lf 7986798631)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 7379508371979579588652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 1130494775867523092) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 936857584211116054) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 131948912074780) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 117659421818926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 16846028848) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 1098992671441977412) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 13087801408) (lf 3691241495) (lf 3691241495)) (node (lf 4362575901) (lf 116561923440716) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1130534364192292972) (lf 1810587) (lf 1810587)) (lf 1112522164304265398)) (node (node (lf 1400995) (lf 1080962874132037660) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 134150821412872) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 972854491231944716) (lf 1876163) (lf 1876163)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 105015105872015) (lf 109962706092076) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 1130504671606538262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930667) (lf 1107999868549251108) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301985295) (lf 864785697394393132) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 963869282075787316) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 138002669436984) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175145169) (lf 1044953874765250648) (lf 16175145169) (lf 16175145169))) (node (node (lf 7896026205551422750854) (lf 1080976073842098252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 16107044942) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 114359141564424) (lf 8389369941) (lf 8389369941)) (lf 210014103650366)) (node (node (lf 8412526040113556504708) (lf 1008918473160097820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1130504670935449612) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 972855590743572494) (lf 7047258181) (lf 7047258181)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3162487) (lf 2617319431) (lf 2617319431)) (node (lf 7583834161) (lf 8855446056262632734764) (lf 7583834161) (lf 7583834161)) (node (lf 131955422757064) (lf 882795697320525860) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057823917) (lf 114361557778480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 149536802717708) (lf 900815593925050414) (lf 149536802717708) (lf 149536802717708)) (node (lf 4362543159) (lf 112162400469046) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 1071964473856475204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329415221)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 138001057775643) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 114361557778440) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 12416508069) (lf 1080987063388209180) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125765) (lf 1130537656284774412) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 936831195797438484) (lf 16443547813) (lf 16443547813)) (lf 3195205))) (node (node (node (lf 4899020807) (lf 3441023) (lf 4899020807) (lf 4899020807)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 114360350629926) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211023) (lf 936856486981173304) (lf 7584211023) (lf 7584211023))) (node (node (lf 3557007381) (lf 900827140072210486) (lf 3557007381) (lf 3557007381)) (node (lf 1548459) (lf 123158187999296) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 118761215713368) (lf 123709622509769) (lf 123709622509769)) (lf 1135041812513849524)) (node (node (lf 10671546511) (lf 10603446300) (lf 10671546511) (lf 10671546511)) (node (lf 1614019) (lf 101165472088072) (lf 1614019) (lf 1614019)) (node (lf 15101321433) (lf 134154378182664) (lf 15101321433) (lf 15101321433)) (lf 3424531)) (node (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 891797947900542990) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 9076861015148939018260) (lf 15638257863) (lf 15638257863)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 7527091331768779194412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 882790749048438804) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 114360215535652) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 1597468) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 138004279394352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 9076861041537218084932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488019) (lf 963880282359513160) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 8855446073854818779212) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1130538762238869612) (lf 1826971) (lf 1826971)) (lf 2056435)) (node (node (lf 10773348923200854310916) (lf 954863182198259740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 698136016963354636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 972891878117277708) (lf 1892547) (lf 1892547)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 112161729380396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 114359612391446) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 114360349753382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 8855401024664405458996) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653084887) (lf 1071957876786708536) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852679219) (lf 1108004269548552280) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825393673) (lf 116561319460942) (lf 3825393673) (lf 3825393673)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 82466593488904) (lf 8389369885) (lf 8389369885)) (lf 16175079617)) (node (node (lf 10847144907794593103878) (lf 116553870327836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 936856484162600974) (lf 7315693605) (lf 7315693605)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 7717969971) (lf 138550008840236) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 114360216412196) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 114362497417264) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 8855401025763917086774) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 114362498113606) (lf 1777753) (lf 1777753)) (lf 13724936101522781798484)) (node (node (lf 221195) (lf 15033983072) (lf 221195) (lf 221195)) (node (lf 1441187619047669808) (lf 85221546491912) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6375989279) (lf 1071957873766367240) (lf 6375989279) (lf 6375989279)) (lf 3449251)) (node (node (lf 12349391012) (lf 7527046288075924013086) (lf 12349391012) (lf 12349391012)) (node (lf 128107668906183) (lf 698139315632504846) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 9002749779680795328532) (lf 7449944167) (lf 7449944167)) (lf 3211591))) (node (node (node (lf 9597722763) (lf 116561319460899) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 900815588220796974) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045637) (lf 1071947981182058534) (lf 64327672045637) (lf 64327672045637)) (node (lf 7449960495) (lf 1062963873617641528) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 9298077857433082495048) (lf 1564843) (lf 1564843)) (node (lf 123159866687688) (lf 129756331991148) (lf 123159866687688) (lf 123159866687688)) (lf 2023543)) (node (node (lf 15101075615) (lf 864785690750451740) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 108862053597192) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 1108015258624950280) (lf 1843421) (lf 1843421)) (lf 3490073)) (node (node (lf 59926672416811) (lf 10603839518) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 972862741193359374) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 7969732112650693017622) (lf 16040911015) (lf 16040911015)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 9297978762848117375020) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 138002669142036) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164705535279146) (lf 936857585150640164) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112161729912964) (lf 878307491057238046) (lf 112161729912964) (lf 112161729912964)) (node (lf 65424767508503) (lf 7527136372163099492404) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 138004682096688) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 1071971073811923014) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532423) (lf 13422362659) (lf 118208171532423) (lf 118208171532423)) (node (lf 95509714830349899516968988) (lf 138552156323916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2056395) (lf 666609712007053320) (lf 2056395) (lf 2056395)) (lf 1711436585126035516)) (node (node (lf 11611185285) (lf 918839882200645660) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 1130485979237498892) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 8707836057283482812428) (lf 1925283) (lf 1925283)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 1008900880974069804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 1062934734277804054) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824881924623630630956) (lf 7969885243834116915238) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95668115988614) (lf 954870334929666092) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 9298239976024551850036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 891820488761327684) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 1099009164921700462) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972860937) (lf 1597518) (lf 5972860937) (lf 5972860937)) (node (lf 516143) (lf 131955757547606) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 972859988789870600) (lf 14832804045) (lf 14832804045)) (lf 138554573062336)) (node (node (lf 11745419399) (lf 963886874261880860) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 1130522263121756172) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 1044949472289554446) (lf 15906709733) (lf 15906709733)) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 7896017207143898185774) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1130534359360454692) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368016167116) (lf 129756331606064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 98961281417251) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 131953610063926) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 1130531063107223622) (lf 6510288983) (lf 6510288983)) (lf 139104664576181)) (node (node (lf 10478020865789331144716) (lf 16107724912) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559225) (lf 85222083428360) (lf 12953559225) (lf 12953559225)) (node (lf 14967038111) (lf 1044942872669356040) (lf 14967038111) (lf 14967038111)) (lf 3358987)) (node (node (lf 15570763942) (lf 9297933719155262193694) (lf 15570763942) (lf 15570763942)) (node (lf 128107668971721) (lf 747682759824424974) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 936849887495389204) (lf 7986864231) (lf 7986864231)) (lf 3244363))) (node (node (node (lf 13624270987) (lf 107213926793244) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 8265060175009817395246) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 1130538757541249062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 9076861034940148318264) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116558232961156) (lf 107215269249088) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466523) (lf 116561655005256) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 138005085552756) (lf 761931) (lf 761931)) (lf 7986798647)) (node (node (lf 1835200) (lf 864786790262095900) (lf 1835200) (lf 1835200)) (node (lf 97926681079912863791333380) (lf 118757658394632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843409) (lf 666609713886167052) (lf 1843409) (lf 1843409)) (lf 3440925)) (node (node (lf 59926403915789) (lf 131951999451166) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1062934733740933134) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 7969741119849947774998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p26879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40fe10d80c0a07b1f6481181b6a077074c71290398286386a81bc03d013d40d61b485e509420e923cac1850f2940ce0048015091a03fa818c57d09e940be2be84f6a05b04fc6ea502b9c5a11ec6ea502980ce409e09b8df4a04b002400a848f050e040a811c80d0f3140862d58608a03f166c34644b9897212cc291501d8c123eac413501b844206da80cc661202f166c375501586ce16e42388380a02705bc094501182863892269ce17018e3f246d344d189a21444269500f80d23d5a806c45d099d402e35e85cd0b4d402623983809dc70dbc7715007805e0dfc1fe80c70192369c7e68d86a00b00f47e65003854a3fda800c3b7079e18242d78e1c85eb00b40148d86858f179425483a4858b0b1417a82c6806f060c01b4ff7830a3fda7ffc185053a06e47d9860a9ffb16842ca8ffb897a0eca7fcc00d001204927fbc5dd00b206e21d6c37107591bd603183b0852b068c07d8291852a0bb4148412d89760eb2094c12d002a04a2377c0db01f919a637a858d0ddd1996334858b0cc93fd6222853b085d3fce299808d1f3a18ec10188630f3f21143cf4ff18bb618223cac7950faa06dc0578fc09fdf17440d74fed80ee02527f5c6bd0dd93fa635e85cd0dd93f9e0468d989fcb0d2c1a681cc9fc70d2415f47a181b6049a113c7a1044d3f8604689ae832f060c01981ff032d3f7e06d81029fbb01dc05b4fdb80ee0262388c7150e791c3638685950e213f660c68fd78bf607327eac3451e993f4e05d81e900ee085a7e8c2a710de1ec642a87b09f9f084410c81e9012d3f3603b80969f97057404b445f88be1b22424c85910913f2603b80b89f8f063c0f480249f8b0a740dc4fc3802e169a7e0c5e91f7f0da41d14fbd86d201741d2484b907a212a7ddc25906113ee602280fe9f6f06342fb85a68f4b21443d24fb58c0e06dc7d9c68b104d001600a80049f63079c11a4c23997609a461147f990aa1fe2361c5a70e2e1b0c2914faf87ba186a0cdc1831e6a066a42ec85d0eab1d5440885669f5b0d9c1bf4fab90ae1f527d4c183032d3e9e2f5861a9f4b1c5c35f8522806f09a42d8803703313e8e2d783c50c113e860f3807d016d027e06d80fe8137026c005809e9dd73bac2b343398a7e0e14213410f82a60ce4087816a9f3f054c19e80b102d93e0e1988f828dbb1b8c36e85a69f3b0c6c31d871e9dd70d54204c81710321f1a202c40509fe1022083c5330c663baa080c101001a041a7cdc04507291d2e00d80150abe02e23a4c0070e961d221dac06707693e662b48f978e5e3e5676f880e9f27204c3bac8550ee90ed61b884c90bf20ed27c8c5c307253e3e34a85d70c153e362d881969ed30dc47b44f8b89760eca7b1c07d045202da2c1c7030b061822002c01b0171000600280011ec53e2613083089f0f14fc2154f8584b20b027c1c31106a93b3e76789b31f0302344be4f7f81b604aa7bec36f0316011c012484d88ba148a3a7c74f109930066018c010a453dee3c788289ef3174402383969eef20343e84f7582de04947b9c01b016d1e3e42c878e9ee305bc05e4f6f8d7a1c3a7b6c3d51ed717bc7b04f69897a0f4c1d94f6781ba0c227b2c0db10e3010c14481028f2705bc43847538ea61e4a040c15d01013d8e2d786091e5a0e021d7c371075d3d861b883b09ebf17f411b4f5786e23d5a7a7c19f00491e1e7a787869ebb19ac11d4f5b8b96198a438c0b9003604923f7c8710fdd3d6631086829eaf17f41d84f55831a07327a9c0e102493d4606d81249e9f21ac4074f4d83ce08ea7a5c53f09293d261b883b49e8f3cdc2b44f4586e217f41da4f43831a17f40e64f418a7611142134f3f88ba126a3f5c86b0fd520e642888389e7b1af43754f3b90b21f3a3fdc86b0ff53ce63be88108f3b217c3ce4f379dd220423ffc8190ffd1d5e3ab87fc9e6b1f4440687909e67150c2164f3186463c3a797c7ab10aa1dfa796c7cf10b220a2795c15902ba02e2794c6210cc1210e42186989e4f1eac42a88609e4b17cc3414f2383ce08da790c5ed0c353c7e0f3865b0342084278ec5890e153c6e2ca859b0d053c662c4858b0d053c5e3ad88649e2b020c3168f0e90d317cc385484390d221ac41f47598eb2210a77cc3191df13c4e2aa866f0e513c460c7819106113c3e0f382149db319bc76c4f0d8f2a215c3e64f0b87f2148a784c715065619743934f079de20d4a782c7c10efb217c3be4f03833a0c9c10747a98f82217c3d44f0186e60dd4291440d881a148a77fc45909593bf607386cb092d3bee03383b09df314dc31a871e9def096477ac1e7064e0c22779c1510a6e058a778cee90f813bbe29b871c9dc717341cc47c98f1a1a2e42b87948d131a242c9868a817f02b477140bd817a004c05f475d8eba1f2240ec5550e5d1d1e3a3881d0b0d1e863d0872e90e3211443847a190e221143d04eed88ba125a0eec1a303b93bae34c871f10823ba642f885c9dcf1efc772c86b0f0d3b8e2ab81530cde0d04397816d1dc321cc3c5c8190f153b7e43588689dbb0c9c1084edb8b0e209c42b881c9db30cd42aa872f1daf0d5476ac86910d61efa3adc75b0f053b4e0a8808902ca033c768c77d10be1d92767c089011628da1acc5490ad10d5e1ac82dd06ad3b360a8852b061e058a2b6c3f7084915ae2b684fb0ad53b2e167832f06ad3b2631583030a45) (q (ReplayFast.packedGroup 6 0xf0c24f83a50fae21643e7818d18b2315c82584f9018e03242ad8da71b0e3c0426a806100ee00f42328024896f40bc2448c5918ae12dc2588f010a461d2c01782f51c3a12342088f9a8e9701ac2ed8369078640bc24f83a50fae21643e7904b0f690ec634b860680d7350c7138f6f0bde0dc403583b71df61e541d882a520ce38ba262c4c50e9515d603385748f2b389c70b87950b8638741b385bf1c52170471686150b520ec402781851ede420c0318da7043e06cc3cb8859103e385471785e70d6a161c30e8e2a9c2b389c3ca85c31c3a01ac1e38e151c491e567138f6f0bde0dc403583b70f2a389409c8efb9df637d23cac3b1030a013c8428e2f0bce06e43cb8859103e01ac1db8e271ede17bc30d90292106019c6fa81311baa40947fd8e2d1c3a1ad42dc83670f29421603583b71c4e3dbc2f783b31bea419e70a906687670dc403384c9076538567138f6f0bde0dc4842806a8763389c7b785ef06e201ac1db83b11c2940a670d8d431ede40a48415085876e04b224ec04f0bce1272841cf6f00d60edc7b58e26876301a41d84f998a963e627b7cf6f1a8540ce351861a8f2b161c35186a90f293dbe70f806b077a38741e08e252066389c7fd8dd51c2e04c47b78df4906f216441b50458b7211ec36d50339c3e01ac8229032a0fb07f42da840120f541166a18e1720fa389c03583bd1c3a3fec6ea81311be940ce8198e249ff7170c7fd4e2b9e3238aa821c1ed046941060b78126a0670f046a14ffb891a410a3dac57d09f1073643587b505d101ae0e6806b00c6369c7fd8d429f1717bc7c5502787fa025a035ce27039a350c0358e171edf017c571c0c71b4d1e56715861d1c5112060c2904080d7350c6fa81391c4a41140988dd5204e01ac70f8e150bd206143ca80490012005481d8e171c5e17b40648d87090240cc07e80ff1c3a0b5416c8f6f02fe41340db84eb09e2044c1228ae2a0a71af4384502783a61e52808c4a320a51e5670d8d431c3e404470d8049204e019402f8e151b4e17a48228369027a375406187951b0e215c81b87cd209541be2df86210d3a198a825d06f209542062f084371f7d414e1b485e920a641ae14d904c839b07346a1449d9f8a1ad4381906b0f35126624c8509093941fe02e907ea0eb0c8c107506d86de0e62829d0230749413e2c58686a057146428984ca89a70bbc11a41cd9c4e413c81590531c3607342698df50aea389409f8dd5007a41d48368e2ca0eb16cc2dc8e2920ea3872269c4d3205541a61b7804120d140ae70f902b1c2d41be246848f20de3872240c5a918b2315c240502b8192361c0638da7205638940a1813f0272386c6ea8df5007a05bc37782d902f140ae0648d87018e369c0e685a918b2315c8408e1b03a638548158e2f0903120470e85b91c5a1af48418dd5026237d40b784bf056204a2841c287091e1bc2840c137027a37d46ea816f007a036c04f812709d605ea13bc27f04ee0c2283fd03520463f160c28fc4a0fb03246c380c720ee369a83dc61d0c8141e61438100839b0734827d04f1b0d07360e68da71ff7031c70b45758bde0dc47fd44898aea122427c4ffb87ae3fea0e6d0770399416e0b780b8a09f032470b41cd9bea073470f84d38bde0dc409c904f1c49073626981cd1c2940ee1b482a5058e4134811d0230fb107360e68e2f1c2e40ae0c285e500a2031c0648da71b0e41e43ec880d0f3241340db8297054a086c7ba8df489a70734717818d00a2316462b8e17018e03246d38d8700ee41e43eb88590f9e40ac013802f005638746ea836f20e6009420f841101be148c0b984d2a0570da481d902b20b541e61b482c71bea41de0b78fc8a0eb0dc42df804107a241a62108396a0c3107c20885229f17170c830474b8982148a0e6ce17018e369c0e68e1f1f16389481c81391bea132415890128adf1d2c29141cd839a15bc70b502b826e04f46fa8dd501b600f482580fe8adf385402780c70192075c6d38d870ade389481585e906d2013c0c29069043606dc3cd87bd0fb60e9425187931be940ae2f48369052e0ac48268df50f36128c3de87db074915be0648d87018e369c03b85e9009e06142f68c5918ae41142408e1d0ade3dbc0db9007843602ea7b7c0c91b0e0da43cb879b10b21ef43e787db06fe0e041d283fd093e41cc7b7902a8adf0da40278297056241346fa879710b21f3c8038131007a3752240c36f0b860f7402083970732107c20884810a4612dc2b784f69f170dc42f683d71f15409e8138e1aa0e700f40638fcd1b4d07360e98e1b1c2e031c0648da71b0e07348085071807a025a0e6c5ed20e61b140c68c5918ae15f483881cd045208bc184836102fd41ce385907180ee06f405d506f8b7238b215dc05120690ad615a82bb061141b614386eea0d71ef442947d190b2207c2c3474f8e9e1f42423c847109f215c427506980ee02ea833c1391c4941960c2804f1f8b179c7e250638c42198a830c3d10c35417e1b3802f070141763108686a0870dbc8215017a02e197a82dc1d31c3541663be8788a0af07bc1845055805e4052829d01120a317bc1b8904f87ae0ec2821c045208541360c285e903711d863b08074a09711ac24683811c39412624f870ca08b009c017802b2089411e2f586a30d0d41166ea8e1d091a0dbc2e1904387ba0e62820c21f036d) (ReplayFast.packedGroup 6 0xb0a825c05f1fe540f62398ffea00f35dc80383bd00823a5a3e7c05f0f9d40ee0b78e12a07305bc02f8fc8a06340c4709503387aa1bd273fcd77026e04c473f82831bdd401e6bb83b7077a401a818c1311bdd180e3018fac806700cc0fc8fa884d300e41348198a05f016414d8830a05b15e422950298ff21f7a812c3271e1d40763c788290c0d406e01d85bd201609a480cc7d30ea60662808c05d0bd21ed2805c47310a540260e98e7ea00f3af474b85c3102d40062f590329fff16f47d48f3510a53ff62bf8452885f1ebc15344298852142c2174ff38bd201743459007036d37e632a86b09bef08c42fb8f54894737dc2518df89fdf0d2c1614fe588ce1b14072481f80b6207a7ebc69f20b93f062b387b710213ed60f785a69f673cb42c04df3855a04a2252c4a51be5180e79686029f5f124c0814f9f8ac205ea7cdc5f51e913e4629c85229f1b176c7df85af20393de629d84249eeb03e40724f6f8b5a18227b4c5b910a53d8e418902307493b4e08983a49c670bac1644e238b860e5a6fcc4a91c6537de6fb84a11bf118362398dd48c17125428c8426894b128c2528e228b0318342c0860a9d930fe40404e2f98a631542914e1b8e9a1e626eac86b0b5e00e44148f3b10a51d5602a875498af17740db486b8b5e181a42fd0231df511be35e846e90a3214471748578b920e5a42acf191f4d21463ed879b036d21162ee8ffe907b0c647694833807a37521d1c5dd07450ec62d583b08ffb17843fe482580ba4042411c31b1fe5208602f8f748f27017c3c948198e323b2240bc36f1c351e560328794901b0efc1af449d853a1272405c69320f920261b7900a900f017481d42c786d20b1a402c05d20d5200e0c18f8c9003170c7d7416382a2058a0b6c15302d906560c181948333060c0cc416582a205920b3c15102cd057e0a8815e82c305440b0437b86ce0dea1bec36706f90e0e1b3838282d7054c0b541bb830a06ea0d9c18503650e961b483a4836f06140db41b5830a06d23e5c3c518ad1e163e587848ef31f2c3bc47698f961da23dcc8190f711d1640c87448fcf206440b47bd90321f9a3bbc8190eed1d463de87508e9b20343a647d9901a1f623f2c8450fc91d9e42287668ec721543b147ab90aa1eaa3dbc85f0f6d1dae42f876a8ebf217c3af476190be1d823f1c85f0fc51eee43587ba81b321ac06c407590d601d23d6c86b0f591dbe41e876e863f20f418f43f590a20fd222dc85708b51db642b876c800f215c003461f9066187a2c3c8250b0d1fce41185868fe320842c34505901614123efc8050a091f7640385048f77200428247b9901214123dbc8030a09116e3f8845a8edf1fcc22d43f58fbe0fd23b6c7dd07e90c7e3dd831e85d31ee4174476b8f6e0ba206cc76b01b11d8e3b780d88ebf1db406c40758ebe01d23a2c76300e9001e3a280068e9b1d3400347518ea2001a7a2c7230b8e40627a1c05721013c260338ffc9df7017482642bb87820aea37ac3710de93bde0c68fe49ddf062c7f7445f8e2e117a0cbc5b7032d38be02e8fc09c5b155c7cf4e2b86de3e42714c0671ed103960ad80e48d931c5c36441f1831e07c21fdc37307f506be0c581ae872b0dbc1ca439b86de0e6a315c7190c5509960c8826488d30dd4234417582b205d2393c7150e4d389e18e8eee872f0dbc1cb439386de0e4a1d9c5f9076538960348f429c3f0dbc7bc4e1d8a863c2270dc417072d385e17e82f70581385609081bd0179316622e84ca87031a3c3414219878a0e020dcc5dd030a31640dc421384260bbc10c4df58bf23d8262bc03918ad375607e801b0129369e2fa8f609b0f188432f4d4386c61cea42cc5c920d11f561a48ef68f071e0c17488190f711e5606d87948f9f05bc05b479b8f7a1e6a3cac2bd025511e61fc842a88df17cc38443a3830a088434a8fb4870300e47d18f2d18ad0dfe01c83691052209c42c88570f9e1f541bf8381074a0e8c23c846f0a9e0fbc2828795095931667d98608825b17e409647f790be1fda62bc3670b5e402240fc369103d0bd62ec82f495c7061411281b690a70d9c1c04831830a06e2035c06b1c2d1ff60c29081044a40f22c1c5f320b9107e032818d057a3f5a17ac83110a6160a035c7fd1a860bd4571849f18ae387c035860103b601a409c8df5055a04fc6ea841f1ea1315e03583cb06d2176c02883a50fb220340a18139027e20bc70d8df51baa036c1af8e2d050e03246c3803d01f92b8e0358d4305ea18043fe81db205a04e46fa8065055a3dfa40fc4a307491ff66a1903905e91ed60c2901a85eb0bd471247958ffa215440247558bba12023a5c07b0a4515be2d785d70d2a181a25bc7550fed0d7e2d68ff085eb01ac30081e105ea37d40ed8d43055a019462c8c57018e369c0b78f751ea63d8c117830906be05e220fc16f15c50bd6035860103b6350c0988dd505ea01a42fe8f61076e0f3c70e8399097638bc2ec9001005e01ac2d78367105221643e7837f07fa03248398d86873301a47a242f59a8604c46ea804d021201ac30081db05ea0f942469031008a0dbc0c68c5918ae031c0648da71b0e018403b9073004a107c20880df0add0bd60358e1f0786176c1b48489205e127c1d287d9101a20bc25b874b004e00bc17a8e1d06de12347cd8399084216a41d88e288e9701ac70f85db06d2))) (q (q (ReplayFast.packedGroup 6 0x2ec45da803b220a2f0434b85db0776407680e8802a20b143c290836f085a07ec45b9101177217dc17886a5118618cc466872703a642045d683df16ae440e0a18bbca2030dbc20080c916e543f61b8836f21fa07f445b90ff811621fa87ec15b17622ed45d085b5039e07445d68b57178200bc1e486970bb6181c4148f3b10a611ac09e80ff173143de5e28bc921ee43ee5e48bc50b560bc418182151752056c17c815d174a08dc11088ab03f62e840c58f7d004a2ec41b88bb500ba0eec1d148ab82b6057445588a9004943de2eb85ab0d1e056c0ae818d004a0dbc1b88bb1176a0eec30388271f5643da87cc1fb174143de1b88bb507763d0c7958b96a1eb023c0b250f38c8619342d350f18e32189c29150ef831e063411a50ed8a5638d2875c44707120faa874c119023e0092873c54b02a214ac3db50e589a2135422e84f8a1c711742768494a1c307140ed50df83da08ea86ec36f06e6109286dc5272151436636f86e50b4d434e0f280af21a5435e2ca85890de143561f583e30bde3d22869c243067e19f411350d18a5642fa867c52b217e3ce42b350cd8a92432e29590bf21933ce42b450c7815a05b43c3856a8ed31da440d50c58c1e0e9c1f050c38a32144c26750c18f0e159a85fc3190112059285ece891ad20ef474d50638d42418a85dc1bd0471070e0e182c49db73b6c303423d88b2136c23f4239847a0bdc11c4f9d8a4e21747ce50b98ca2109285bc4590f7542d60de82c4a167385c11b50b188ca0392851c253061121868518860a15f0d042ac872ea0fb039c83e50ad8a661c7a7aec0a11eb942ae2998f9ca1530fbc20350a7866a210e337855510854296335872ea1471fe423f50a183923f8a846c64f0c8a169a793c3350e5921062aa908c8fff0c5c36a871c895b1ffc256450190861a642808f271081427e0ce828aa13b19c4397509b84b20a3a84cc5c920d9425e0e182bea12b3bc438f50938a3210aa709c3171c261c72848c5cd072d423e76f872ea11b19bc397508b8e460842844c19d0519420e22e84cca0fb1b2c147507787de10fa816c06100493dce338884390861cba793c7e3080d3b0e1a0872d1d7b3b840b64e7f8cfa1cba736c701167d38d607781629c273c9c1394dfb8e5e1fbc21f4df785fa08426f7c2f7042136861a2823a8907120c2914d778e021cb26a2cd3b080505163b981449a771f943c047ff8ffe21ca69ac3fb0a451dce3be877290af011442b44b5837a08d2206c067075d0136026840d00ba016c69a440d809a351402c8d3a809b013402780511bf500ce2de80328093012425a840d1aee368470981391bdd3686736908300be35dc06490771b4137be7618ebd0d4a40b26eac5e9036d12d67369083096a017c6ea44b5896a3756709840d1aee04e476183df1d7912d66bb80c920fa3682206c4b5081a38d268bc0611bed04be0b7805f1ee604ba68ac05f208110368418d771cda03246d08ebd007e103400a805f1c2639fc09880fd1bdd10368418077007e345c68a905b0172384c6ea8e7f1bde103406f80fc896b420c0c984b500c2076a25acd77096a064c841804900ee076c11880baa10f37dc1188121018141f683b9082a0e7018c6d3503b82de04ba7b4c47b1ed13d8e24f82971ec540c62e883d9102d10662e88418a04f12f47a4500b861240263608264a00f01041ca4ec78af213d2762c5b100653ab62e8804707353a5e1e98f608c531f041a941f18c5207c2726c0df08d137262d885d70d2a407401940499aee012425acda1019239b220cc04720d90dfe7968fac84d312d42578522809309a47628d7700920edc1e183cb07923af47568ec31d2e010420b84f3072a16242468e29206101261bf8d77009201340258e1320ee37221bfc2691d8a106471a85b106fe3ab47638d771cda031c1d18dc91d7a393403b80630bfa416c7b08e1307a604e476144199aee402420c8def06fe3ab40318fc91bab35dc098903a88330dfc756907d1b9200fc1b8818b00c601dc01280df1a2e345475e8fc9081b01dc04b817308321032689c22518ad13ce1e6881686ff35dc0288ec704d23b142eb8d1309e6010401e8e971bde16bc80386071baa11cc098837ea00f09a476290071d8d13ce6bb84f3201341cc6e447dd8b5e1f72279c0771aee13cc017900889e701dc27990099d2e3af420b809689e73b1c1348ec50bae16bc2798f3b10524022279c07704d23b142d784f2a013181c803c6951cd913ce8138fac84d335dc736908301923af46d0807704d20f7c76181391c260df602f905a84d335dc7368ebd019236848428e97005e420c8198ead200e0df401f803d1c6a37bc2de826920163eb476183fd0af61132134c03f1c6a002403b87cd0fa63fcc3a982691c990df66bb8e6d1d7a03246d090851d2e00bc84190331d5a401c76385e100a201dc8048e4d044206dc3cb87991e761f641d2849f012e0ff41be846b09b63b0c2bd84f2a01335dc8428e97005e40cc756900703a238d42de82690f223ddc7d683fd1f9909a62de8d77005e06647d4826703e620cc6f78269201142162e183db102f010440b47dd90a63eb42968459080e1f943ee47b58bc61ed2841d07d1b9116ee13585baa103170430d507d9aee41ce0638e6ca0d7019c7b550698b7a3eb2819c5ef206516ee2dd8198a0cf0fdc315504d84b2) (ReplayFast.packedGroup 6 0x3df45b28ec51b921e3c5c5882902ba056c7be8b650b623fc45bb838116f50ed61da880117612f262fa868290e317d47ac480181863cac5f543b58372056c0ae8f7d01922e842d8802d076a20a43c7819904ce04e409f8b9d17321f2e02286ee876b05740ad8f7d174216c47c78ff117922ed45dc8381879a369a143c41520c500ce0dc80330161041602883a4806700cc1c085af020a3cec41485810ade3e8c8208ff10d1e17542ee8287076a2ed46718ce918d6030c1578d1717dd0ed626b85170a3a05747a483b518fa133c68d8bd3210e030c60343b5876a3d6409c8c40850f3d6465b4105805e16bc0ae87cb10a640542358105175a030c09c8be720b630b2082c0c9173241e45e6403387022d5c5b780330bae17642ee8b8b17262d9c1578d1718b500ce01a85af02b6182410c882916be3cec3c78853202a00cc2358b8f16ca0a1c0218104870316bc0ad83810c1208644148f3b0f1e050c5ab8b5f006a00cc429901516ca11ac4388b8e870317542eb8ca3105220042c086210701328e2ee85db02b6057479d878f0f96050c5ab8b7716ce2d7c019818d16ca010c1b880249003050c5c546a58c423eda0dcd0330372200217ac57f02f506e681986a5192a02c40ad81591852049c0928297055a0ac463182f521f643840dc804f16d50bd628e84d70a2e132c1b88ca30bba127c0ad815d02b243f4012818b189216c40dc82f500aa1e6c5f1903f036943f61db83c5190a3234682c5c91a0930a66149032a1f70f2c5b54c29985204e45b550f982b6056425e8126a1c316bc2d88c85008e3122820c5d90c1140ce6468c1d192134362e483d91a0b10541cb49798afa0d8c0be48019902050c5b546b38d52198a352cc8d0d4a2dac5d486b31922056c28b851d02b2030c5f18143027240cc6408c2920823d4415884ca8d671a946488b6b027e3042352cc1d1919060e2df86ab07be186a058c2f106060854058880119322ea46828c851a1a011c0228c11004e1a946468c951892065c3c881ff03062dac1ec86b321c232241b48051078625e407480850e99438671490f890331a4430246b396d6056c0ac813121c2049461446a5808e312464c8ba9032e1e34345804518222dac007801102b2323487d86a5191217c46318efb02620a5c7fc8c288d4b170c6248c99032e1e342db8183182243ec64486a506d2326429085170a1e147440c8c9d0b4e18742f086b2a1f715d487cc131185134365b5804521ee3042682c8011752326405885b5080234340ff8c4900862dac6088d0521ef04fc6484d0596d6009c6828fad0f9a1a2c0218c1116d6056c0ac8131027a30a46408ff9024e073c14b84bd18c63bec6444d05876e0f241de8d0519293436287852106ee10b44008ba9193210041788303042a28da682cf6b1911329e60e8d0498ef0f4c6d3480190022d5c7958c5b818a2d6a60ec159178b15ec0bd480181923cac0638b968d4b1a9440048ab97de22ac6354ba599ae0f0467748b9983a04fc67748b582ba0564455c231018120ee41d8f771f591ace3598746913b3cac11d487d9862329c1568ff8816f013c3da40b185e20c0c10a852102b60be4287815d016202dc0c581931efa4444012842d06e221f488281fd21fa2f245d88bb5174a43ec11b869304422f0446a861916ae0ef4468487d85e20c0c10a80b702ba056c0c580250a1e14847be842d116a21fc45582f106060854287852102ba056c05b8f7d085a062c0129111032602c417c90fd046e227205bc0b105e20c0c10a815b05f2057443e8c7718b622d405b8237031a00941b788b9222a43fc5e48693118643dc3578bc09173316c43f88ab81162f1205bcc5b02ba0564455889d1a1a088c05b8bfe913b22ac0ae81590182056c0ae88b9031a00941b7889c98b7316c87c8bc498ef21f405882f106060854290815b05f2143c0ae842d06de00940c68237113622e44558c5b22022f1262dc1f903fa316a45cc8b90446087c63b48b98a42145c287851d17be0884600489b82ba0564060487d81620bc418182150a42056c17c850f02ba056464c8ba9193a312488581ff085a0dbc012818d046e318c455822501822f8a058c2f106060854290815b0a1e05740ac887d19322ea48888c4903fe442c216836f004a06342cc889b18c644240cb8c890f1a17a402e868b036e086c06088b901622f8a885cc4903fe056c0ae88b508023234642836f004a06342c8910b072d44465d48c9905e20c0c10a852102b6143c0ae818b1efa00942168c85080222dc0448884a2032e945cb8ba1043e07ec455487da20a0bc418182152202056c0ae887d03f607f45d0818b004a2ee4795859d0b2e0c0c17c8235222121f61788303042a4404882887d0a1e14842168f2b2225445e1998352916b056c0ae88b5116e009288acbb90802330a889c30302b60be40ae8159046a22ac44e80251172226c88988b4913b056445d88b7113a444e0588beb08022e5a43ec2f106060854880852102b6143c0ae836f1efa009443e9113221610ac45a808b1771444e0ae815b06de00942c885210a1e0e5c215815d02b60dbc012859f0b320be479590ef22231a9c343510f8d0e44367958234a2170f6c0ed51099ec2441e1e881daa203056c0ae818d004a4404882cbc501922e1a880c50f0a420dbc216837121fa07ec2db88b72202)) (q (ReplayFast.packedGroup 6 0x2e1c01b85bf130e0f8c5e048b5970e00dc45a898717d71a745e9c5eb1eb121462f48850930f06c40048801176122d6004803307be22d245cccc3077a335a45ac6ab0836113a455c009006600dc5c3809d20a200f445c44358cbe024c330409d8bde16fc35583d50c3500de5c382f5006e0edc42c809d07860f244c38bd3197e2f6c004803d1859053e0c5803f004900de01b809d85ea32540ac809d0012031c7e48bfa813b2e1c64c8cf2809710847e5403785ea2e1c0ae804b06e200dc013802f005a00ac6518f35029e02745eb820d00d500de02582f5086a22ac01b8bef11560dc41ce8ca3008200f46618c17027e31aa01bc2f5009610d41b888b51946010401e803f190a333c34a8036916b0bd4025843511562e1c0ad815d17d63df45eb806b19f6323463785b111692fae7958c85018e2faa5ebc5c909e522ae5c38f3500123f2a21ac04b05ea2e1c21a800900c632645eb44359156012c21a8bef97de2fcc7958bb097e72e1c5eec30305f22f725f7cb8706060be46468bdda21a346a21ac8ab0b5e0bd421a8c8d17b600fc0ed4bdb99322e1a21acf2b018e2f7c21a88b5809e0e8a455c04b06e20bd4651803f115601a418182f902b23cac11d8e2503c20b5c0bc48ab86e2328c01f803d00d222d443e88ab17af32345d8c0c717e522ae5c3841b18ee026c0f988ab018e43da455cbdd207a2fda43ecc11018e2f5a21ac5210a2e143c28e8bb0806f05646278c170b62333c2eb860710521e3c01b813110f910c60ac8fc8829f313c60b85cb041a06bc14181de80970bd4218814f0096009c0178f5f170d012e5c3815d0096025c64c8095115607cc10687d3086a01aa455c3fd11551f76106809480972e1c004803d0fba026c1fe804b1e7622ae7178f348fbb00fc01e800903e6012c3c78803018e30c2025c04b02b605643eb80c70fba176c1d2849f1e56049c5eb813117b51f767958bee809705740ac8051009e012c455414f991201445c3815d1eae2e1c0a78c00886b1d4c401414f8bb6020c0a78041007e43846428c49086a026c0f988030f1a1e447d58f771f7e0e947d683ef0a9e1f7221acb8708363232218c2f5170e10d46448c9d00a2300401384309803326464644318bb6020c5c3814f008200fc6428c49191a106c04d81f310061e343c88fab1eee10c221acb870a42145c287851d018e314c21a8c0119f63d1c64c44358bb62e1c34a84351e6a3f2c04d8027008200fc0f98c4f0b62407221ac5db00a2020c0a7802f0ade20a44138f3b1f5610c67df83a5086a10c43ee4c53970e338c66b841b1932336c04d8027007e32fc0f98c530ade3dec4014f5f9e6a3f2a7abc027005e00b46428c490842083404e4f4780123caa79ac41b0842330a769c68b1f563b4c77d4e2f8b5e3eb26e4c3cd194d346e31085f50d421a1a67bcf470e3d32de79b871e994f105470f474f8e9e411264cc41b1f9530fe04b82f497ff04343a44b87996e33dc64c8b87194e04e461f805f17fd1f263e48fa899d300ec83487d30ea63ea266dc041082e3f2a663c30305e2057404b809b007e084265bcb8719323cac5ffc0c717fd328e0ad815d031a01a4012497982b225e263ec55902d9316e2d58606985314dc18e871e97a70f241e58cc6975314dc38f4b9d82b205e25cbc78510ce1c7a5abcf2d1edd215e2fb885685eb2ea417a80c5018e2d5a17acba900660bd45ab8b9717a6017c6148b9c904b0f044124c2982b204e45e28bbc85eb2ea40ac80c905ea2dea5d4c033175230a45f180c316d530a602f8c2898830d8c0bc4c079e6a3eb2400c30305f220025e6c723171d2f0634e8fa697633cac6004bad99de0f1c661417d82b205f252ed103175900ce5e6803316f5226e7be81da900308dc44d41b9805200bc5d84033837205740ac8801006522760ac817a818310dc7b68b76806706e40198b5706060be444e889b18b502c61368a5c806706e405886210d4200cc0608bcd16ae031445a8b5a976b2ed41e083bd198d2ed665f83c719b52e8601680291741200605c8800806700cc0dc8bc101922e0a42bc6a120b90a1e2f58682818317ac18182f9221d00ce058830302b60bc40ae80330182215c5308f7d041e0a1a530c3b71b4e29841e583c9078631aa530cb7707762dca4c3cb7b0792330a060c0c110af06e45e98b7a818300cc1db81b90162261c06083cb07920f0c5308bbd17622ed420a8857180d298653086011881298629085170a1e14747178ce30b623b1434a85d70f1e20a430240c185e20c0c4c3820f00660edc0dc80b105fe2d5c5c58b650d2a07e40628b5b01822ddc1df83bb16fe2dcc2e48d0d082a01141c98b5f09162e3c149826f0d5a28424c3c033076e06e4058830302b60be40ae8f7d14c22e2c5b9869507762ddc0608b5b0476088c0ae815b03160dc4012804316be1ab44c34a6182ba056c7be818b076e06e405883c90786333c65f869506e2009406086ad14c1030618182f902ba05640608f5f0de929860218c17199e0c0c17c823b17d6088c4c3c987034603bc5304c6b998e31dc65f42878b920a1a019cbcd006531067ab81da98633cac5ee4c2d982e43e40988c30980f2e6409890f917392f4e0648bb8979b3cac0dc8801818e03245cb403380662dfc1dacc1d16f50e0634f85f31eb100ce0dc815b02ba00cc1da8b5716e6) (ReplayFast.packedGroup 6 0x305a13cc32705fa09e41074ccf8b12413a65fc1e3061132b65a18a5117c62742651c2fd05de0c0c6354c9d85fa0bbc1464c998166009264ac25d0d911d3e3a78038992314cc29b89ae991b096c0124c89864e3bd4788825d0b4d321629f838517e6124a5cbc31b0a6e2e5c5f34c818d960a4a63bc1ed004906fe0df80b5047108fe0f6823e98df01041f54c6b9e223ed41844c63807e3fb262dcf0506ad0b8e12582e298af06740ed48ab9156169c00f80ba98a709741844c4f815605b2387c58d0b121c3a5efcbdf052531267e9806307d130fe00d812a986f0e142124c31815a155c0b64c2d8db6212c3f94c1d848a3e0a60bc08d215130460f5906698031d741a948238c321ac2171c3112156208c43382e30eba0d525fdc34b06112fde193819d10a20a4a5f9c51908492fbe31990ac97d706940f04be78a6e42fa5f1cef90a6e3c5c85f4bdf85fa085a5eec2591fdd2f6e19381ab17af079c1084bd38cfe1a042d342ab87760aaa5e6c5dd18b52f062a490c6977b0eec7c64bb5867e42725d8c5ad20812eb62aa90d2974b15647614ba1862a38d25ccc32721112e4e0278d12971f00ec7ff448180aa12023b1c1550ec503660aa80d888b70db422d476f86da1dba3afc1550ebd1d160ab874480eb055c03a476182ae1d821fac36b07e91db61b5876c96e70c645b94b6f8ab22dba5afc33b16bd1f7618e87dc971700ec8344b8780ba37523ffc52f0ffd2e0e1e39054807300e47b4412d86e204b2163c05b058d10762e5841c81bb09f406e4b7f86e2328a5bbc0471ddd2dce29a90f496df0d043964b6b863a14dc3be8ee902c641f47134b678a5e03c418e816296cb06f47f14b5f8aa235da1a8c30d04960d425adc531217d1a8629a86a094c3152c2b34a5d930e169c38b825d1de9261e0e086811e4525e62a3852b0acd234e5df8bbd0a4522e62a9811102d522d6126883c90fb15342b48f99101e19ac7728fd5014205b242bc5671f2a1cb225ac349096914161f7852d0a09214617e82ed033a0842400c237047601dc81647fd864e37dc14647dd8a6e0592355c0611fb11a8604581648c1b129c3db4583833a078220ec03f041a06ba170c40f083a148a155c5db0b5e3fc40178829104e3cec7d5885309b60412154c2ab05c20aa206ec0dd20110f560278c5685f300ec2de8852829f056c0ae814e837312ec38640c18e4602c62bc8738813b00247b0404b882a197a014c02916f61f740dc802916fe0bd45c3830305f2106c400809d046a08ec0588b8300962ddc1b88ca317ae009c01e803f16e629845af8b65013611cc0f98ffe809700a40588b83170e1f7418182f9013a08ec35081b916fe0bd41df8c990082012a058cb870fba0c0c17c809d04761a843108235100200a417a841b03722dfc2df81d1210a3db4837865f16ca2dcc5bb81f300760ee47ff84711799027640087dd037200a45c3809d0b061aac2f881d11fae074c5b782f5210a2dcc5b2818d16b62dfc5b5815b02ba2e2c11180c101622ddc1dc88d32036009401e8b5e81632dbc8428b730be22dfc178850f05fe14741b88ca307aa00f48408b5f092a0a2c5c784730161160e04e818d100200a43ee8b5b03722dfc5b582f5170e2e0c2c18b8b04461a542eb87fd16ee0dc46518bd7007a2dcc5af83c50c191ff60ad815d073a0efc21b88d314ee009402083e68b07027442b8b86813b200401487dd16b606e45bf8b6b170e2d9c10f8055013a2ddc6ea87990fb221445c183bf0ffa40d45c58b930d42160a428c029170e06e45bf88010fba2d6c5b38055013a2ddc17a86ab210a2dcc1dc87fd171617ac82e409d96ce0bd45b58bd717ba2dcc5c58851013a2e0a428c5af078a0e8a400c2f5170e002464c47dd85ea2e1c7958009193200a45bd443199ae330c1dc8cee876b16f467441b980520ed20c1c05d10a1012e5b98b870836326404d8027007a00fc0f98b5f16ca00dc7ff879108f63ddc5c785c70e4600ec2de906910a60ff42359016806f00ec2de8fa88057195404b4029970e060c014802b006e012c5da88011749012e5c3802900560edc60e88b910b20bd2015c2f500520edc01b906b00520edc5c3885900562eb461b813712f232b2015cb8703063262014c18300522f6c17a40298052335c17a802b08622ec443e402b90fa018c5d84029806e22d4014802b009606e45d08b991ff6075452e404b970e060c45a802d005e1f740258c4e8fbb2e1c0c1815d0fb922d60c18b8705ea326445a82f510fa261c5d8815900c23f224c3c30305f2056411b80bd176122d617a887d170e00dc2df86210d3a22d432f8661083608340358b87083617ac34e86210d0e086c4c382311761261e5c3841b07fa01446378f351baa3c3483448b5970e0bd40c1815d012e197404a48ab80323f0a43ecc8d170e21f420d82f490fb060c0ae8c3e90030f6c6824183806e2e1c0048033008221f46428801077a0f1c6448c8d192217bc0c1480190fa20046448037170e02746464801801200cc01e887d18222e1c01b8051027a32040e98beb18c6327440087fd17c521f601b88ab1e8e074c45a813d001200cc01e887c916b031c5f348ab91562e1c01b8beb001220040638bde9157002401b8b87036222d4455898710020024019803d018e21f409f8bf6930f1aac5e948ab801200cc02088ab116a)))) (q (q (ReplayFast.packedGroup 6 0x32fa56dcb430dbe29444e8831903ee1b9c56d90e1165a3f4c87f8840a213004c0048098854318b40148345054244a48778fed18a61a9411a50ef803e004404a50a38ab20d040b550a186521b9c2a0872698fb0d0463e50878e6607da82ec39101f63d2a80bc53f085a146424d4edba02e2c0a63bc3531dce3b6a08bc2c102de048408b8c770b4616643844c77847e1c242d08c7718a508fe2cb85f3047e009282bc3a707d14146050910ea07f171c33341f78e7a0d8c0fb4fe189da1174786c3851e95047608e90a09d7b171c33041ad835a0a426c5cc010e5d32b60c7818d046d31ae85783410ab23af25e8c1c103bd294e2e586609437070411c41f783ee05fa41ec66b0e5107de0fb8b4685331c6482b41f7907a0a640fb483d8dbe32b2150d12714a507de5a3910903ee19ac15041f7a21205ec0fb8a1b13a244745e880a110792f460ac8bd09437286c8844b4588ba13b429f83850925294e1a283211fda44a411d483d8a6e20f2151c11d022e00920fbc17f0e7207dc14cc321223a0d1412c889d02f6294c147828d00860a8c3409045037a2d94160816f0242027c25a8709060a168414c42a384b20a8a529c1bd16ca0a8c160812108dd0a8e5b2816f21750a661a283211e220a3c18480f918ed07de884829903ee19ac5a382a193a22f9c56d8b2d207e1dea14cc6df1fc107de8848a53054605ec5a3911d05ea2f4419081f703c60bf4114831b15ba274456d8b2d02a22f9c2aa877b20ba073414c82a11b1507de18d82f5064244741a28add13a22b6c0a88b9717ce2d140fb877b039a094c14c8baf06112f461a2832121de08ec11c90df05fa0c1464e828f008606fc0e081a512ae009463580db01be05d482886c8968b0bd4190911d068a314c11b81c10e162f548518bd106362e5c5f381f70ef6073456dc33b15b9294e8848b4714371b2c6ea89d08eb729441268b428e57185c22942a38dbe020c190911d068a421c8938fed012a43bc00f815d03da437c3358c532256286c1268b4515b6273c786831b067605445cb877b0eb607dc76f82e90e56094c14c82a3051e0c245f480e7018e051250dca53143625ec52787dd0676444a895c6a317d62f4a629c71718a5449e01e803f0521421e04186df0d96449c843512985fa07b404a8fa3807a3e8a893c9d11baa2d1a843ca53210e25ea7f0ca5101122742603cc070331213629f884c83e33f844bd808b146501f603e81f0a24b352c6d680c31b193f860448fe0a24711942915121861a0d5288fc7750291447636f8a9314a22eb4596511b8516173c14750fd86960b02822c34b20892fee12c8bfa8f7b1ef42034cbf997e43f26bbcd77040544661a7817ea22b0cd41aa50fd86320a34147819301ce43f2889c77b1dbe210451f50fda1fa057a888c0411fd9443e2af81749de33bc41aa510d9de2389a885c53f0849442636f8a50a20b157c0908174a20717e438551018bf61c2a87fc75b10e537566ea8be6a1fb35dc10047218f0a1c82065c08901951b7e36f817e8ee73c141a9450184920cfc3388500829b1dcc0a64f478a623d1a87dc60f0d6137ee2aa8dfaa1f314c41878f4781e2058a3fec2fd04f6084236fcf47064e0b6487c819d0e2a227478886df0cb2192432e872317323274148825d1e0641c400f90fa8dbf3d1c38a832721f20b6444e8f11033a21443fe821305163cac37386df0dca00f407f802321f7169c0eb85f103c143e61a3817aa1ef03c411e50f58b2e167434150e1966e03c44e850d381160582863c31d0d4142b618e8ef2a13b0eec6b0504f8682413a84bc6a30e71423e12c82bea07f15548474f47a07e3d1c5774fef863a3fba7a3c3631e8d418e0419062a1130f9c2264f35863a14dc79a50879baa1f72390c8670e4100ae015820e9e8f2d1c4e8819d064e0c747a38b9905161b2c0738e271e2e3bca7a3c537063a0bf44288f030c5a3d1a842c6110b4d41f635487389fbb3e847ee8214a0f30bf410750518abe1c327b4c5ed0e1511a6234852281971f7476880ca8aa71e2c4398b6e822b154c1a08b5f022a3da219ec33d20a141be33e8b2a828b0c740a28ef2a0d321943ad8b66a0c71d6c3ee505d8e5a2dac436505b8f620aa2827c1e7046a3c8c050866b209e31f20d5c1ab0ff936be6c78d4d018636ba82ac3b70c1141463388c4f209f3b848575045823a425a81fc34f0e7940f62a88bb4a0670d3477a4bdb8c9e2f6a77fc4db1dfd40b603980d2a02f139c59b4edb8ab2043a37dc6fb0dfe3b6a34ec34903ce0c9c0ce82d5037a0844791869d03b13ffe19782cf06a53fbe7798e271903039c6404fd786221c727e9c9d1166e14c40b14fc38aaa1cb27dac1c1046d338e1878245066214c467181629f4f338c3504fa383460a2a7c6c72305213e0e32a82109ef70c3c3504e7f8aaa39fa618c3331861300660088749ed33b840b54f5f8a1214642164eef8efa092c7774f5d832232327abd0af1eba31f27a3c0831e6b1c7c78b87dc9e571c640f58308989f15646274f0d949e2f9c4e74eef8f820d52761c6cb173139d61e18e7482db0cf40b64e3582b6096c77a4df78a6e0c746ea8162993302d464c4dd59e2e389a6bbc79f0f01346e2238df89a2706a47e64d0589b62cda67dc6eb051d33a604587e52151338e782835499b73b9c1aa4cd7870a10a260bc5330c76) (q (ReplayFast.packedGroup 6 0x16bc2d68cd2a3c307ec7d451df80260fea6c4c1fb1b1147762d783bb1fe1476e2f585f703b547662ee860886a303c41a88f46a3af19c47cc4cf7863618d467b4fbd86463c520cdc5bd033520ee2f48fbc9017100401a883b101547561358e8ea3a71df48564c0198023c9a8e8c5390925142e28c850b09252c36523863b1619473e2ad9082896f14fc249419b83360e0a08ec015023908f62928547096e08f2776c53909d63bb25efc327033a2f7a07ac25501e91a6633783590d321d6440a51cd9ca21f1a8e5c34f22f547262f783aca38f191c83346e38cae1b8c39348618ffe1b5443051c5867e11a2876c2d70ea1434e29a90d281831ab40604a29861e28a2648c529192139fe19f8e7e86070c5487642f1860600a431682f10429470e016806a90fb0d0443e4801995a200267bc52919ed299619d8a64a3770c3c8dd514582b645120d5c5c103553e5e2a58f970acd465e1b8818d232d470626f8a4ca37f0c640b251bd85d60b0a514c319145146ee3b98164a343170c8d051b99ca6352c1de8e56a36f1df45b351b59e2e42aa0b6c0ab02d946ce89280c7018a348a8d8c013001202527ebc5fd0b4d36be7eb8e5a9af70d047cc4d299b5e46c469480c91af53f5e7eb8dbca33735748cd8d72a36303140638d24a35f14642858496a35b0ca439351ab8036003404c51a981be03fa8cfc18b233d344e19382111a2608528d3cead07c9469619a8f9894530c745144f759c4a077a230c4611ee9052e039814a890f097424351a387923a1a5fdc15917f54686020906ca333152c2b44ea5861e0592749d1991d260ef4752519f831e08428ced1991aba466e1dd8d62a3330f0c1e48e8292ff0c4488a49778c5a00a24b8c97f12ee09144b8497f8496090c4bf51978bfa43ca5dfcbbf01922e028cac6111ea9464e2e085c5051946462e1906ca31f0b6439e518d866a3bc28c5c52b0a4e14944d547fd864e1ff28c4c3630e79215e19490d90e4d11a62a5885684b7096c180825d08d145fe0c5917e9eeb096c7ba51878dd20a328c2c5290a56149c4da44878dc2117a241c4870905271e294852b0a4a271a8c1c77d02c946065738a2716e6268a8bfc18d03ad430674c8eaf0786359a0b5c54d218205aa8bec4e509d22bfa8bdc56102fd45e602f8061211d32367888c8d06113f5e0638d669de30c447788fd6a2ef13944fc51759b1e07fc70c511b9a92353409e8dda99f70a3c35e911b19f545367018d4d0262376a728c7e70ad5376626f84e5166935267288d49027e376261fc013187d0ade0ac82b702e92ea618e877d1dd21f745d48083229945ce29a8ba0a2c71b2c8b151718b9e1bb28b7c5cf0de50ade18482b722dd447e005911ea2df03848b6c6c504c9313e19f8c4e938303bc4e0516b8abe40328b4c3110e3d459e89a86bd1fa5459623185228d8717e4361501f8b2a407a8b1c0e704e545861668272a2bf3ba45f74f299e52188489c515d85a2316c5d0515b86560c228a8c07f22a145660d08212a2a314fc21691510855421630a9084a2af083c31085cb0cbd455603f83faa2a7006c00a80baa2a30e14229514f859a0a9a8a6c62d04251b0636086ec9e5f3cbc5d042538612064c1298271862a03bc1388ba0a10f0c7484346c78d8e1194132512b868a0c8c8954c77868231da8a5c1bd0692413a8a4c1bd06923c8a6c5c3351b152c46588808b1391451e1278ed8a28b1c5c1318308a287006c00680969eaf3b9476f8f569c271b5429780f31c2545060068fcca27f0684378513d848a3e9e1878fa6938303cc4e040f781ee3c5c3ff513b85a21dcc5d0506f833e024c1094a91a0de2a443378a86a0df19c483751398b121a1207ac11301e944de12f82c29c370da470d51358d7a1c2a899c535215144c62f785a6a25f116423e511f801202ea882cedf176942ce1a591049fa31af486b870a9c37017470d8b869c2f0d240de82d71c2e1e2c4398b6f215e1bdc33590b29c2f0b5c1a0855918fa05ac05081091b2312d417e8b6486a3447c3bf432f863a3642116c32f06a101f6116807c8ea306f470b90b502de12d207ac33b0e023f445af40eb81d603d43a842e785ce0802896c1c9046933a66748862a257079c78a886d0f123d5a0a2c0ef028944a62e2821299af111c66b511d9e1a146419c45d3871e174a889c537174103de18a853101ee058a87fc7c1065e0d4a78ac31d0a6e1df47748f149eaf0d047ab5087a18e3c5c5f74fd38b121bb278ac7dd1e2a1c7a779c33b108109c63bf87ab04e136463be8ee91de609b47134cbf8b821bb2390c537063a1c843ee4c07803a003c04b4adb86ea0dbc249475b95ba1c0459e42a1866a21020fbc5f70d0507c62de8c06822f05fc1b18116823b002407f4117a23a07dc0f8825902f604741948345113a0a6438a8f1105421d6c5b281bd022d1d6e194801121b21b7e147804305190a8612c81cb211e0b040b785f304710a1e14381de83e307dc44e9087223a0d1436f817b15b632fc17e825d04b6364439282a121fe07c43ad8fd2a1ff0ca438a8f110cae191c87f817321c23c040d185a70382075a87fc235047643d47db50e182e63c0464c4fd388a23632150c3290136449c32b82a09b230ca43938543013607c45a18a51049a364431b8b18997f2b6c88e834503ee0ca438a86df168629444e8824d0112) (ReplayFast.packedGroup 6 0x1ef430f40a5a3c64762043c5dd009e0f540c28c870b5e0a6c65086090b5e00bc1b388291e7638bc82f803907fa11ac60980430506040c06a8749014a021c5f2900517550a6e38b871509e5030e3a681290e32147c38b83070a2a143438a818b06de174414d80c305821b0c6528bb109e63282160c0c30bba322c2bc82c1194115e638a85ad101a181c649868f0e7215e464742c18ba21c5c38a82850de612442458c13027e324a061d1eb0bba013c4188297104e3eac3e78c9f0bea17cc6458ca520060aec6158c9305822f940618c8f20622eaa3e7cb9317ca209c7d585d106de17740278831052e0f5410d87190a3e0c1c28a850d0316208461590030226329408286c319150a6e02787b5053633f414d874d23d604a438b87150be6032468087cf12a22ec448c8bbf083a45c45e74bbf8e2e1c548b88d109233174438c8715050a06746888bcf0842199a3e7c74d0bba013c4188755053647ac2f987cf07aa086c6809003052e209c7d5883b093e30e40978bf48f9f47ac2fa8cd889e70a148b8429b809e1ed43a6875523d60f5410d85dd1232209c06484f30bea17cc14d8bf119d62edc80180770f9e30d214dd1eb0e9a17743aa804f0f6a246441380c909e617cc7d58831052e20ec14d8bbf20621c045ea4bbf8eaa342c5df8bf9200601dc8258c3a853720ec24f85dd103e04fc15d8c47184a0a6c60444f39f5617446018bcb206213cc03b8d0719ca3fcc40f805f1885246602787b523d61744023836f0e9a04a40ea87190a3e1c5c18385150a1a1c540c58951123217cc3618d0f19ca343420a8d070cce203462b91711a3124664a8804f0f6a47ac5e185f512312f0e8f585ff1b92343a4a8c697179924668f583d5043617fc35386888e9b04a40ea8b85192e1d340638bfc8e9b04a40ea8b85192e1d34064903917851d3609481d512322e141b1874d1879246609481d519e923de1418b7691df0d8c38848d58e320c1417d85f520e608d4346485fa062343410a474d8272340c2bd817e85833eac41d849f20250a6e02f80db2075060e2358fde8253077c14d851505f60c0428d818b0b8a055c0c186110bda0b0446a87150e721cec0bb81288bd31c544788739099315fc6784183831617140ab891909920a6c38c871723d6169c0c185e9076e1d3466c45e98e2e17a438484bf11a117a663682fb06020b04675829d11de050c66e83df19b1060e2f483bd10be060c47b8619124523de47b85150a361c0446a895091ef0c0417d88f691ab23c42654183860a0bec6528c7f1246186487a82371a3a08840c1866f11a9217e2f483bd0e2e1c24385849f097e0a5c633885f107517a638b8c690bd2309c66a87090e16127c25f829723fe3bec8118104984f31a417d83010dee0a7447bc2c111ed246683f84c90536062c5c285c5184e47ac48c4c2796d22db418282fb060217b42f582c1172a08dc6138b8c9233055c5bc8b690e321c5c2d38919172a2d348ff84bf0e112d362f4805d0e2e1c247b1870a92332de45b68b690e320bec18086f7053a0b045a688ef23fa186448c4b4d876e2df43a6c6af0c35055e38c871706e244c20aac15502ae2d340c2874c996b04fc6074c21828604f46104c67828631ca468c14319b9132614d82fb06022dc463388d1195247c465584c9058247ac2fa8cb90bde32cc2ea804f1da647ac2fa8cb90bde32cc2ea8caf1b92206465a51f191a232a48f58b71073a41fc65986110bda17ac6418cbd23e21e643ec82bb11e232c2468c1df16e247cc65583bd18ce0c1417d818b0b8a320c46886110c2617ac11b8cb90442060c53cc66f14f123466418c670e320c1438b82fb0b4e480411b8cb9044223440c152018d4643d28fec30505f619ac1108183046e2346468866f0c32257a8f9c7190e2e062c1b8907f19661714898507f8c02077a769c8270d1606dc5c9821b23e5132638b84c90bf21c2263cc5dd009e3b4c4134c2f88023eb2536ccdd1992341c2fa91ea92331a0c5c64825826e30f240cc5ab10310a6e18082fb057e145428d81df1ed20a6c30885eb0bde135448c8b95197a31fc6238ceb104a23c4685491985f60c0415f891914da0c1417d8237191631b46728c27853a47f2536c30505f608dc5368c2718f20a7c2548a6f0ce22b5a536c29d14da310c5378221185529b614e84a915b1246618282fb046e0c0415f8c8318ce30bc6558cb9054a12a4536429b83160c0417d82bf03be17147b487190e2e47ac2d381df05360dc418082fb057e41fc48c920124062e5467583bd19a9480e47b829d054a30ba900cb6918da0ef4634507f8c3223c638a857d0e710a6e18082fb057e0a6c5b88c2f027232c214dc5150a360dc426a829b184e31b46398c7f09420a7c478429b86e247fc14d8c47187641fc61a429b853623da48cc5150a360dc426a830105f60afc47789190e0232f463f829b188d47fe8ff8b8119ba0ef466451ffa3fe2dd41e08cc0a3ff0ee41e38b789ed31c5c7b451fba3f633c28f8cc67197247c43da51fd844229ba8fdc3c5198929b61108a6ca3f30b3c57851f78e2a1cea120ca55152a090457851f588921c428f7c71923dd47ce4108be8a3e332ac02e8c66a3df17d434651ed8be61a328f5c7190e2e062c1b785d10b4d47a6687856f1999479e1d88f6f1a2147962ed85dd18d9060e1108182a3c7))) (q (q (ReplayFast.packedGroup 6 0xbc4148f3b1c5e0ff406480c7175e3f6c5f4405181620f0c2ed805101b200bc155814916aa04f40944149821a0a24155802f0786176c028813d169604a68ee8bbd1052209c79d8fab02aa38bc082852d08b211fc1f7854f2051043638b871522e103660588cd3028604f409b8cc9183230cc2478f6481ab1c5c2fd82bd0e2502c61e185db00a201240e780b11ede209c7d581051f7e127c6548719027a04dc60c8c330f2a019406d87a1025634543a881c517da1a3421b8cd0816301240e780b10786074401782ab02aa38bc01c846d06be209c1e185db00a23eac7df83ef020a153c24f852d08d616b41b4807501aa04dc08687df0eae04a477f86b501b104a66498ec7191d036606480c701b104365a98ec716a103661f787bb0f6e1f8440787ed080e159483b862d0d2e19ac30e874712b2254c48f844b0d6103565a78cbd0a0a0b1c3bc814880eb1c5c03a40b18786176c5ab40758bf61c22024c1290e9a01246328b6901aa31a41e4807523ca31b41558c73016220a479d80d881631c544358c710d1e02c206cc0490e9a2da406a8c69079204a414d80d918f501d61e4810d18e60a6c63d807518fe2ec44148f3b01b3055423580d880eb1c5c03a410d86e20f2438c851f060e1454286818b021a31fc36185cb0b9e31d463d86971f662e0a086c3c90b5e00bc38b87150bb2410410c8829181e3cec1418155202a11ac8b78c7a81b300e46078283020103560248c71009231945b480d518e603240638ba717c2105c8028cb481ab174463883d9102e03245d340878e321a32024c74d0bba01240948b6d010e209c345810d052e3eac414829b172216b406a8b81043a2de40dc83b7078a2dd45be8ca701b106e65c8829704ae2e5435a837117023cec0c287190e2e143438a851b031606e48f585a716ea124c2e5836708e22e243e88b3b0c620dea0dcc29704ae2e545b6830505f617d411b8b8d037208841d38a7a84af1c5c881421d80ba0efc81a883b20922e5206ac74d009204a42ee8b6d010e209c345875516ba043414b80d5172a400c3c98b6283732db418282fb046e2e341108701151d04360da8efb043608845bc91ef1719035606a829705623fdc5b140d58e2e06e44348b7920222e32052c7190e2a1a3c34b8b7d00962e22043c049010e2dd42e8874d0bba1c6438a80a5204216045c4868f0cbe10545be40a58092021c5ba812916da1d342ee83b7014a18142d6829b1721029634b8b7d194e2e22043c04916da1d342ee85af23ba18243028b79076e1a5446a8b8c80eb17e425d8708809304a414d874d00ea1a2c41380870786029406a89510192177438c871523c6181c347804917622f3c10e8d1080931d3403a868b104e021c1e185dd0c0e1a3c0278129014a03541d189510f3203243ec883b093e0434024870d0be60b548f4841d1795012638c871500922f5410ec20d14a5043638c8683169a347206ad1dd190d02963a68087078601d434588270bba04a414d80a50af23282052c1290e9a01d43458827010e0f0c14d80c912a202944068bcf1232107468840a58e9a04a47f885ad1a1224640618cfe810f01d434588270f2e3cec3a685dd02521c5c38a80d5021a087427991eb014a021a086c10d043b0a6c10e8c8719262e0c650421da3c617748ec860507960f2434a8a6c82ab16bc1e4905e821b1c5c38a810d09e60292086c7170e2a13cc2ee815501b204341e68c8a82ab4154653410d81b20edc1e6895119c103662e8830505e6143428d8419102e125c10a88f681ab01d434588270e9a1774094829b01aa47ac052808701860f6416c8154810f323c66c85f5010e33f206ac129053601d434588270e9a478c06a80d90792331206cc5dd0c0e1a3c0278c8f19b20e8c4a88cfd10e233e206ac129053601d434588270f2e3cec3a685dd0e321c5406a83b707a6322c66080c912a200bc7178bb719c20ff42e5820d0ccd03568f180d50792417c235857b09f103568f18c871982235466880878d2a181203ac04f0e9a04a403a83b707960f241e18087021a0b6406a8c8719821ed406c40d5809e055464787550f6a03520aace1f23ea47da086c10d190e030c647410d8eaa1ed406a80c31982036646a8cd08187030c5bb40d599fa33648398bf48187011c18282f310bd02962d585ad1a2233fc6e48ce6810f324c3da8a6c80eb04a438b871509e6013c094874d0186021c3da87550bba20c414b83d50436029406a80751a3230148f78ce7104231e462240d5809e04a43a680c3010e032441387b50eaa0f5410d8cd117da2ecc03b80d5200630cc02f91ef1fe6330206accd10e3247b466a4075809e04a43a680c3010e029441780c910523cec41b882d23c60f5410e87550bba20c419b818505960d9c0178e2f20be00e423b846d202a05541248245048601d43e882570d6a1b34368863f01aa0fcc3a4810d0ebe10ba06ac2c1080e0ba43f4831f0f0a058203ac1290e9a030c04380a5005e20a479d9015009e478c82f846d08ee00e47178367019221241ea821d0f6a1d542ee8831030a0b2c2c283f101aa0b0431887b30db20954153900302921dc403a80d90e910a9e3a683d50252030c043821d059617740278831066e00bc12a8367019220a43da8755030a0a9c0868c790e921d843f6843d0e2a2cca160c7770e8a2ffc0a440d587e2) (ReplayFast.packedGroup 6 0xcdc18f89570a6e0dee3ee877d10220d7e15e8568866f022c044831f12ae248c29b871b0b4a16742cb858f0b420dbc49984470e86257c49f88cb06b220447de88ab11b21a1c05786731b750c7e2bf836f198a330c160421d888a0872183c77f0ff211f2174c33506a5087629d821c858f045c47242c18ae615dc78042bd8a9224fa15dcf1718510aae3be8ee9215a11ec713429b86de0dd429c829b092a0a9e36580e71bed0a6e1b7837523a108761b9836f21ba109c316821981063cd20fbc47108e637da0e3c37106de0f0474041bb88f60e0a0dcce6b0952380a0dac29d044206d20d3c5b10c0d061618d86350a521c7a0c1c5c70e463faa01ac5b50069055624a9091092d05262db91e0825f188489c865e825300ec429410d874e132a082c31d1e0e30a2081cce51a3a128468340d9991632942508c9281ab15f447740c38ac21ce2060c7150e7100d601a8c2e8163128463f40a58e2e17ec157870a810f1c541b1857f0e7d016e33e867115f1015e5be83c119e101465be83c319b101260c28e1a8073331467883b919b1000e0c286b5054a161c3cd81ba8003012400183b7201e000c000804903a22de466f83cb0792336466e80511981000e000803919b2012464581d119be000c38c871501922edc02b868f0d2e33842e5841b0cbd015e01c80010092322c00180c9176e074466f81cf1956021c38b871500ae016c2c1858110523cec0aa813708d630d4379903719ce11ec60d405b807200040018c8b01922edc01f80c71fda2fc202bc0390002000c0248c8b01922edc01f80c717e2021c0e88cdf0b5e00bc0d08fdb07fa0dfc2c040398316012402581a5034e173c2e585fd010e016c00181cf03a2143428d8057192e320c6508c9b191e029401c8e29092602c2052c7190d1e1a443418c9e80af062c024804b034a069c0d085cf0b9601a42fe808700b6000c0e781d10e32015c06180c10149030e02481d1039e000c0c5804b0b96173c02d80870bfa01a40d381a500ae209465940a5814a03642c040a5807204dc62240398b0220a479d8155007204dc23581011815015e0528cf519fe33e402b8697183e16047968038814b1c64286851b1c52124c05280b101831a3c34b86950d06343a052c0a5196502c601780a5197632c47d99014814b3f7c610408780b6000c0008049039e33046628ca90bfa04dc0a18c331c52332202dc003000201240e7818b0ba2012c6558cd900a2234202bc50d0a36036c8138fae80971c6438b83711fad000e0008049039e074438c871703162e145bc83710bfa01a48f585a70b52172c2e781a1034e2e240018e9716f9000e5b88b9116da1a5c2c088291e762dd41b385fd170211c480a8b7d06f6000c01a83fd16b2015c5c685d70095015e38c86a70d05012e335861d0fa21ad45ca804b083e04ec5b1404b860a0bec7ed823a800301240e887190e2e145428d839d00962e145b685db016200045c08057104e3eac40f8b6300b62dd41b785d123d63edc0e081c50bf62e3426580c280b7016c024804b00022e0405881d1170a176c5b68057104e3eac40f8b6300ca0e74286851b03160ddc10c83e716c2010c04385cb0b9e2e245c8849308e2029457e4087809601240e88b850bb600045c0821916c2010c5be839d06ee0f9c2d7805b01622db402b88271f56207c5b1806510523cec1b487190e2e062c0438b89014a247448d8fb70b4e2e340e285fb0c3a2b2437d8b94814b2e045c285db16da015c4138fab103e2d8c10c8b6101b62df41ce837707ce16bc3538b8d1e86202c5ae8b5900ee248c01240878d5a1c6438a8a530cbe08341fe8b59006a38ba02dc04b009207445c28b6d0e321a3c34a81f71719015e7f891dd0b0216a40528b74800302c402481d100962e142ed8b6d16fa00043ec882f07623dbc5c480c1172100060c587170e320004024804b03a22e14058805b16c6015c06a85a70046007c032837d02562d740de8f43010e2e3206ac1c1038a17dc5c680c39e8604bc5ae40578bb61c6438b849f074a015c5ae80c30b4e07143c940c3803e0df202dc0b1009207440258b850bb6016c16383a5172a127c03a4001809207440258b8501862dd42d780b10bb62db41b485cb0b9e069c0d28b891722479c4148f3b00722d8400083a5093e03545b182c700ea2e5206acf3b00722d8442480d501b62e5408186b508d61b5c1bd88530c62000c3e840018bb6016c000818316c5030e0258b7d00a301240e782f306020f6402840b1809207440258b85039e0bcc18083b707760efc5ba8b7d1702014620c848b091a0a3c061404b809601240e88c97039e32cc0638143026e33d45fe8d03187a05bc5e2404b80921c6438b85db078601441b785d11f6e02c438c87152042160434781051f1e33f40258d0e820b1c6438a8c9b0096323a058c0b1009201448f585fb038e07140e087190e2e17441b78fb70786176c4138fab020a127c0868ca5193e0b1c7a18c2b025e2f92086c3c30bb6209c7d58105093e050c09e81370192031c0868129187640c461c4129987e04ac05d80db17b104365cd8f7f173d02c6024805123d617ec38c87170ba20dbc7db83c3039e320c65c8cbd0d2a16044138fab057632c4657903101922eba028c3c30bb601240e780b100a2320c6548cbb055604340d1819d01b221ac34785e881b3)) (q (ReplayFast.packedGroup 6 0x17a44af88a5067a2362008c01100460d942f4873900620d944ab854b02b2105438a8543112e3c0429581730ad23f54407910511b1008e2f4895e802317a44af8023002219c446c4011804617a41b284150032004400f84510176370c04b8e61018a366a011c1590bd200c41918365082a16942ce858f0046004400f8fd508a224fc3378cfd21c2025c78787250cbd0dce124833f1ee50dc61a184a086df152c5da435f867e475a18fc3451e4500e605c8fd4806300c4399837106ca255c01c831f10fe2244126803121de0dcc1b784511112150c216862d0d310c7e1b289570a560d7c408877d101e3b7c018831f217e0c0c456852b0b0e22ec45f884106ea0b74073816286bf0d941af89568b0f3d1c16e83191186210445d44a185a641321ddc34111710e8e1b181e086e30d944ab852b112d0c7e46190bf112100e601c837306de43bc213854300610af665b856a813314a42b4403980720af41b88e9d06de3a2c2c38d6b077a026215ec2bd0b3a163c35942bd8b3a163c15e86670e66198a15ec0390b0e0dc41b78e9d1d163ae41dd8099922622cc008801f01323f9a01cc58700720af439984a10c3d0af601c860d074500e62c3836512ae0c7c39985d10072135c15e431f8b0e0c7a30fc8b3122618dc48e42bd92ce24cc46582bd1f39161e2c3836f06e20f8a2c3c4d70022007c04c836512ae15ac408877d0b3a163c30f866306ca255c46590d10b0e023449945878b0e3662317c61907c9187e30c860d882a16742c786b10e66199a304c3ef0c0f0cfc33e80af1bf518161b18603800207822e8c913116618ec49245cb800201ac0fd8c8e8acb0c142b245b18a5e116407988608b5f0bcc1828001041d105620a848d92ae0d962be8364882b10542d885af091916c620a86030cd6152c8d28f990ad2174447d85cb101e16c485987eb014241dc47f4603a1ea17a639980308b5f43d439984150cd616ba2e8d1a51af6227a2e5c335067623b22d8c66b101e204476f87eb0e5e1ca4172833511f6241447f83ef0c1a10e22d7c933121e149c8d245ad86763e62245c431060510be2a5848a882b43d421786a7082910be335837306de152c2d688970a563e642b482dd10221df40b281630106109c29f842e8b5b1a9c87a45ab83f60ed22d0c5af0076180a2cbc72f1daa25fa2c3c8910c6e22121d1c3a312c2233431b89348b0b0254216457986620d522b8d1831021159600082108a5b0b745f74505863207f40b244f380020c14179821089c73adc74c8e41100e3842264c13d1ba112ee295848a89430dc41b784a1217a0eec1e1c3c31ab512861b8836f1d0206ec74d416b89be04440b54031912e00c44b3448d8a52149c49a448b8aca3ce4181427184aa09c220ac543082911fe168835288ef0ca4147437586de0dd43738541093511ce7828162887b0c447ff42bf84b20b4c1a182be88633ce42b5442f806203c44a5441d866a11a21f8d0770fd61dea1d8cf950ac50d961d8836507e110561b9836f21710fc62bf859707e2163c1b8836f07c6186a1f8c36f06e20ec42bf83e0876300e449143a3874624bc31d88c2874718cc31a88b6837306e472c43378ab61332160c3451f61071e2f1902e81d707e46cf403986de0dc401c81c701d61abc16042c79ca22192160c36f06e200e419b81c79d260f041e583c71d0900e607580390d5e0b1c1b8836f05820ee41df8d5e81d7071c075419b8076066a163c37106de466a01cc36f06e20edc2cb858f0072467430d8d728073163c2cb83b706e200e41dc83c50c36359201cc3b706de35740e3803908a50b066ac83c51ac903ae6b3837106de3a1c01ac3bd1d3100c601a80310afa00e61b8836f00720b042bf843080730dc41b7857f007100c607582c700610cde1db831f8b2e163c30d42c7806a071e0e3837106de0b1a018c31f01d600c44ab41bb87924272018c36f0ad620443be8ee9076242b43ee8e27185200c404185b90c5a10a40dd87d30ea6065c035911311ba06745f388b6863f03ac1b78d5b1ca6255c2b588110efa03243ee42c79ab60ee46b041c7878e071a075c0eb12ad0aee15d90ac85570964193909e83ef46d45b940eb83ee0aac07588110efa1f740418ee9185218b485680e706de389c3659017128d03ae2b584d701d6251a155c035076e113214dc8110ad508760c381890ed507de01a821d09c60cdc2b54035806a07dc4ab421d81ee0b1a0fbc57d0aee004400f8923043a025c18f829b055607dc3c483f10746132420a8f010aba24a44508417815a31f220ac57f19dd0e8e18f840120d230a214dc011003e248c10e8097053624ac1d1808b08962ee45dd85731e010fc61b9837511a615c46cb43a3a10e25021b2c37106de112c30c83e08537248c1b284f105350e86190837b84b20b4c5b54365806a255a075c36f06ea3d2c153837a806b14dc1af83a312660c7c491836506de203c40887eb0efa3ba415590ad0fba389c61480e7010600d4365862d0f9a1f4c80b842910ee111c4a0893717c618bc0428549117e03ac3678bdf11c503ae2dc874f0e8e03ac33680a9074211021d1c31f074620441d8c77d1dd21f742008c28874714dc1af437f811635121bdc53f15b50cde8db8810863f0c7c29b895706f6020c19b831f12ae022c29b836f126624fc21485490c5a15a479b8c28866f) (ReplayFast.packedGroup 6 0x1042c190810dd6045c0bb857721c61d0c390896f133a04544e6474394062b8408a8b408c631cdc08b460383ce3c0a2e6c65d0e7112467ea8061063d09e60f3848f06420d14248827905e20c22248c1e7092215960ce8edc892312441a281e7007a123c71a85cb0d3e3c62248c345091e18b401481e70642314c01e8e350b96083431085d507aa17ac0ec448f86420c0438a871700020a342e685650b8e1bac190830100020a2c1a283050b9a083c7d1828d0aca171c07386cb00a21c6438b8715091e124407c85cb0e860f5439c81770afe180c3188df7209e229a318d04f10f5180e17d86310bd60f822e6c3210602000414580e7051a1b2c38c83050a3e1c5c38a83450c0605dc2bf87371d7a173437580fb092203e48858745010e25f46fb89df14723d5c3bd90d28b9b0c041908001051a180c2bf857d00a217348c983ea8c071c5439c832106020004145828d0e2e1c5430180fb0dd6464c0f0460386420c04000828b051a1c5c38a860301f21bac8c98bea8c070d14182860302f61d343a7c23b195a1762301c3210602464c301474d80021c6438b83d50d4607623a2c1ff0b960f5411a474380020c142b2820f0d3e172a39fc0130012025a389c539070a3d04278851909291c4629a808b237505b6199824519b605b21f8c3f10d411bee0f791c68de7105c3c383588dbb137c2b346d988ca046426746d789be25e2368c0891aee4342366c311212a0d52362c30f01123bbc8df46c38a96149442e87fe8d670cd400f46a58c5a428234cc30f08e6006234bc0e723a5124e24b87cb09251a5619a8685861614dc89d46738efa3ba48568efd0e3919b63b98f46841700b402787c91061081e103820b0611199e2f686c505f519962dd86b50f1a213c381466181de0b4462d815e8c7f018c1d746318c4217d417d461f8a4a159a306c55b18b106d62ef81b48bd3188c03d83fa8023004442b45dd80223d722edc01119190a8e00882a28bb3004464c45d5802232222e8c0111945172e00888008b6b004452e45a780221a922d2c011211916860088bd28b3b0044874458f802243ca2c3c01121b115be0088fc687ab00447db43c980221b7217dc0110b4d00960088024857b3d842c983fa856314a415e41ff807a3fb206acedf1cfd02c638b850d0e2a146c37686690b9a1252028c0b100a21c6438b80d511e2069e008917f2109035638a871700a207fc65f8001060a147c179850d0a36069c2e185bf0926084430a87390afe1094080809b01aa021c50941a78022000438c8717034d07fe00880010e321c5c17983012326069e8bf85a7025317c40eb4103859e31da06ac00101aa3134630826d18190356611826b04de3052043c001010e312c5d581ff193502c6301805180a20d8c2bf871080b700040ed405180a2323a02bc5372375014605880570002040c094805b00d633d402880d510521e3c401802d16f9035667c8cd90d2e176c0d3405b8252035438c87150b92216433086670d3e33d4008805b0d1e000438b8051116228ac87981db0baa07040d38a05105219f43c78ec5179504a6000812910b201ac0fc8bba82af1c64097c5f704621a32081c057020504a62e58cf88207000480781da810f0004081808718b9040e0fd81f9178d0356000830505e6083c42c85648163015c67a80d500021c6438a806b198a16f40818cfd0bae1a5409781290ade168441483fd0cce171c0588cfe825304a4662412f800201ac662803b03e6200c3c78829025215ba081ccc5000201ac38c87150d3e2df41e4812f03e619947948ebd07fa086c67f8b8b0f9a3cec345882907aa040a097c3c90d3e0004035803b0e321c541da880307fa1e343c7812f0cbe1a2c414821b0b8e0f5467f810397620ac206ac05700020c1417982110206314466681fb145e332c06a91fa820733e40ab81030bb21774158cd01014a31c20abc05719e9040e081812987922df2081c00100d61a5c2da803b03f64072058c129160d015e0e98056810f07f45d1405b800201aa02bc719060a0bec02b80b100b6021a058c5ef20e61a8c11a8684810f000418282f305f61c542c382370422323c67e800100d631c467c81fb04421a4c50588a90c2a055a02bc0d50e2a015c3518d4280b71abc04340578562163c38a8515060a161c08182fb046e146c26582cb00ae1cec02d80d905ae0b64058410380020c1417982110a3614542658c9f171a341c081859d078228b206cc0d90cfa19bc54640d9950a19c459340b181b20e7c2d28221016231ca2d2ca6901ea296a02dc05b14f229da02bc0110a36145426587190e2e1abc308861500ae169c48b8915119e19f4081459d8002317c0fd8d0e8b1f0ac46368ceb0bce000462a87190e2a2de4645802d009e161c67085b703f63ea43c6868b036e1ed410d904719c9161e3548d428563145428d8f690b0e0ac406a84cc8b0f1c5c2f68708825300ec79d878f02521b540cc44a188ba13ac249448d81e2058223fcc1d1dce313a20ac011042a084403b8f4e881300441a481e704b21f5471a815d05e23e8c012917922590dd617e82ef0515053e008814f00650d964bd8637139d0ba673f8ee11c5900e612591208023004424640318ac21d02011c52b14c2102400c40118ac200440bf401f861611fa00cc30f05d100460088031082a006400f80390022))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec5b38894822325942ac81111129197e09d81371a61182e480871311f104462be815306da0dac29b831d0f761edc3bd87bf10b61e248568f470e3a039c365860b21460444099911712023bb4481460ba14604d4098813306c635422ecc24511ad16f62af9082854b0c847dd420b854a082a2d2c1a10c2a07822d1c27f02e916860f382ed04be0844787803f003911de12c84768b3f0ed427f86068b3b0d6c79c91728b3314cc8cc4591861603bc2c7c77302bd161e29f8df71c4e039c43290630c15143e3238020894b0b341678aa0882b14f4393440995762cdc36a8b46803300ec00c43c986862d9485a81bd05fa1bdc41e8236876b0cfc33e8f9886b7149c8cc42ff828234b204cc7c70fce152c04c42a19dbe0a8217dc21f00aa06ca007c00f08110be600784148023003c00842a3801e0a8a11fc00f047d09fe00785d8845b003c17f41d9801e16920c8c00f0b41063e007859c831b003c2c7418b801e161a015c00f1011009600783c88043003c17d401d801e009200cc2f90b7a406200bc135027e34da007c00f045a06340c781910316005c191919f0c5a00a41ae83630ca641f40ec401782fe003e00e822d001e00ac3b5400f845a07cc2cc8591031a003c01085a30316005c0eb81db0c360edc00c86ed01fa1dac191835b233e167c13f850f08420ff41da4019831a062c0eb801905b2242a1dac51b09360ed200bc0170ed5089e19f8226876b16442d186ed001e008407e818b094a197c6eb83b51bc9005e0c7818b20ea005a3b8c10f1dce3b2a3b5c0191215143e286850f1e211d8629483588ebf18cc29983350d991d5e22e84eb099d17761a68652857306845eb41038622040a0d4c1a90bb90ace15c82b306111d5612f90b08baf20a42eb46ef801a0024095403380660c0a043c53f010d081e0008206891b14c424646eb82b240ca07ac2cd01e9175e2eb88188ccf0644333460d89d6183236cc55f0db1128629c84a08dc700f437745d18a861b8a17bc2f70ba117a620985e88097063402545b58c96304217fcbdb0b6908fe2fd823e84b70bfc12d41ab8b7e06aa2e8c3050ba11b2613086c88cc30ccc01c46538e2a456a318c08b1e6918a65d486288c430cd408243618aaa0fc2194c53322d10a0629a91ba84ff18c400b417d8a96432200ec01d0e2a08b4195827f1e2218c40be427f86ba09fc00e874084ff08b41958653233d049e1948bfa803b003c00e8127012a188404b41278e6a242c398812711260c3c375895a83030c3c3304127831e062c09383610656083a093c18f03160c94107801680671df440886d6803345fc16581271126164400780210b46006437680fd1dda00cc19a866d12910066449812705960cd400c866d0f821df44b182cb03022f9c193827f05023bb445e46038d96180a3a6c34f0e751d1629886c4806700cc2528df68a2f0b5428b46978a6e46344bf86cb0f821a5c1484743851a0a9c1454181866a0c3c0c8818b0a6e1c846408698824f224c18785990302168c3848743066a21e44b1894d0aa2049c33686950032041439087bf0b663b7c3978f270c3a1bf437c8c2c824f0634165812705891d0e449874500321efc76f87428e8b0b3c4794743929a2d7c4794721a21a0d4a336c30f0cd91bae76c893a8c07039c7764223844a088c71b45cb8a961cba116d17f0596172c375822d0c051476044815e845b039c46388f3061a08b43e0877d0a3a057c449461f89ca187a301c6eb22fe180c2e582cb0322062c390832905261b9c46388f3128608b43e0877d21f2224a390c96322fe0b2c2e586eb118e23cc11687c10efa2f9c44946eb802e242a301c5cb22fe005c16d45cb802e172c48544a5894a180c47045cba2fe0b54463824b11d2003c010801d012a147444980fd01de35fa1b0c5cb120e0934457401786ba005a043c447186d005e1b08017118e003c00e8095010e18b45cb889286c3005c38a8962802f0d840c78191002e0c2232fc963006723a436a8942802f003c00b801d012a00ca318c18f03220c8c8cf89770611188632e832b233d167e2cf8591031e062c603865f042d00ae191800f031e062c00e802b233d180e077888a824f063400b80210322049c87e812a8b97092c12788c08b8f2ea487f44e38e02138a2c9c2551c25129607880f31101128e25184a51c4115c618a913a8a3b224c04488c689c709548a740359d0e138c01a8d668a2f06f47c24435a24a46cc69380c91af109e621a832105fe09e484f448f8a2e1474265857d113910d624783451dea10d4428449185ba15c2241c4831a7a381409e8dce8907120c69781371bbd120e09981311a9d10d63018345091e0c847888279041a0a442e384350c8a16d221ac345064209e4301820d05221c8c0f38c530b8e123c31885610b4e10d471a85cb01261bac2358041092207cc32f85930c46160c84083b71f9205bc0b98451090618840358b8f1bc604c46ad46218ac211440358e111c0a373c80d8e0a886b083414885c70e463c4471a86210d3e10d42ec817a8b4f08ec2d382348c63180c13c86310e4208347c64721868a123c4288ef48c630d142478ef510a2180c1a281e7091e09e471a820d0522171c31880930c96172c8ed85d48c6309e4301820d0522171c365862d0c62020c1a2848f0faa079c1908c531c6a197c2c986210b96) (q (ReplayFast.packedGroup 6 0x171e18a81648b2f0c7429b863319d22fba22dc7e920f50cc629485691e6e42aa123c9cb01b327241af898481ab2d0406a80d9149a091c125897e852701cc06642478f821df45f389cc81ab0ed406c80d5048e0d3c22d817906920c440ac91490cd62734149824f0662195427986950ec215543af8d8a86630c4459383350aaa1a543978d8b156e21b416583270ef10a4e29b815922ba0a4c3e58aaf066a15542cb4293866a14dc8ae831106aa3bc43e086cb0efa43e485680e706622adc19387d504b20a4a198c31106621f2402887d51db22aba22dc0d9069e05e422d866b01b2035412383350622179412786290f9618e429b8571155e171c54c46399372171c4cc45e581aa091c22d866b01b20cd418883550f7e3b7c2f287cb0c7214dc2b8881d155d18e640e89b88c532c9c56b85c7859e15546c5445b81b20d3c0bc80d9076a0354123833506220d3431c824f1e46171c2248df908b627340e886288b8f0c4456b89cb059e171c29b8571033a2ada31cc3b501aa091c1a680d9066a0c442f2835508921f046fc8f2303a22ea44e645e58e9a0362236c5b308971b6c42587c685031c5c7c4424781b2091c1a78178848f035406c8247069a05644e683350a6e15c43b08b150aaa14dc2b881511ef6022c38883ef0ef61e043c28f35059e3b7c3f587bb0fca219c31c85e51e4e1ae42018e270e0611b4225424781aa0d3406c81e7048e093c1408b131396022c34a8f35156e18b46894247848e0cd44bf8fa70f7e2c4c1508b088ebf116c3ea8ab88503093c11a8b13139606f4045833515ae0b3c1404247935a1d7c4e5411189f6091a06ac0d501b204441da46418c821fa641c87de8223044454743319db22c82088c9cd183a1f043be90ad01ce14dc752808321f209141988ef10d961b34316853b0afe10ac59a857d235d035606a80d88007044400140078222001a3efc1110fe11f4608887d08f8f04443f9474782221d1a3a4c1110e9103563e383110fbe29f45848331048a0d5406a87be8fbf1a6454747c7930a26b430489b888b70b3c56c40d9876a2bb439b83b50fbe036459f817717c61f1c22d89d88f8f44ac4fd445b817e116a06cc7df076a05dc05e868901b227ec3e38c7d0f120d8c2be877d1b6a371c0a090ac81a301cc06847e783ca090c10147df876a1cdc4e587df12da02fc4dc47df82ee0ed23ecd0770ed61fb416e915e8f9f0d340ba47cb869a056432a832703ce2f6c8128c5309e6024c0c88e350e9d1f2622284f1067114b6319853321521f843f28edf10c614b442047c7815602b454247bd84be09fa149c0010525179633c87290bca10e21dac3b502fd1ed619885708ec32abc116c327045a06743228bd6876b0ed459e445b88b626e21dac3b50ec22d023d0ca4d03ee2c523b0c9cd0f2a0c8c78a88110ec11e5659490cd14991db61c284f7235d116e5938be314790ed65a087390f2a2a3c0f985290a9615a44088ee90efa203c76f868f067e0ed47cc872d0cee26e40a890c70fba2d9c8568e271852021407485b30d6a190441a876d08b61eea3cac54b0f2a26148658a088f2b14a42a583b50f2a432c51e47958a521e523ccc54b0ad220443be87a106be1e623d0cab70606272a3ccc9850606297a3cac3b513711c7e38f871c8f0f3c54408477984b22daa3b0c76116511dde0ec85a08e870c9c0ce82590e85091e19a82471dae2ed221ec7c108791dce0f39149096a19ac050907681c30384032812a8eaf14dc3bd885b0a0a30a204cc09912fd085e0f3821686db0e2486a436b861e3ffa088c1110a962254295836d06d6439c389c8110ad11b7e36f82a28d330cc489e46978aa2362a305c55f031e05d2221c7ef0885180e2a4843a82c71b2c70e411192aa058c088890c8bb30fdc01045879dd21df485686031c4d0da62ad8756860f1b9c70e416386d2058c49088950e62259434c8537129e176418384e712890da64ae83691279142e1d683af0b1200241cb444b908e1b6a1bfc5f90de90c1e183889486cf093c7d3416386ce112c2858163088a24b41bf888e8a170d9c22281630a16249c1bf88868a17058c1b4c33506d10d9e28583671132058c398888f066a0da444343678a1625940b1830f0e6225741278ed912790c1e4a2836706da14c4078830721f1142e34b889509e2135c305894486d321043f7836886730e142c386cb190a142c316821906711a6629b83350d8a0544188836d06d615443dd877b0f7e216c85687dd06a6307438e9169010609b446b862d1192409447546978d2e15443b98699112a25140a887128ee71a5c0b188950aa20db41b581510a6e1eec3bd8f7b215a1f7449880e70106447234bc94f0d2e1a6444a8151128a1c4c2aa893c8d3314dc297888c8d2f1a5c29b88948d2f058c1a7871b0e7622542ecc3350d8a1a5434c82cb059e232447588f5033a1a742ec86968d330cd418886990c061c8238fc6cb0e3e18b4642460b8a6e0d9c1b680f1060e2d9a0b1c163022305dc08888a282c71dcc48888fd110615541b3836d06d6054429b87bb0fc2058c3bb88f882c714dc1b6836b02a21eec3bd83fd063a14dc3ee81630106039c078860a86d315541b4836b0cde10e23bbc08b08051dce39a890c86ff0d9c1b58f7b0a6a0dfa088c1110e620d041b5893d015a25743b5c66f1bf51c4e1b6836b0f76) (ReplayFast.packedGroup 6 0x184c1f340ab8ac21274055410f8a821c143838639104e1c9c15a81eb004902ae102917b06ba21ac1918561025213b41ec81b50e66169430c83a303be160c0008e25083e13442de86f70156153408789e0815720bc0558ba4883f389422e841f00ca123c2658f5510ce141c2ca8f510dda125a0dac3d906ba0c8c22884351f961ce438a85410d1206d4838873f10c6006c0f4819d041a0c248048726836b1504276845d092e125439181b507d2184c012913503d640ac31541b59c4a3e2c0ef41298ac211348bd856110ca45ec21a886b025221747e585a5072e1ccc3478051040a0d74191834f03e615840bd873f012e04640f48309036a160c3548564836b042404186e30d8209948b684990b2a166c78484d71eaa1a342b5881110261dd435c91b910ee09443d1868b00e6052c6b68d47036a35c243bc0731ada08846a3485d8012067c1d1919503ad04a6102917b06ba21ac2b08129113a1154028845d0e7215040bd855f10ee148a094c009033e223409483a287b300240cf8862840b2214102888f088e45ec2b0886111220f641ef83a3033e1ce432e8f3307f22172448c56122f622144308205111e111c1ae83231a521e64448865d20de08542cf81e9152a182c05f91769123111c39c488f910a45ec2b0886109f245f469448858ac2127444242c385fa07ac161888b8e0a0082364c4630d91219e2af8866910b45ec4428733040a1abc43585610746077c2c18ead1c4a4224343c4d70d0d22162b084510409219e08c856f056d218e1d181d70c263d52102d17b0ac2218c10244258e7238742a1865d1dc610942b685190a260e6c26a87050e0e008484081a10745217e712888a903b0f5c7ba46b98d721df440e4703858a0b0c2f881d105fa098431c82108d731df43ee89a68737403c44542058ac21274102856109f20e6c30c917b10d63dd421746878d721c0c361874c8737158424e856122f621942b0917b10d6081421a873f097a13e426b842f0c263d540eb819d23160e6a217d1a707450e6e442842f110508168bd8561040a0e6c32a906f10be10d21cdc561093a10d4102886b111e18647ba839a840b45ec2b0886304090ade15b851b0995081644784351b5e08141cdc3e307d2010430b839a840b1584102849da16605ea1acc11b0ea908161d483a70ac222748bd843506ba21ac1918e2503be075c7c58001033a081418488651c4a1e6424f8f5302320994804918b0b360d64343880f1dbe167c54a8f130cde127475f847110cd223e8be8dae911b3d54413488b904e17bc0ef46c98e0a1b22413c1df104e075a444c1df03ae171480048878ade0be2442c98906be274a441cabd06be298a440c3c7171d21fe268846310d11d2e2a280971f961d2a40fcf31103e0842414c8291cd121ee83584ca90f301840ef48778c1601ec21a474f9e3e079c0ef81e1046207040cf874f0b6a451401042ffa23635240a182fe90e305bc0bd486b86c645ea433c5ad14d521960bd835d221d056e0ad8f6690c710d4430c09310bf024442ec17b06ba182a42dc19d193a3c0a42cc17b02de45aa379ce251fb21342363cde91ace04c4708451b8a361b1c184454d8a52149c541410f8a9a15a44078ee5021e1bcc534485788c61b1c795802090a702bc05589f690a309540779160878b0f2c1e28d5a909f1ab486281d8909703fc24148498a122fca423cc53004120f634f8da70e7e08523f6c6e90fd920ee2a1801090733b5460e4579848a15e241bcb45054e3f82417c9f70b3e2782416c52b0a4a2682414cddb08f63952413c5c50c3517760f385dc904b2b9c04589a2903f00fc7e6481d95ee26a48b98aa69033056c8914801a23e20041f1449d9d1e38ec6ad849d1cdd1a466b48d6d0d2235aa131c263216120363139154894b20342528ac4902f093c1228a94901b129440641238246046c00e480d85a22a6a405c2cf15c1196e5508af30daa2baa325c65b0c960082404c7070bfd200e2b7806309a120061cd8ead0b86172462443c3874e184c1f041bba17a06ec1e18e808fff0cd419f8a648b470d342d147f18ad61da406942bd857a148a3f7d0f10b691fb61c784b68fd3403c8398f228f331394592479583ce083a3a6ca970b3e2cca381ca630db7167c55846b99516167c59245c787da020c0404593859a164a218c75f01aa1cd406cc0d91679091e37b90ec81b303643ca89cc81b31d7c1b180d904f2035439a8325167a091c32e8f0f01062734295919910221df42e38ab8848f273438187f1162903663af836306ba03543998735064a227412380d9167a1d34295879881b3387432e8715022e42843fe876106121f2404182050fde039c06c852b0862058206cc9cb0db60362123c0d50ebe1ccc39a87ed167a1ae412387e906b61fc6408877d22e62ae23f6c0d50ebe1cd439987ed06c60c9408b86b9048e1fc43f9c19d0fdd1fc63af80d50e6a045c35c80e702fa05823f7c37521160a423f6cb110d72091c04587e996260d7c53e47c9833a3c0c109872319391e162f581de8ef3365c72d80c51b791d866ec8b3c8ebf03540bf8731167e2bb412789cd061e3b6459440e181c208d23a6c9850b3e26e2381c35b16291b6e29289be8d7314ac29389ac8c7319643248020865f0c44197911688b716cc22d46299e6e0d622ccd0c71e7216622f2d05b10dd))) (q (q (ReplayFast.packedGroup 6 0xdc2111c4e5149108864be859914ad087e10f82231b5a08846d541ad8dd203ec0d6449d8c6618dc4ef449781f203ec00e449583163252247c989219a283217fc2ff1515087e7308e45043e370a02cc2d10b21000e02c800289070c5442842a586860a9222ac4db0b610f6619d83d8889b012c218442f83ce12d2212c3490a2d107e16c866887cf0c3c39040038bce000a11ec4df04790f6608984e287a30c64368400f864e003a1cdc311061e26d21aec19d17510bfe1af8b3885eb13944e242418482205c1248a7480bf079c02f42b789da4032159c02905660bc214dc5ef0995082e2f3820a84a32cbc33e8a94842b3fa48714205840a1342056c853151202b44f0420d8c2a00820e4cde30262382a0a7c343050103767c9814a80bf072410a814f0611012e8bd805f0ac2012c1628f3109e60374049834503ce0c8c44e886102f61ef418440dd809645ec02f8561058a3cc40f3832304220d141b1886102f603740e8874e81bb012c8bd805f03ce1584162834506460844798809306c62274430827902f605bc2af851b09e609fc0ad914501ba0c7c78f819081bb1ce470e85430b9e1bc43f78fe100421fa48728f2117a1012e2b0917b00be012c15a81e706460d14140817b06c642cc090826500c2076420f406183960182025c56102f645ec191805f056a079c1a2836304f2146c2b0855f01ba3f5418f80b302de012c180826504a21ce432786450d520a6c10683a285370d140f383230f2a067c13f9145130e0082132c1e70646207a128c7250c9234d2025c34503ce0c8c32983090e721c5c279864f2202012c26a40dda2f6157c191805f056a079c1a2836304f2146c2b080dd101a0944180852304ca1a7c40f42658e723c6c39282f484a30d140f3865306ba1a0439c40dda2f6157c191805f056a079c1a2836304f2146c10d834f03e6158416081750bee04641ae830104ca163478d868f0e661a7c35386a31e620844371803f0e960a6c1db84ed01ba160441587a504a20bfa14dd17b00be0c8c0f3869f04223cc401f80830e661a8c353855f056a0d1441e8397056e06ec26b86b905350d761a281e706460a6418486830d3e13ca17ac26522823cc2162c6550b990ad601482f5056718b4663421584c2072c3bb420f83920b020f5c5bf225106ae1d385ed09a1068623182e0830704dc70841298b1a3c72087cdb31c9e031c6a740dd9cba35a40638dbe815715ac3b480cc80c31c1c162405f815602f42b0917b10d602ac02f80dd113a0c8c0b7806109da186442c88790746077c8a9911f0ade000415a86f280c302ac0b7917b10d6158402f80dd0646043c32a906f22a6221c030887903ae1abc0ce8182821f02ac0b7917b10d6158402f80dd0b4a22741ae8323021e454c88f8fcd0565043e8bd856110d602ac02f80dd0e6605bc2af85a510ba3f342269153021e4394094885b030703f4241410f80c638947b581de81bb060c05e889d08ba0c8c2af816f01ba13b45a28859099a1af42fc9153223e018c325888681bb0374087839b21c9060e05e889d08ba0d74191855f02de06ac27684cd10b2018c8a9911f110e15bc7e6820f1e06081c07e818322da12641e881a0835705bc2af889d06ba0c8c06e81a1021e1c0c39c410f80a2043c39c41a182de0d7419183a303be067c0d081c51f9a085206ec85f03d6439202fc0ab22f621ac2b081ab0646227406e865509e641bc1ec805f02f60f9c30c88790b06221c080875487cf0c8c06e865509e622741ec805f20de16948a9888700c221e48228889058a16d433343d981ba0f6427c86191a36345c0ef43d99042037432a906f064602f42af9153110e018c43c82c389a21334308820588c61c2a06ec0bd040a0374191812122a6447c39c86890cba16d4443806110f2411416286170ccd081606e817b02421ce432e906f08a6109206ec0bd040a0f64410889d06ba0c8c2af915301fe037440e87391c3a1fcc80490d7226a194c26a856f10ae185c43c40dd8e7238743f98fd110060372102c4f9040906ae0d580ab22f60d7443583230ac222741f385a50c3221e41d181df000210bc02f81c505860a0418481d904be0be2217d17b03560f9c30c886b0b06077c05588790e66208434386f287cf15840d580ab22f621ac1f380bd113a0d74191855f0242114488f8fcd08aa23c421786130c2e08561618281083e0852217d11f22a60d741918879085e02ec2b784af074e01fc17c82810a4618e42a24455a23e454c228880100c60e9c2b782f90502107e31c873887cf45ec43581ab07b202ac410856108a20f9a0d5c051015621ac8bd8561113a06ac20f85a50646017c88f835d1f9a454c159c2b310f2077c2b781c505f20a040ec42b38d521844161821480bf017c0b78fa11fba0acc35481de883f45ec0d58561015621ac410885d089a0f9e8a9884a8357158427c80ab10d645ec1918455040a3dc40d5817b1f9a157c39c87c90736134426687050e0e142431c8727227e3f3a0d5c19f0746075c2f8861b03560404241420590be208426881eb8d56077c2f68826836b0e9c4044129a26a3fac308858281bb02c480540ab8ac21274055917b0ac22184055856122f621ac10280dd0caa21741ae8323042a07a4305817a81bb11741ae832310c210d417a845309da2d141c28f0d01ba3cac39c8025074e) (ReplayFast.packedGroup 6 0x116c226821c87eb1f1c3ef876f07ea3f0210ec54b0a56159c4088ee90efa433c246831d0e3a1ad410e445b8a560cfc7cb867b0cee471437c854b0d1e433c599821d8a9614ac2b388111dd23e5c0a8831d05621c7410e845a895f14ac28284af09ca137c27485a50dce10c45a28afa8a0b14ac2b085050b32139426f84e9076a16742d2c35f16451676295835f166220dc57c45998a96433a282c52b0ac212bc27284df09d211341da8505148a149e41b8a2a895f0cfc2958f970ce212ba282c35f148d140e2d986408a03006455644fd8a861b9c850845d05c23cfa0f4c1e91d9112be33e8b2e895b14a42958992895714ac29289c4891b291486889bc88971adc0c4854b0e5e187c33d844a88ef19d433c87d0883b10a47c3838f0bb1101e1e28d66880b0bb471943c5878a06121dfcd6921820efc6b043ff808a0e5a1cdc39b1679036e06d8fb8802f453400b8dcb027234b21f9cd050ec109d6185827506a5026604c8f6087e30fdc01243ad8dce2d121d0c1ef1e490e6e2708b0286f7195c00843738cae20ea1b7c3ef057d061e0c381890399089e124822686b73ab4883433187de1daa15fc54f216d0a9e18e8672851b0674781885b054e0dd20bec17d075909d63d48274811f14d431b808f16e634ec854423d86e613ec2804207865619642e08726830b3a2475783c71ad105f631f80998bea403c11c406d85ba0fc2018c4df0a960cec380806d09fa11a2011c099004600c204cc08d0032026458a84df0a9605f427e852b00da26520bec0190662203c76f8b5f159d02662e68f9f0132008c00c84af00322c6c1a38159064a1c54198880f10223b7c3be836f07420b4c12c8bfb02fa06145878a3716b626ca0c2c0190a2e2a020bed0a10dce189414682071eb502668c2808d0032008c0be80d50662203c76f8b5f10223ba426f82bf163e0614561809915990616774877d02b22c6c1b781850132267c1ad8a71144609643ea8327000208f215fc08d0032008c06a8331101e3b7c5af88111dd21df415f899515a22b343ee8ef918520dbc0418a170c5a3cc453342bf8032008c04680d5066220443be880f1dbe0afc4da8b1d17420ffc1b78aad0a2e2a0a15fc01906622044774880f1dbe0afc1b78185066220441d0832105a6096451b827916d6260215fc77d13620afc5d0832306f62aa204cc335013245a43498f9682fb461400c85cd02d627ca036cb5f022601b2011c019095e00644d9808d00320fcc1cd8b1509be0cc4408877d1d9a039c187881b0eba3ffc87c8023059605f456785ef161d0e6e4d98b1507360cc440d875d1ffe20443be8ba121f23ba426f8335083a3e5c37c86fd080e008c1658b1f159e101438e82591d8628da203c8db155a0ac438e861d08d9101619a854b1dd6298415888110efa14121f9c01907e614ac8c28733133d0ffe85f8a3887e700642e683f30e662b9a1f9c3a115ce26cc1988811101e3b7c5af8321163e0dec567435b86b6267a1d0c33110221df40be43318a8e1b7217fc2d5211d0b961268a26847b3ba43be8fee835310945064019a39600648bd40ed8dee1092074c0f3047901b638084ac803303a42e6801901da137c39985270a96159c40787eb1dbe01b440840ed8a4e152c26f8567101e3b7c5af90cb143a137c293854b0ace432c40880ed0efa434c073859d064a284c52482d30b6103b63fb877d09be149c22c80f1091a439c1ff847c81d3173400c808d01d200644ea854b066225f2074c5270a96137c2b3880f1dbe2d7c2cc90cb0742287a00cc5cd0a96137c2938563101e3b7c3f588110b9e16947cf834702b20bfc0f38653003201b64e982e5137500662a584df0a4e158c40a876710221f8c3be880f0ff63b7c2b0808b0d42434c2ce848d05ba03a4076872f0e5a19ac2ef8fd508a2028405980b504ca0334316807300da04c486d8407080a140c1f98019095601ac7df81a90fae237c3a442ff8b9a16942a584df0a4e158c4078edf16be0bfc56f835f14dd0bfe2e685a50b9e152c26f85270ac6203c3f58edf10220bfc4e9835f05ca260a17fc54b09be149c2b188110efa022c869859d091a039c44182d308ee1b9c17f45ef8dce11da2e7c0c30b4b1ccc2e685a50a96137c2938563101e3b7c5af899d101e3b7c5af859915c116961918f9f02b216940f3814f0b9e193c0ec819103960c7a2e7c265085d16962e685270b9e152c26f8563101e3b7c2d289888b9f16643a645cd811a10c22d8c6e721350b961f7866f1e26210421c84a705ca1eda2d2ce7f137505ae1a0816a8a3729d473f8ae88743149c2d286d710221df45b9851b23020e8452b45a58f422d022b4c7bf0eae44821adcba1153d0afe85f8a3482fb26cc5d08aaa811b152c025808d146e432c4d9408da39605f415f808d0a960d6c86588110fc6274c31b90db13750afe0be804b14aa25f41ad88110efa203c76f804b0d420b744208a42854b0564859812104430a9411482be82fb088402585270e6605f2110c04b0a96149c2b488110efa08841988b7313a91516406854507f50f2616b83c88b23188c3314581859e26720bec17d230115be3408a1a8acb276c31d8a008a9b29143198a408a8b07bc11b405f8002017a28dcba116e6284a28bc2d304f10ec62a583b10e51138e0a88783217d12be29589b2858f0b1c0c243718242)) (q (ReplayFast.packedGroup 6 0x3441a681750a2a141c288802f093e364438685610e72056414c830900c2070400884950cae0bda030c26701a20a1c11c404b85b2099c0688321005e127c1a68561011a012c03083b5069a056439c870d0e2a1b9c184828f08be03e417b812b009a070444481be811b0b64190825921da06f425a823903da11bc36f4061805e127c13380d105b209e4190834d0dde027c025828f0d9600bc24f8dd904ce03442b0873900c2070411c856b0cd612c404685631339023624f8dd9219a14ac2b588110fee158c87b8a1880c30d340ac829903160a3a026c1c10c26077a025c2fd01c100be8bd802f09c6012c046855f22f6099c068802f069a056402680b3016a030c028884d07ee0b640b7846104fe03ec0d1829506ea1ba437081911f6a0082026c08d009614fc8bd802f04ce0344190855f069a05640268051109a0fe41fb860b01f60e4479f86e90dc215bc010404b805e099c068808d22f6012c2af856105b206ac08680b502de018411f84f907ae3dac161423f84ce03448bd802f021a18640ee422b8efa43445b58a5683bb0b64190860507bd04368bd802f04ce03440468321009642cc0868549069a443c08f856f0ac206ac16c82230e66271c2af815903ba13e47b08ced1b7a3a6421984371f823acc22b86a30996077c385822b18a507766d78619069a443c2af8159097a12cc31783890746182c00090610a4d06ae16c855f069a111c35786a709f201440df82a503be403c0e0820502de046486f801d03460e8a086c2230e66271c2588a6080c31ccc190825905a60dc409082a500c21c1467d850d0a3e06340ff842a805f17340178430818713b47f0850506f9013622e834d221e046408f855f02b213b42578b450a0a1fb414c86e1004208fc086402f818605642af826701a245ec226802f03ba02cc05a83a50e2a0a9419082230ad6203c25887eb009a05bc1b181ab07ba3dac26885ed04090f760b783d78b320eb680781de835705bc2a4855f04ce034405085430e2a0eb40d58205073a3e2c22086030cd60fb437d8819084e062c893827e875b099c1ef80d0809b05642af826701a245ec226802f03ba02cc05a83a50ac2013427c43a58e2a125c27e437d81f20072026c4d704ce03448bd844d005e077438a854306420d340ac821b076e0eb42b5880f09621fac2a4837d06c60f7c1eb83dd0c2e184c026823104521bec423404d8142075c0268c63084e0fb421d843f0bc20e943ed879b036e37f471c81371a8d0f7e05a859c86fb11348bd802f02de07760ac855f0e2a099c068834d221e0a942b0836303ba0df4207917d1b7a15ac25883df20d63a6421b88551d650f7e0ef900f07bd103e38a845d109a1b9c850840f096d0f7e8be8dbd0ad633b474c880f096210cc2a484371d663c6c43484cb08ae12ac3dd437da21e150c38a855f02b212e427c83f909fa03ec30541dd86c6099c06883ad03ba0df4111834d221e0f8c06d83d39ace39cc09e8de886fb157c1b1834d221e150c38a815909860e9c29183f907ee182c341818b034632746d041dd869a443c2a1871502b212f425c84bf09660fe41fb860b07120f9430b8613092a0082017c56108a60df48bd836303ba099c068834d221e047c19083fd089a0edc1d682230ad612c42d68f6d07b60f4c309802f085a0f7c2d5442d8e46191c64e868304750f7e0ee826701a245ec38a82a50a86157c1fe844d02b2004437d83f721e210b422b80830b4a10dc06383de805f353472a8e19005e07c22d6d17b0642099c068837d07a60e8a2d5cdc51b7216ac6d443df8ad620443f885a50866158c1ef45a59d063a9c2d58e208ac712ac2d643df87be093456f43dfa1ce25d21e9c5430e2a0d340ac81a30c1607b47648309083609ec8d641dd84ce03441a6837d221e45ec38a854302b2158425c83f907ee102c229860b00220f7c1b181c103b90df68bd871507a60c8413380d1054a0d8c1be422384461e6486682f486fb099c06880b306fa157c13380d1016a158422985630b3b02cc1a6815903be078411481a30bb516662af84cd09a2118c88081de8ac706ac7b68205840a13321e9c26701a2158422983df0a860d8c0ef82310df60f4c0e08010896320443be8b2513762d6c52143d38df6158422983df07a6150c38a855f02b2195c205852308c612c401081c10bfd149e0f68ec88a0b117482e44c9899234fa272c80f0ad5138e39980d480330ff400c44dd906e2bea257cfe104fa2d12246d06700410d7e295835e831314ac29289c281a3062453180d10312008c24684dd095e113426e83210ad620443fb8989006214ac537825905a62dac54b8e1d060e1b2c87b8a8a89bb137c54744af8ad620443be898921a22832246c04b131228348668a8881a306248e58a74815701cc06881fd0155116e2ca8fd288971c0454d43d1a19a2ac214ec99312e633dc4c7418983121b6a10ec5190439044e4ce89c502260a7477f43b5834a461a10ec53f0eda126a100c9b7219e28ea0f2c4dd0ac506260c4859f137506262cf8023239612bc0c4873315d106261fe8561043a137c22683b508b6079418c833f0a961a3c29590d10112090c271877b0f021df41e881891dbe1e7c408872d0b9608042ef86bb0cee16dc3a388350c7a112c6ea445b948a139427485271475087619f868f0a563e5c8e286770cf6) (ReplayFast.packedGroup 6 0x14fc22e812b054e1c4a043c4d705ea137c2a5844d004625f418980c113aa13a467b89a713a6111c4dd86290e3d00ce8bd801900661ccc043852b0a964324181408785ea137c2268023139a25f418984e9134e267412a82cd02161e9c0a34033a2f60c9438a801909ae152c019844d0156008c2a180e90446174404340e9a1964702055c03322f60c9438a801909ae0bd42a080230ba22734043c45d1f3e0564090855f0a4640341fb8707111500ce26f80198a9612ec01980f3010e03a42a589d50a52159c4088023062e3ba438e86cb01aa2d1422686cf0da6204c3ba88150ece0ac4068917b068a11ac4ce897d0032269c166814b0212414405540e981e6021c4ea85290a9603a42b340878916021a06ec0d1089a0c8c3c38978810f053c2948317006603cc8bd854b0ace2044774871d0d9e1b4c4078edf056211ac06880190792021c09080d4810f127c0a78529006645ec2a5856710223ba418b82b10c5a203c772815312fa0b1c4e9802301a21c7436588130eea3b7c2b083c90212037404389a68033152c2b3880f1dca077400c896e82a7008c068844d09e602440ee414f81e62752049c1e70646053c0e5864b09e6024a079c54b01e645ec25d8733133a1394085c33b0a963b7c39789d30cde26ea079c54b097645ec399917b1f3e274c068856b101e3b7c4dd82471e25028e38a865d012702440bd40338066271c2a5856710221df418189c500661b0c4ea409182b20d240f383231e620c24049809104be09fc107801c806707f42a580a3006612ec22680f30a4a20b44cb8733067606242b5880f1dbe210410040f3a2f61ccc2a580a30976274c2a58567101e3b7c4ce8ef3137500ce019856b01d3203c76f8b5f1339028e2a585610976446405180f3105a15ac4078edf01d103ce051854b0ace203c76f917b01d311342a580d1086225f470b83c90242062a051c03322f612ac011849f01461ccc080849f0ac213d44e2854b0ace20443fb845901e603a423e89d312fa1b2c1bb824d1051028e068856103ce387486b84b520a60b5c43890b4810f021c66b8833043900662a58567101e3b7c772801902a60d045e08c7d214642bc5b781870146042c2ef861d07e9051e7f091631689037603980dd04da051a02fc1e706920a040c881e706920a0479181cb00be076410840d183da2a24068844d091d034606881ed00662622110c4770bad07b62cf81ed04421ccc11384df01aa11342748023044626ec26e8b32844f167c068854b137600cc867844d148508862cf89bb06be2cba0f6c59f01a207b457441fda39a1aca0f8cf6b0d6107be050842e834b069403b915083db26ec544852b0f6904ae0958a5683cb0634223842a81bb137c06e854703c907a617691bc83bb0eec4b740f98e0203e20e0c53121ed06fe6ec83f2835b135c1e241aba2fa3b6a0d3c1590bb9069604881e88317432c4b7412ba19a2cca075c0eb22ea07f46c440eb9c6203ac73340c3818630c2089c0891b190436338822681f719bc1d840f98bca2d7a070c7011339030e7738660818314a429589d4811b16242c5837280eb15b4341402f8ac200bc0bd40619aea34fc2548d62809b1424849402f805e008a025c1ef047500be0258259005e127c13380d10ac205fc1b18b6502de0232025c04d0096099c068802f093e15840bf834d06c61c34243806102de118413f80fb035a068c0c88375046e07040c6848c80c30c842b78061031a01d411a823b0cfe0f5437481a50ba501d617e83b505ed018619086a31b4208e417e81ef0be2464c010404d809a05bc13380d1005e127c0ac856102fe0d8c030825904423f8c03a8bdc80c3099c068804d0ac205fc1b1804b0e660c8401787cb069a056403080c1018608a40e08c53031a1ac483381a68187099c068823705fa127c2a38dd9138e159c40787fb1022158427a8e731c8208ac08940c18d46027e11881de80c3099c068804b009a15840bf86af03b9014e0c8823b0ade0bda026c04b04ce0344017856102fe0d8c02680611b22127c2b0817f1bb20d8c27a870d0d1e127c6de8e731c223adc02984a91d320e640be8e41076e18644228eae80c3099c068834d009a05d428985070ac205fc1b1804b0f96111c35686af0d4e437c0f081a308321612026c02f093e012c2b0817f04ce03443e5804d011a1bbc61f80951bb2158427a8778809b00bc24f8dd9009615840bf84f504ce03443e5834d0d4e437c04686ef012a34a2025c0230ac21d0402580610ac2099c06882d9009a118413f82950dce1ce2026c02f093e37642b084f50096099c068817305b209e40ac80c100c2088405083210a8e0d3439c870d0a8615ac40784b10fd60134629830904b60fb41fb843f0cd608dc0e0837b004101362a180a102b20bf40f78229013e09fc7f6804d235a0a3c8d4852307da102c21d8e411c223adc1cf8806809b3d14372818b009a039414481d6809b3d7c026906c813f068c0eb406182de012e190802f093e099c068834d0ac20b6402581751b221ce4386851100c21b9c85085d1192a191c01081c10f0a08e2030c26701a20d3402581750a0e00bc24f82d91b221c342b0873906420ff427a8dd900c20bf412e823504760e640e08f190b4e46b413d827d094606e41d1861b076e0f4c1ed85a5013e00ec0f8409f9d2a12a4706406184ce)))) (q (q (q (ReplayFast.packedGroup 6 0x14d41b58acb0ae203ec55e8a59141e1cc401440c386de1dea060c29d1356022451840658586360200cc0190412067a02fc05f15ea0ccc0328b0506ce269a032caf502160194052c731160d02060618afa80cb0b8c23f8a2f229629ea02fc10b1596017c1278b050e62040c583405f8ee2155c57d404b907239fa002c0f903a60ab403283131eaa02941f5804b0a3e0c1406e85c9070e0e34279805f024a0014060405f8232063c13f809b0101012e62080e3055a074c05283e9025203e426184c707d606c40258c6f012e01ec02f404b81f202940e983eb07d2131c26182ad0252038c0d8806506263d5477b820f001605bc025805e841f0ab4032831301f23d5408c827f086906c61c4853b20c20b8423c818e81c70ab40e980a507d204a407c84c3098e0fac03283131eaa038c1c49061036204640c7827f0a4d06c61568065024a001421a412982b23fe45bf40e382f6074c05283eb06ee05bc0188435040204ac1158083031645cc29a8d3b05c9012e1fd8627009503068d58434814b074c107900f021603e406082cb014a18340bb8222814b0ab403283131eaa030477b89a70362042416586f701c60aa43d787b10efa21bc3e186f702b205dc052836b05b61c2c094859b0baa0cec510872d09f642fa071c2ad159503064d382ad00ca03e40d8810901c61bdc18b80c113cd0c5e16582a90f661ec43c587c321460d8c1b589ea862703e40e982ad00ca0b2c82b85fd0bf607f4071855f099611741b1822395ca269c19a866d15fd038e09280e30996156c085420fa01e07f207cc39903a60ab40d8810905960c4c1f4820f1be60c4c0e983e9055a06c408482cb159605dc07c875e841f083c07c82228627074c0fe4053869a014a184c04721650c0e35a861d0dfe11b217ec0631f350be655e8b490daa2ce2089d03902250bde1a6860a84bf097c0bf42f580461c3473e428f851e08aa178cf2f0905097e0a781378e6608fa036c4330f75011e1a482d7037a0bc417682fd04be08dc0bd88710ea217cc05a827f0702077c17c90970d461a0c31381d7008e318c0218f3300da04da178c87105ae2d92172c3ef08050b4e7368ade858f08d41d0823885870b0c09f81351a410b0e6be81391a3d0ac62f18ae28557363c6bf81351b050836308820c854f39bc73883bd1a9d089e07b8593044d0a96231855f031e00747f284d4841303c4104429d81163e0214cc6570a1d0a5618784730af1096e16a82aa840f38146a781391ce507f61df90c107960f0474d41ed9c7e392c2548dfe83bb14f410341ad8cde2a220c4c3351801059e15191370039054e436877d10e6054429887b90b8e059a017c02f149504f606e8522826f04dc6e98e09027a350209bc1371bc204c46aa4137826e04cc6994113822613240a181411a55044e69c8e07027e373203acf5900e901b63358f3100da1cd4335806d014205dc0898c6b093a25ac4eb8be313e9044e635856513e101b6036815303ba028412d818906320d82036c06d03da09340d68451022501b631b80a104b607f42aa806d06610a3e095860902d50a261918f82850f028c16882818062080213ec2ed20f1006600c89c084f700641cd427980322a42136c0190811096e00c8364848f00644a9423f80322d1a115c0191631089e00c899a84470064563421d80322cda107c0191601082600c8ab48403006455d41fd803228fa0f6c0191465077600c8a4e8397006452841ad803226ba0cfc0191319062e00c89d0831300645954187803229fa0c2c019150d05ae00c8a9282a7006458b414f80322d0a095c0191659042e00c8b0281f7006455140df8632147202bc4f1093100a60de91490052015c08580fb06460bcc17881e71e0610bc406812b016609fc1518405022e040406f814b82e63e440bf410b833e042a095c0292292015c07d832302f1042e0858212822f17cc7f283590e11015e8a4869f0052084c0cf834905e2079c8a4805703220a04191898701ba10bc406873d02f209fc2ae846700bf15dc29140578c9e4562014c02906461cec8a48029041206f435181da807f0cd402b4029885e01dc0f381170052084401f8096805318b4327802900bd045e8a4842f037a079c39f91431f9a0be40cf810b9b0e16fc0ed40fb83ce455c78740f3899a37d426740e9a00e348a06ec7170e320082068c65520dd03062a990a2806700cc1728af08157101c0d691a30309028e00c8aee812700644fe408780322b72019c24f04962952018c019022d00be58686350c6628c2011c75b003300bc00c803307a2008c00c8a12804745ec01180a3003245ec04380d10e6612b4226850102d600c432a89e501222a72011c01922f6021c0688733095a1134011816b006219544b4898b012313cc04840878032152c04380ab0126432c50840938156021c049801917c6284a055c0870126028c8bd40878a9645ec04985290e3600640688561053a1134011887d09be00c44b4898b02b2021a051c44d09be0372049c01901a200cc295917b0a96024c55f90cb142a113443e84df0062279454e8ab3048e03ea049c54b0066006404990cb1425024e8bd83250a9600cc295801901a2158422680230146197426f844b1e1e159c23480830921021e049831f0cd6091c1d8403393220066019801909ae021c295854b0046137c22680d50446) (ReplayFast.packedGroup 6 0x17a06ac34b02cd015602a82b080230354008417d80fe15120b9d1c9015505b6806845d10f5050e273805e8207042c08184ef09d60e4a0a0c57f021501ce039805e8227315c16d410f8d921c147d290c307f2048a075c3f70d0501a680783cd039e01a407581132072043a089c0eb201e0f341e781cf040d03ae034900f079a0f3c0e781d1022603ac6d78141028634bc81b86e3070a160c04d4113822601a680783cd079e073c2fe8069086a047c7a480eb1c2a1e4a08fc16d1c9d044e80783cf039e05cc08f811282e701dc83881ff070a0674080414d81e22baa0a2c671035904e609c88811c1503ae0758143030504ce3638133026a04fc69e41339bd2373c09c8d2e815702ac1f5805e825300b45764125967203c44e9411f8266197a08bcabd05a22bc2075cd67027634f206ac53d0061032e1cf805e816b1ccc140809f02d608fc889877b1dbe39fc09540b389e6094c108409f83ce011c25a4099a1da06f402382c680cf40b402f4061869a06f48a4842f005202d4059816f0caa41bc2d082c9022e168a029cda703e100b626d8aea8047018401184210caa00b402f844700a646c486a405380a6008c328857d0e79018602980230842104c2118651005a017c22381590abe018486284ef0e79018632680d50319014e01184210caa1944016805f088e1a3c0bb825f013e017c31791b107323e6c7a482390c1e032a011c02d00be111c01180610732019c0298063058246c2033c02300c20e64016805f088e0d3408c855d00ce05d405a82fd1e463fb42be836c80cf0d3404c80670f263e6c7a64061804600b402f861901d605fc016805f09de14ec223815900c20fac12b8411098903ae016805f0d1e05dc399825f013f00c40c58087040220dc29b826d05e101861d3855f02b214ec27786d918de0fac2d183870822130c09e40539f3643ec7a44023805a017c22386190d621a040118053013e01841b1812480c3157c277816f0409014e2af802d00be1864223868f069a05640ba80610a7613bc1f083870822014c06ac0dd22c9018612f80310dc608047f082270439008e016805f088e008c0308619088e15f408540618e1a06440a2402380c200b402f84470c321ac4340867f00460b6c3e5883b231e15741a6809902ea08c4065cc6303b5026661f86ef0129008e38681770e660b6420f8023020209b400c8df080c300b402f84470c321a3c1c283e109e2097c38d9188806b06840c6402d823e15f408f80cb089205dc16d855d013202d41db816f005a00d47b5900f0dea17e436c827f0346076a01ac4d1040a17b40fe402d8132047c0b78449019605dc1a682db0e62099c0ac822d016a0edc10d83af01aa1c340fe81d303aa1aa435184a309c201840f68035037200b488880eb032a1e3434580b7170e3aa201ac70d0069047e347825f0e36026405a83b7069a047c7b5900f0fd205f437a80310b12116c09481db0a7e11740d78b770086126a08fc68f04be032c01882cb0e360edc094853f029a1c3408f414d876e1c6c094817309ae062c100853700e62e84077814c824b00c416d411f8e36035401181248197047c04c80a1069a05640c88177094a08b439880cb0b02268a065c07301962bcc513808917ce3b4414940cb859e202c50e824b01950646018818f810e0b34100417388ba157c2de84cb22ce124a094c1ab09f219a4080826d003237b208fc129013205bc08f857d040d05b66a780c91b25047e094811f05e905160118e7c823f026405a812902e605b41db8145023e170c0b780b302b2063c2f880dd040a3fec27c845d0722418417082a50839063e2e18031069a18440eb820516ee3df47fd8f2304c606420a2c0b5028905b61db82a7028b3dac1d641298d5a1abc353868f0892097c018818b010e091c09582010a6e01cc1788d571aa635542d986cf0441047e6a78e751ce1026604c83b7023e05dc39980d502fa008c386812582560edc27b839f04f63aaa08fc099069a056408f8287094a08b4092411f81320d340ac811f05b608b401881258aba11240ba8c3f0dde025421a411f8232112408741198d1e097c38d873c81330d342af910f02120514224853b02ee04a42b7811f076e026408c8159021e129421a81250c2a014c06e84630a460fe400e81a3007a0dd4351823a828b1a3c12f80310316021c1008073059a0512094c34d221e042434782cb02520b6c0bb825f03160804039814482530d34887811f076e0264018812503a61a8c11c4125889215f40fe410b87d207f402f410387ca06ec02f40fb86f2017a07cc08b2265038e16a8742814b0e440c74081859e0cd418886850cda04141f381890606362a02fc0f915ca269c187805f160a451c57d405f81f22b944d3830f021602944f7855900be05b453d8081145e1cc432a8b070a6e2bec07d841701061e2477290250f7e0cbc552408181f2020457240a5934e03e457283350216038c51786c50a6e0292071c0e301f22b944d3810b0e622c1c0818a7b00962bea081c10b0e622c1c07c8ae50f961a5455240e382b2269c07c8ae5066a2bd407186991f4e29ec125834d045a28ba07cc10b01f21cdc58240fb93de059482c841681f3042c07c8735160d03e608580f902ee27ba07cc33d14f603e489589a681f328bc5f189a681c70c3c350877d0f820cd41b380390af2)) (q (ReplayFast.packedGroup 6 0x2460b4817a8117119419b406f828a094202ec0031e41011e6778cf302ce2dea01dc601015500960988d84803305fc16b8019004a011c0de87332176425c0ef402580de05fc100801980321ce40bf8099051d00660bf8739064a022c00c854100761c9c16b809120de069434482a300ba16d401281c50bda077a045c17f0e720264037c12b03962eb40b5403b83160a0418a803b011601bc162822a80df027c0e5403b813e072c0bf818b0076057c3c087e50ece1dec76f862d016a053c16280a3216610bc218806f01f208f40c240a3829e05fc0c580a1008e033c124818701f2061204fc17f0316022418c862d013e1e043cf87e702d643b402381bd070208e204fc18b00761472037d03d030d01760e180d48033006402e874080bf154419a8ed71e4d006602e814f0062040400c805f037e13d46ed8249049a072c04f816a80bf053c18482790d123774124816a80bb01540c5803100321c6c1368df680ab04dc0bf404f890a393201dc215031500de29d8478802739bc739805f1a9d000e2e185bf0c2a185c0eb8003201e028c0c181b310aa004c349857d029d004e0ee8d6c800717140eb806b0026170c2df85c10c2a185c2c480031cee3a2c75d8e43007616ec3c6868b006e1bd46e08f1900a900de0eb85bf0006170c30b81b28007185478c85c503ae01ac00985c30b82185c2c485a9006e1bd48e48f6120d6088424f8003009e017402a8db31b86071c6d2405d9c72391c6a38e451bfa017c720812d1c92177c14f866480ab01546b68e7920ca017c760812d1d65013e71d8e8d00aa36da001c7970f1e066405b87970f1e3ea40f98199032e013c73d8e391a9e39e46d98e0500be187411280031ce604b473e404f84d646c46ce40378b8a004c2e185c10c2e00dc3cb878f00dd00de00985c30c2e0174027803680bb08146a3404f830601746b08e9f009e41942f1883103e240bc14b80c71c1d01760c1805d100a3bec7e2829703e21c3c25f8d3d0322382a063c4bf0e1d02de8ea8e6e8147094c729406f80d6088411185bb006f39bc73881911a9d00be1758dee8027004c2bf81ab002700dc0e985c50b8616fc30a861700d6088400981b302921e34345806e802700bc06385c30aea004c0e48d5a8027004c30b8072802700bc06385c500d600dc2df85c11ad635bc69781fb04de11ec0cd8013050100be2e285c3044201ac01b81d30b7e170430a86170b1a16a409c802f016e35ac6b3814908e21e447bb83830026053c1278363014502de09c818300be390475881490f1a1a2c05b8eb320e636f417d8481052e179c4348eb68273060c7438e8b1ab638ec0a481fb0f1a1a2c05b8e8d20e636dc24085e702863a441d981388307060c7438d5b032a3a020c1c18300be064474c41839ac2060c6b340c783a2171403580370b86088430b85bf036605243c6868b018d06ce1218e8a818f00dc0e985c30c2a185c037c0c70c2e18542e1803703a601bc10280b703ba333c10d81b70366179c14b81eb03e1081671d81911c7907ae2c680b710d2077611d8e8c818f356c6b08d47018e2e1c10d8cce83a3185c24485750b8a170c110806b006e074c30a86170b1207441fe91c91ec204b40ee85a9029e13e4235824d1f521e447bb83831ab638ec705820b1d2107761b4811c83a3185c02882b50c2e162c2c48204806f170c30b81d703a2396c72985c11cc6094c2ba8e010b5218542df81d31cbe162409686f51cca215401b41d78c2e18547fe41ab8c2a1caa01bce37043e06ac730402f9ade017c75a401387fa074c2e285bf0c2a185c227806b005e07cc27982b303d600dc3c6868b03ba075c1208013018e333c15c802906460c9c16d40138b1616248e48f6120d6004c1fd826920e204ca120c5c30b1616240e88e5b1a96064472b8205a3923d848ef826883af185c30a81d3005e07740f583fd089e162429c873f1ec2094c30b861507fa113c2e085c30b1207ac39f8f610446171403581f3006e1e3434581d30b7e031c66782b9064e081413281d6818f031c6b08d47202235b2063c191047602dc71e402f8b8a0ff4227806b0b8616fc2e08589018e10040178735082a026c17582ef1e32363411b8240805f0ff422780fb048e00bc0fd82539a96064472b402f87fa113c2a6802f094210c406580731ac1091e37a8f61221210d2063ce5f1ad6090c37a80c71b81090e74e81911ad508762c4821d00263d8211fc2191db108ee0c88e9e844f15f405542239d4235bc0c88e8e844301ac8e1803b1ab508762c5838f07f50866187830d12f905360a689a2842b03bc14040998e660d0c04c421184320a32107c18f01de021c12a820f062a1dec3d3917301be09cc11581630395083e0a78edf1de604aa104c3850155081e7138c2917ce140a102c2eb09a5080605a818a81670acc648818b05022e840958781031e1f94059862d01f208aa0ffc57f015502e629c82151dd9008e03b80bb004602e20fec4210d5202aa0f8ce911d4606446b841ed83da092c1228a0683db28941218a7283af0be4127865a83a3352c02f8e528377352c0ca8e568373156c42641b1861e163a0d7c31d063625f20d6c14315d506ae30e800282ab14e40aa41a3876e3eb202fc3c700bd01be037805e8343138402f419f89b2017a0cac3c100bd06461de805e83070ee402f41678796) (ReplayFast.packedGroup 6 0x15542218728808704640de812300121864021805b1031010e0de8005002e04dc020827f02f1010605180090c32027c005889b0155009e08c8137173a048c004838b08ba04f200bc0a30012186404f83a90215001608c8137173a028c0048619013e05e4859800518de030408580ab006e0b6c02080430ffe00041428283033a011c8308b45012a07ec22b84c300f2075c3358017004e04dc0f689710aaa1cbc0788152807f002438b81ff09e5001609b81792166028c09b80090c32027c08580ab006e0b6c01f804703b600140098042808f0a1414181671d590106051809f069a004c3058005208500fe08c809f0012186405180ab03e604dc5ce81e1005606dc1c380350042075c00c82f7203d00be0448a56804f050409b8a29035e08644d240158e2a049a009c1190f9d002609b814100e600240bc80a3013e004c21a816f008e072c3af4013823205e4051812300a22e7404f80131b5e06843af90b308ba148c03d801502d202cc308816c802b04640209061012d004e051817902de05c402380cb0ebe068409c8d62801300240bc817102de028c04f8133023a004c05980630365004e02290992322014c0484009802604640bc8175065a028c004809f1b5e10d469e81ad027604d404181b11389004e0bc80a30012027c6d78435028606b40418121138a2cec56a82cf007d00260048027013e028c0c14009804e027c00480a302e5002600482050c22027c7b586f50e7e10d2004c119004e081430a846b013e033c7b5906b002a002408e8049085221240bd91b10a4205ac0a08137014605e4267810f00c63cf40178bf703aa129400940498d520812013c20508d646440048f6b004e11ac10291a1026e05e40b7809f0869009e09b846b040a38ac8d080270057027c1fb864302b5009e08c846b040a464402291a10832184404f820d0192009c148802b0d7e135402a402788d608148c880090016468404f81d3004e02ec21a402788d60814715919101a2011401391a10832086c04f807300d6027c69e8d231a5e35846a38d4b01ae01240fc808512f90326102820d02f211ac8d0809f023e074c16d834b04c20b240aa80558146032c0df819500aa067c0648d62823f04640bc846b040a464408f84a5069609840ba8b65223d047e23582052342027c08f42058122403c23580b30832076a100d0c7040d00f6176803c813b033c04e41ff828e213a0fec12b0671029622e80a4808f011c0a741fb883607f2029c09f00a5079606781e48117006c04541f5813e208a0f9c14720ad07c60a383c283d7186468d41e18c3243aa0efc1491e190776067856c83af027c358418781822cba027c6bf009d053e0a7818682bf19540af41d185a209d203ac0cf00e907365d680c0839706846b3410785a22b02062c66f0c6614b4062884305ba041a0e1c66f1bd5066e04f813281b3036438a845d038605a2031d06b1ed6018c0cd4139881a18fc0cd40a58272057405241038b1217ac2fa81028063113c01841c987de10e20c2c45909b611f2094c129225e2bb2075c0eb0309071e8fc8ade8387172409c81590a460b842c840cb837e032c06041bf89c61d7a0ddc11905c106e6067802107ee07920dbc0dd070e01420d9c3e3030506ae4d18af30cb637da060c13715d2050459989bb0a6e0cd43628a430d0a2ac40718ad306ba10f2018c0ab0062042a049c0030125026e04d80c103da0aaa032c2d1132100961618065004a34920d2c30f062227520cacd971b2a0654691415b819e10aa079c15b01e5066e09c81748127053c049416b87ee0fe401083ab0039055616d8705041903ae22e91a8813b03ac215404786fe05aa018c04700623daa023c09d0a16014422e815b028a011c291821d072e0ffc0048154813b38ac1c983950b12027408541438286068459a419990fe06120cbcaf116363e9c4e9419182b614643138bc9099905b689a816c82ab05140aa804700160af20c7c2192229062e5928a4313761d14574415d819e0574785405d92de27cc2cb89f68007056c001805d053501a64b782bb140500de0ef806903c1006601b8018830f473c00c4185866e00620aac155003105fe0dc8018817302e400c417b9ef20062081c1030031015e02b801882ef161c00c416b86d200620b4c4a10031059e776801882bf3fd400c415b8ab600620a7c4eb003105262788018828f13bc00c41458a7200620a0c731003104e62ae8018826f1cdc00c41318e6a0062096c177003104ae2228018824715dc00c41198ae6006206cc53d0031033e29d801881170064091808a818f1c0457040b78e321c5481f40b38166006205ac57b003102ce2bf8226814715f400c409f8afe006204cc23705fa08d2049c1ff0031024600c857d010f050400c40038006186a02acd4b1cb6059c0dd91c91cb9010e0ed8e25021500c60048e228033006404880928033062c14080550a6e2e843bf87ab0f021f943b3877b0f5a054438d8019008606bc018818f0256021c0e58c1704aa120c138808906760f64115826d039a03640fa814700cd015602a80988087010c00c817a808705ec0218031031e0264347825f06460d1c140818b062a444c0a88537010e1dec138833b04aa064c0e681e3051202ca021c119013100f60ad80fd008600f413e40998122024c00c828104ce1ce40c5820f0501))) (q (q (ReplayFast.packedGroup 6 0x176000806e80670004019405b8232206202ac1190b45014e0008f1a809f000456f404d80022d22025c00112b101260008b38808f0004578404380022af2020c1190a4500fe0008a54807300044e9403780021a2201ac001163500a6000873a80470004011817913fe274c0c3802902622d22011c179004625bc01a89dd17c604c450140358262000401189f70cde00dc05e80ad006a278201bc0231406017419189f712de3c5443687651de627a428b89e301ee03bc4fc8069000a18b40398f31010607bc0664023817e008a01ac689049236c2011c03513760cf454481312256008a01ac0bf026200be59989bb17c6290a015c66f0aaa0fbc06287d88053000420b82e90f122a543be912b17ce2952013c9bb136618244c440258112290c11f8a2680472ccc05f8a02803f0c3c0888294803b000459c812513a62bc46718a94803700043138682803303ec04f80a31d0d005e000845d01250036000881680170e140958715168a07c41f8817e80130d3c1b580810f8215440bb875e800b05240fe4001800a0cd400b800b00121864006801b0cd6006400081d70c5a041416582108033002c0068537000a0cd43624001801614dc0028311000210c42a88017014600244628081143a00745b3801902c900760028335000210c42a8800b0ef61df476f87c10e5a307437b81a88037002c0068537000a0c440008431066a154400b80a300121cbc4368edf0efa3ba42b48b67215a05947138c2901ce1b2c3168bf700333b3c0fe8a48801b04dc0bc800500160c440008431066a154400b8b9d001a1cbc34b8875059e1d744ce8c1d00720d2c4c4822d12f90036004866b001a18b40fa400d826e05e4002833500162e7400d801913660b8c299897d0d9a09140068988803304dc0bc8005066a002c18880010862028c0048619013e19544be824b00be1b3437b80e10a5e0b541a589c51f0a0e14243919707c1005e002800b0622000421880a30012186404f8335002e1a5c1a9866b0f823ba400c869508aa271400d862d065208244d9401b83ea002200cc00500160c4419a83530f823ba43be8001086215440c486f90dfa1a5c347899111ce188430e8200802f04dc002800b066a0b4403284a50a6e0304362804b14260064531400b802e00140008431028200242a883351582041c00f830b0f82362c3be866b13aa002c0f5802f00b1005e002801b061e000421881410aa2005c40580c70311005e0028335003600042188551026e05e400b830f0282002430c82d50696007452b803904961b143df805f0a623b7c37b8b3b0e5e3e14243866b038a06340eb401d8232096416a9045000200245cc825b03d61954068804f08de13cc0ae80d4803705044ea4017800a0c3c005877b0efa3b7c3e08fff0af2001400084310282154419a872d152e03b4570400b800a05047bd8b1e800b002c0a0813715e60cfc0028ae71346000421885510012186418e86a10c621dec3168edf214a075a002c00b026e002419f8001086215440a08af3000a028c0f5866b0e5e21b43be89a3215a07f40a64005800a002e09b8a750016005a00cc11903ce00040518141026e002430c809f069206f4014869d01320f840bc83850202018200bc0010146050409b80090c32027c51381e7002e2b141a481bd00521a7404c8aa107c2268c07783850355005e09b800108622e7408a80f513da2a84006c34d0459002e060813714ea0004218854f0146050409b80090c32268c5798b9717ce07dc6ea862d0ef62b9c0eb8edf03fa19ac5af865b0e5203b45624005826e073451340018232002c22e8001000a04dc5ce800902f205bc0a782b7074e095c89a870b02962d142cd9154801704640068005002e000400580230f2604dc5ce80a30012186404f81f3021602ac01b81e1036e0e1c16d80350372075c00c804d203e0974119807d003a09dc072400d8016001400b8001004600ac3c980a3026e002430c81eb02be04bc0cc8113006d002e00080050f26005c05180090c32027c00586f300d5002e00280010f26028c0048619013e002c11880630331002e00080050f2604dc5ce80a30012186404f81d700aa0e9c055803700b6172416d8229045e037413b81328003001400680410086002c03b8047038a014c00d80171ee2015400084630982009476781d9110e084c0e781e8804b003400280430016009c03b801b01fe3dc4051802480030464002800d0086006c013800b01fe3dc40208047026e2e7405181230a46133c18082f300020abc1458048804f0464002800d0082010c0058077008e07140298137173a048c004861908ba009c291803f02d2055c05b81d680a7046409b8b9d0146048c004810f03c9011e002800d017a0014006804300ee010405180090c32027c023845d08c6014c035c05500c702ac02dc35b0011015605180090c32021a029c0090c32027c00c81e50d3e06d2024c0050086006c00580fd0146066a023c119000a0034021801b001605c40b782ff01fa01dc0208137173a028c09181410012148c26684cf0e2e02c42d783a701720794767809b11a62e6c23a8bce8087005c05d4041802e01fc05d400d800a005c0de804300fe0034020801c801b0464021851907da06f41a480050142028c0048619001a022c08d839d074e133c060817d0dee1c140c681d70cd6) (ReplayFast.packedGroup 5 0x434a001c023025a000457489a3008e002c0a6800315ce023c8698a270ef63b7c3f5851b0aaa3bcc3b98ac48007008c0968029004604b4001814700ee04ac00089a300162bac298814d15d2011c2aa8011001e070c00a85eb20ad00560958037019e05440ac829900be006c037838900b60104041805504fe115c26181611b46379c036877a801f04ac0678101011a003c14c802107ee077402d8fb8801f051c1d3800f03e10046011812d00022ba40238003025619bc03b80cf001605344d181590b2a166c02984630386010408080110cba17a401980251b35002e0018023025a00044d18159002a20dc0058af2802b11740a28003028e008c096800115d2011c4d1815915ce20942cb8af30e2a010404f80150206006a00ac66f1d6635b46cd813f00f641c40e14003802a005c22e80a3000600c200bc023000204b4412809f15ce01cc57581ad01d2006200ac023000204b4023809f002e05340d680a3002a37a200bc07300a2056422e817f0146005c0dd8003014a01a43484015823a005406d8fb908ca03ca00ac1b31ed602aa007c0db008a03aa006c53702a203c415f83ed00720612004c75f013e01f2000c023025a00040c389bb049e0c3c0068009005e290c044818115620cd488a818b0f821f14373877d0ece037c03380e7070a015a004c00d000226ec1878187049e0cd41aa87c10efa43e4592800916660cac70e83070d962ac4077805903a2007c04181930f2a2a22004c0011376061c127830f066a0d543e0877d21f22c9449c869500122ac40718ad2801b00044dd818700f22c2a000c023025a009c01583350096013438a8001003a00d40358711001a0b2c03a800f00c10006025804d066a008c187812d006600fc0c780890d8a1efc3e081810a623b7c3ce804300923f0c85086e70c5a0004101806303c6005200ec02b004e012c0268555066a008c187812d0cba387419586cb003a01840218d8b01de01640e8805d0106064c10b401d8e2a008c0968159060e012400e866d0faa01d2025c555066a012c29b869501021b14021804f01c600fa01cc37702f500ae013830f228d009e01c824f010a0194167899d04b2008c03f89b30072093c0158027047e069c4ea407f8072093c03f80a1015e262404382cf133a10bc11f40878072093c042c35705421efa03fc03900fe06948a3407f804600e412787151db2429c2aa823f05be0c2c316810d1c3a26444c487fd0dd501f60d080731acd01e619a836680ef1c54014400180020362018c001006101d600081c680df000404e40038002000a035c001032d01a6000819080c7000416940618002045a02fc00100e9)) (q (ReplayFast.packedGroup 4 0x2b9c007877b0f023b7c3ac8011000e2bac0518009070a0014579851b0cde0052003c023025a0004574800300162b9c008800f0efe1fe43bd875f134611ac07881c1000e1b2c70e8af3057618b40064011816a04ac004400780460004096800f0efe1fe4001875f13462bac0e0814d0a6204a42dc8459005a1e043cf876700162ba402389090066289c0448319116a019c06980a1015e029c054807114ea068c00987cd0fa60424003875306a21d8c2dd82e6801f008c096800115d2268c023800f1dbe00445758f4705ba2102008c00f1dbe008c096800100162b9c001875f15d2011c4d180a300120014579851b16be3c4c56286f7002210945138aa101de037a007c023025a00040058ae700062ba402389a30fea20fc00784ff0a6e14c45798aeb0146002409583850cde181c53a8015802200cc01d869a80230d341c2812b0e2a197418381e7034e212401e81de801f008c096800100162b9c00189a3217e2e845138aa1001e028c1838009000a2bca007c023025a00040058ae700061d7c4d1814d15d642b40e0816315e5002e011812d00061d7c00089a302a22ba402385350b2e2bcc005800f0ef61f848b980f90d4a2a82007c66f07de153c76f87eb0f763c4c25381c88017008c096800113462ba429a80030ebe05440a68aeb0186) (ReplayFast.packedGroup 0 0x8c0968001008e268c57480030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26879 : (runProg 6 (evenMask 217) (s26879,get4 s26879 0) p26879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h63 h64 h68 h72 h76 h78 h80 h84 h88 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1116,Z5308,Z1116,Z1116⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨Z2628,(R (R Z7335 u40 40) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z244,(R Z4138 u78 78),Z244,Z244⟩,⟨Z1346,(R (R Z5556 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2164,(R Z6450 u88 88),Z2164,Z2164⟩,⟨Z2820,(R Z7733 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4527,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),Z5774,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),(R Z6624 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u63 Z3018 63)⟩,⟨⟨Z830,(R Z5106 u78 78),Z830,Z830⟩,⟨Z1736,(R Z6004 u68 68),Z1736,Z1736⟩,⟨(R u49 Z2490 49),Z6910,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z5454,Z1155,Z1155⟩,⟨Z1969,Z6208,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7532,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨Z1375,(R (R Z5605 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2197,(R Z6484 u88 88),Z2197,Z2197⟩,⟨Z2869,(R Z7773 u40 40),Z2869,Z2869⟩⟩,⟨⟨Z557,(R (R Z4579 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1527 93),(R Z5817 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),(R Z6715 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u84 Z922 84),(R Z5141 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1784,Z6046,Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z7029,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R Z5484 u103 103),Z1203,Z1203⟩,⟨(R Z2002 u40 40),Z6278,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2757,(R Z7605 u40 40),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u103 103),Z4354,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R (R Z5650 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2229,Z6536,Z2229,Z2229⟩,⟨(R u113 Z2928 113),(R Z7813 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4660,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5860 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2361 109),(R Z6774 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u84 Z969 84),(R Z5173 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R Z7147 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z5517,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6392,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2782,(R (R Z7663 u40 40) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z4442,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2251 12),Z6584,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2982⟩,⟨⟨(R Z693 u16 16),Z4716,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5964 u68 68),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2435,(R (R Z6848 u40 40) u68 68),Z2435,Z2435⟩,Z3363⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5232 u60 60) u124 124),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1865,Z6120,Z1865,Z1865⟩,⟨(R u49 Z2587 49),Z7243,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z5425,Z1138,Z1138⟩,⟨(R Z1950 u40 40),Z6164,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7348,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4160 u78 78) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1353,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1353,Z1353⟩,⟨Z2175,(R Z6458 u88 88),Z2175,Z2175⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7742 u40 40),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4541 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z5790 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),Z6644,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,(R Z6012 u68 68),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6952,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,Z5462,Z1186,Z1186⟩,⟨Z1973,(R Z6246 u88 88),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R Z7541 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z307 8),Z4314,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1384,Z5621,Z1384,Z1384⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨(R u128 Z2877 128),Z7778,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4592 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1533 93),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),(R Z6741 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z926,(R Z5155 u78 78),Z926,Z926⟩,⟨Z1800,(R Z6054 u88 88),Z1800,Z1800⟩,⟨Z2522,Z7088,Z2522,Z2522⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨(R u8 Z1211 8),(R (R Z5491 u60 60) u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2070,(R Z6354 u88 88),Z2070,Z2070⟩,⟨Z2769,(R Z7610 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4359 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1412,Z5668,Z1412,Z1412⟩,⟨Z2235,Z6544,Z2235,Z2235⟩,Z2942⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4666,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),(R (R Z6818 u68 68) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3319⟩,⟨⟨Z979,(R Z5178 u78 78),Z979,Z979⟩,⟨Z1834,Z6086,Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R Z5524 u103 103),Z1321,Z1321⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨Z2786,(R Z7670 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4458 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u12 Z2260 12),Z6594,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z2992⟩,⟨⟨Z724,(R Z5060 u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5980 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6857 u40 40) u68 68),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3399⟩,⟨⟨(R u93 Z1076 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u68 68),Z6128,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2591 49),(R Z7265 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),Z5439,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,(R Z6186 u88 88),Z1957,Z1957⟩,⟨(R u84 Z2661 84),(R Z7370 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z283,(R Z4176 u78 78),Z283,Z283⟩,⟨Z1357,Z5577,Z1357,Z1357⟩,⟨Z2182,(R Z6466 u88 88),Z2182,Z2182⟩,⟨Z2841,(R Z7746 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z519 12),Z4547,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1504 29),Z5802,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z6020 u68 68),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6977 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,Z5474,Z1193,Z1193⟩,⟨Z1989,Z6254,Z1989,Z1989⟩,⟨Z2742,Z7547,Z2742,Z2742⟩⟩,⟨⟨Z320,Z4330,Z320,Z320⟩,⟨Z1396,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1396,Z1396⟩,⟨Z2218,Z6508,Z2218,Z2218⟩,⟨(R Z2889 u88 88),(R Z7798 u40 40),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4611 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),(R Z5833 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R Z6757 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3304 128)⟩,⟨⟨Z936,(R Z5161 u78 78),Z936,Z936⟩,⟨(R Z1814 u103 103),Z6062,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),(R Z7114 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1223 u20 20),(R (R Z5500 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6364,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2774,(R Z7636 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4384,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u12 Z1425 12),Z5678,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2239,Z6556,Z2239,Z2239⟩,Z2956⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4684 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1627 u16 16),(R Z5922 u40 40),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6832 u68 68),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3327⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6093,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z7181,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3884,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1328,Z5533,Z1328,Z1328⟩,⟨Z2150,(R Z6420 u40 40),Z2150,Z2150⟩,⟨(R u63 Z2796 63),(R Z7697 u40 40),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z472 12),Z4492,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1487 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,(R Z6604 u40 40),Z2279,Z2279⟩,(R Z2996 u124 124)⟩,⟨⟨(R u80 Z758 80),(R Z5088 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5988 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 Z2469 128),(R (R Z6861 u40 40) u68 68),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3432⟩,⟨⟨Z1091,Z5281,Z1091,Z1091⟩,⟨(R u45 Z1879 45),Z6136,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),Z7290,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),Z5447,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1965,Z6196,Z1965,Z1965⟩,⟨(R u84 Z2673 84),(R Z7505 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4183 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1364,Z5592,Z1364,Z1364⟩,⟨Z2186,(R Z6474 u88 88),Z2186,Z2186⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7769 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨(R u29 Z1508 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z907 u20 20),(R Z5132 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,Z6034,Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R Z7011 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),Z5479,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),(R Z6264 u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2751,(R Z7580 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4338 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1403,(R (R Z5640 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2222,Z6520,Z2222,Z2222⟩,⟨(R u49 Z2907 49),(R Z7803 u40 40),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),(R Z6768 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R Z960 u20 20),(R (R Z5166 u78 78) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,(R Z6070 u40 40),Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z7130,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z5511,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z6372 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,(R Z7653 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z429,(R (R Z4412 u60 60) u124 124),Z429,Z429⟩,⟨(R u84 Z1450 84),(R (R Z5695 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2244,(R Z6572 u40 40),Z2244,Z2244⟩,(R Z2968 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4709 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5956 u68 68),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6839 u68 68),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3335⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5216,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1855,Z6104,Z1855,Z1855⟩,⟨(R u49 Z2577 49),(R Z7227 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3963 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5547,Z1341,Z1341⟩,⟨Z2154,Z6436,Z2154,Z2154⟩,⟨(R u63 Z2804 63),(R Z7708 u40 40),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z495,Z4519,Z495,Z495⟩,⟨(R u93 Z1491 93),(R Z5764 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6612 u40 40),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5092 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1723,(R Z5996 u68 68),Z1723,Z1723⟩,⟨(R u128 Z2478 128),(R Z6893 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3439⟩,⟨⟨Z1107,(R (R Z5295 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z6144,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z7318,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,(R (R Z5310 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1946 u40 40),Z6156,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2649 u60 60),(R Z7336 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z247,(R Z4147 u78 78),Z247,Z247⟩,⟨Z1347,Z5557,Z1347,Z1347⟩,⟨Z2165,(R Z6452 u88 88),Z2165,Z2165⟩,⟨(R (R Z2834 u103 103) u127 127),Z7734,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z509 u76 76),Z4531,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6632,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5107 u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R Z6006 u68 68),Z1737,Z1737⟩,⟨(R u49 Z2492 49),(R Z6920 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,Z5455,Z1158,Z1158⟩,⟨Z1970,Z6224,Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z7537,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4243 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨Z2198,(R Z6486 u88 88),Z2198,Z2198⟩,⟨(R u128 Z2871 128),(R Z7774 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z558,(R (R Z4580 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1528 93),(R Z5819 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),(R (R Z6723 u40 40) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z923 84),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1788,Z6048,Z1788,Z1788⟩,⟨(R u113 Z2519 113),(R Z7045 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1204 8),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2003,Z6280,Z2003,Z2003⟩,⟨Z2763,(R Z7607 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z354 8),Z4356,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,Z5654,Z1409,Z1409⟩,⟨Z2230,(R Z6538 u40 40),Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z7825,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4662 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1580 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),(R (R Z6798 u40 40) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u84 Z970 84),(R Z5174 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R Z7148 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z6402 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,(R (R Z7664 u40 40) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4444,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z5711,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,Z6586,Z2253,Z2253⟩,Z2989⟩,⟨⟨(R Z694 u16 16),(R (R Z4722 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5968 u68 68),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6849 u68 68),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3368⟩,⟨⟨Z1042,(R (R Z5244 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1866 u68 68),(R Z6122 u88 88),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2588 49),(R Z7249 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z5427,Z1139,Z1139⟩,⟨Z1953,Z6172,Z1953,Z1953⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7354 u40 40),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4162 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1354,(R (R Z5569 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2176,(R Z6460 u88 88),Z2176,Z2176⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7743 u40 40),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4542 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6648,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,(R Z6014 u68 68),Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6960,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R Z5465 u103 103),Z1187,Z1187⟩,⟨Z1974,(R Z6248 u88 88),Z1974,Z1974⟩,⟨Z2731,(R Z7542 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),Z4316,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1385,(R (R Z5622 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2211,Z6500,Z2211,Z2211⟩,⟨Z2878,Z7780,Z2878,Z2878⟩⟩,⟨⟨(R Z562 u76 76),Z4596,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5828 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),(R Z6748 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z927,(R Z5158 u78 78),Z927,Z927⟩,⟨Z1811,(R Z6056 u88 88),Z1811,Z1811⟩,⟨(R u49 Z2523 49),(R Z7099 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1215 8),Z5492,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2073,(R Z6356 u88 88),Z2073,Z2073⟩,⟨Z2770,Z7616,Z2770,Z2770⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4360 u60 60) u124 124),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1413,(R (R Z5669 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2236,Z6548,Z2236,Z2236⟩,Z2946⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4668,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5886,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6821 u40 40) u68 68) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3320⟩,⟨⟨Z980,(R Z5179 u78 78),Z980,Z980⟩,⟨Z1838,Z6088,Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z7176 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3881,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1322,Z5525,Z1322,Z1322⟩,⟨Z2136,Z6414,Z2136,Z2136⟩,⟨Z2787,(R Z7671 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z465,(R (R Z4459 u60 60) u124 124),Z465,Z465⟩,⟨(R u93 Z1484 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2269,Z6596,Z2269,Z2269⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z747 u16 16),(R Z5064 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5982 u68 68) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6858 u40 40) u68 68),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3401⟩,⟨⟨(R u93 Z1077 93),Z5258,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u68 68),Z6130,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2602 113),(R Z7268 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1144 u88 88),(R (R Z5440 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,(R Z6188 u88 88),Z1960,Z1960⟩,⟨(R u84 Z2664 84),Z7390,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z292,(R (R (R Z4178 u60 60) u78 78) u124 124),Z292,Z292⟩,⟨Z1358,(R (R Z5578 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2183,(R Z6468 u88 88),Z2183,Z2183⟩,⟨Z2844,Z7748,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z522 12),Z4556,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1505 29),Z5803,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6681,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z883,(R Z5125 u78 78),Z883,Z883⟩,⟨Z1759,(R Z6022 u68 68),Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z6984 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,Z5476,Z1194,Z1194⟩,⟨Z1990,Z6256,Z1990,Z1990⟩,⟨Z2748,Z7550,Z2748,Z2748⟩⟩,⟨⟨Z340,Z4332,Z340,Z340⟩,⟨Z1400,(R Z5630 u103 103),Z1400,Z1400⟩,⟨Z2219,Z6512,Z2219,Z2219⟩,⟨Z2893,(R Z7799 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4612 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1556 29),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z6759 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R u49 Z2527 49),(R Z7120 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3857,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5501,Z1254,Z1254⟩,⟨(R (R Z2081 u72 72) u103 103),Z6366,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2775,(R (R Z7644 u40 40) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4392 u103 103),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1440,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1440,Z1440⟩,⟨Z2240,Z6560,Z2240,Z2240⟩,Z2964⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4697 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5926,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),(R Z6833 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3328⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1849,Z6094,Z1849,Z1849⟩,⟨Z2574,Z7183,Z2574,Z2574⟩,Z3641⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3885,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1330,Z5535,Z1330,Z1330⟩,⟨Z2151,Z6424,Z2151,Z2151⟩,⟨Z2797,(R Z7705 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4502 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u76 76),(R Z6606 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2997⟩,⟨⟨(R u80 Z759 80),(R Z5089 u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5990 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6863 u68 68),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3433⟩,⟨⟨Z1095,(R (R Z5282 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z6138 u40 40),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2612 113),Z7311,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5449,Z1148,Z1148⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨(R Z2675 u124 124),(R Z7514 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4194,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1368,(R (R Z5595 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2187,(R Z6476 u88 88),Z2187,Z2187⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7770 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z554,Z4573,Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨Z908,(R Z5133 u78 78),Z908,Z908⟩,⟨Z1763,Z6036,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R Z7012 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R Z5481 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),Z6268,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2754,(R Z7589 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4340 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1404,(R (R Z5644 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2223,Z6524,Z2223,Z2223⟩,⟨(R u49 Z2908 49),(R Z7809 u40 40),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5850 u60 60) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2357 109),(R Z6770 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z962,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z962,Z962⟩,⟨Z1821,(R Z6072 u40 40),Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z7133,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R Z5513 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,Z6382,Z2107,Z2107⟩,⟨Z2779,(R (R Z7660 u40 40) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z4433,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5698,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2246 12),Z6574,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4710 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1638 80),(R Z5958 u68 68),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2409 109),(R (R Z6840 u40 40) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3337⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5218,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1856,Z6106,Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7231 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4122 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z5548 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2156,Z6440,Z2156,Z2156⟩,⟨(R u63 Z2805 63),(R Z7709 u40 40),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z505,Z4520,Z505,Z505⟩,⟨(R u93 Z1492 93),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),(R Z6614 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5097 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1733,(R (R Z5998 u40 40) u68 68),Z1733,Z1733⟩,⟨(R u80 Z2479 80),Z6894,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3451⟩,⟨⟨Z1108,(R (R Z5300 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1920 u103 103),Z6146,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z7323,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1127,Z5421,Z1127,Z1127⟩,⟨(R Z1947 u40 40),Z6160,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7345 u40 40),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4156 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1348,(R Z5560 u103 103),Z1348,Z1348⟩,⟨Z2172,(R Z6454 u88 88),Z2172,Z2172⟩,⟨(R Z2835 u127 127),Z7735,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4532,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6634,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3041⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5109 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z6008 u68 68),Z1749,Z1749⟩,⟨(R u49 Z2499 49),Z6925,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5457,Z1167,Z1167⟩,⟨Z1971,Z6228,Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R Z7539 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4244 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1380,(R (R Z5614 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2199,(R Z6488 u88 88),Z2199,Z2199⟩,⟨Z2872,Z7776,Z2872,Z2872⟩⟩,⟨⟨(R Z559 u76 76),Z4584,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1530 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),(R Z6724 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u84 Z924 84),(R Z5146 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1789,Z6050,Z1789,Z1789⟩,⟨(R u113 Z2520 113),(R Z7060 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),(R Z5486 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2067,Z6284,Z2067,Z2067⟩,⟨Z2764,(R Z7608 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4357 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1410,(R (R Z5660 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2232,(R Z6540 u40 40),Z2232,Z2232⟩,⟨(R u113 Z2934 113),Z7835,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4663 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1581 93),Z5864,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u78 78),(R Z6809 u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1832,Z6082,Z1832,Z1832⟩,⟨(R u113 Z2552 113),Z7153,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z5521,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z6404 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2784,(R (R Z7665 u40 40) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨(R u29 Z1475 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2255 12),Z6588,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2990⟩,⟨⟨(R Z695 u16 16),(R (R Z4723 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1659,(R Z5974 u68 68),Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6850 u68 68),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3393⟩,⟨⟨(R u29 Z1044 29),Z5245,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u68 68),(R Z6124 u88 88),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2589 49),Z7254,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z5428 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨(R (R Z2654 u20 20) u60 60),Z7355,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4163 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1355,Z5573,Z1355,Z1355⟩,⟨Z2177,(R (R Z6462 u40 40) u88 88),Z2177,Z2177⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7744 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4543 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1502 29),Z5798,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5122 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z6016 u68 68),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R Z6974 u40 40) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,Z5467,Z1190,Z1190⟩,⟨Z1975,Z6250,Z1975,Z1975⟩,⟨Z2734,(R Z7543 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),Z4320,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1394,Z5623,Z1394,Z1394⟩,⟨Z2212,(R Z6502 u40 40),Z2212,Z2212⟩,⟨(R u128 Z2880 128),Z7789,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4607,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R (R Z6752 u68 68) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z929,(R Z5159 u78 78),Z929,Z929⟩,⟨(R Z1812 u103 103),Z6058,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z7110 u40 40) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1217 8),(R (R Z5496 u60 60) u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6360,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2772,Z7625,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4364,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u12 Z1416 12),Z5676,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,Z2952⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4682 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5902,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),(R (R Z6822 u68 68) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325⟩,⟨⟨Z988,(R (R (R Z5180 u60 60) u78 78) u124 124),Z988,Z988⟩,⟨Z1845,Z6090,Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z7177,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3882,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1323,Z5526,Z1323,Z1323⟩,⟨Z2144,Z6416,Z2144,Z2144⟩,⟨Z2793,(R Z7680 u88 88),Z2793,Z2793⟩⟩,⟨⟨(R u12 Z470 12),Z4472,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1485 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2270,(R Z6601 u40 40),Z2270,Z2270⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z748 u16 16),(R Z5067 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5984 u68 68) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6859 u40 40) u68 68),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3403⟩,⟨⟨(R u93 Z1082 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z6132,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7275,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1145 u88 88),Z5441,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1962,Z6192,Z1962,Z1962⟩,⟨(R u84 Z2667 84),(R Z7493 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4179 u60 60) u78 78) u124 124),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1359,(R (R Z5581 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2184,(R Z6470 u88 88),Z2184,Z2184⟩,⟨Z2847,Z7752,Z2847,Z2847⟩⟩,⟨⟨Z531,(R Z4558 u103 103),Z531,Z531⟩,⟨(R u29 Z1506 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z904 u20 20),(R Z5129 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1760,(R Z6024 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R Z7001 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),Z5477,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1994,Z6260,Z1994,Z1994⟩,⟨Z2749,Z7559,Z2749,Z2749⟩⟩,⟨⟨Z343,Z4334,Z343,Z343⟩,⟨Z1401,Z5633,Z1401,Z1401⟩,⟨Z2220,Z6516,Z2220,Z2220⟩,⟨(R u49 Z2895 49),(R Z7800 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z569 12),Z4616,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5840 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2338 45),(R Z6766 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z958 u20 20),(R Z5163 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1817 u103 103),Z6066,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2528 49),Z7124,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2082 u72 72),Z6368,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2776,(R Z7645 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z406,Z4408,Z406,Z406⟩,⟨(R u84 Z1441 84),(R (R Z5690 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,Z2965⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4699 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5942,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6834 u68 68),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3331⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1850,Z6096,Z1850,Z1850⟩,⟨Z2575,(R Z7207 u40 40),Z2575,Z2575⟩,Z3642⟩⟩,⟨⟨⟨Z218,Z3886,Z218,Z218⟩,⟨Z1333,(R (R Z5539 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2152,Z6432,Z2152,Z2152⟩,⟨(R u63 Z2801 63),(R Z7706 u40 40),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z476,(R (R Z4503 u60 60) u124 124),Z476,Z476⟩,⟨(R u93 Z1489 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6608 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z2998 u124 124)⟩,⟨⟨Z776,(R Z5090 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),(R Z6867 u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3434⟩,⟨⟨Z1096,Z5283,Z1096,Z1096⟩,⟨Z1894,(R Z6140 u40 40),Z1894,Z1894⟩,⟨(R u113 Z2613 113),(R Z7312 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,(R (R Z5451 u60 60) u124 124),Z1149,Z1149⟩,⟨Z1967,(R Z6202 u40 40),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z7523 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4196,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1369,Z5596,Z1369,Z1369⟩,⟨Z2188,(R Z6478 u88 88),Z2188,Z2188⟩,⟨Z2867,(R Z7771 u40 40),Z2867,Z2867⟩⟩,⟨⟨Z555,Z4576,Z555,Z555⟩,⟨(R u29 Z1510 29),Z5812,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z6696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u84 Z920 84),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z7013 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),(R Z5482 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2000 u40 40),Z6272,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2755,(R Z7597 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4342,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R (R Z5647 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2224,Z6528,Z2224,Z2224⟩,⟨(R u113 Z2921 113),(R Z7810 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1567 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),(R (R Z6771 u40 40) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u84 Z967 84),(R (R Z5170 u78 78) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,Z6074,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z7145 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z5514,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6384,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2780,(R (R Z7661 u40 40) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z6576,Z2247,Z2247⟩,Z2978⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4711 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5960 u68 68),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2412 109),(R Z6841 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3339⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5219 u60 60) u124 124),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1858,Z6114,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z7234 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4130 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z5553,Z1343,Z1343⟩,⟨Z2158,Z6442,Z2158,Z2158⟩,⟨(R u63 Z2807 63),(R Z7710 u40 40),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4523 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),Z5770,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),(R Z6616 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1734,(R (R Z6000 u40 40) u68 68),Z1734,Z1734⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6901,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3452⟩,⟨⟨Z1111,(R (R Z5304 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R Z7324 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z5424,Z1128,Z1128⟩,⟨(R Z1948 u40 40),Z6162,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2651 u20 20),Z7346,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4159 u78 78) u103 103),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1349,(R Z5561 u103 103),Z1349,Z1349⟩,⟨Z2174,(R Z6456 u88 88),Z2174,Z2174⟩,⟨(R Z2836 u103 103),(R Z7741 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4538,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6640,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3045⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5111 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1750,(R Z6010 u68 68),Z1750,Z1750⟩,⟨(R u49 Z2505 49),(R Z6951 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z1172,(R (R Z5461 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1972,Z6244,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z7540 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z304 8),Z4246,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1383,Z5615,Z1383,Z1383⟩,⟨Z2203,Z6494,Z2203,Z2203⟩,⟨(R u128 Z2874 128),Z7777,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4591 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5824 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),(R (R Z6740 u40 40) u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3209⟩,⟨⟨(R u84 Z925 84),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1799,Z6052,Z1799,Z1799⟩,⟨(R u113 Z2521 113),(R Z7087 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z5490,Z1210,Z1210⟩,⟨Z2068,Z6288,Z2068,Z2068⟩,⟨Z2768,(R Z7609 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4358 u60 60) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1411,Z5667,Z1411,Z1411⟩,⟨Z2233,Z6542,Z2233,Z2233⟩,⟨(R u113 Z2939 113),Z7844,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4664 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),(R (R Z6810 u40 40) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R u84 Z972 84),(R Z5176 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1833,Z6084,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z7154,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5523,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6408,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,(R Z7668 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z459,(R (R Z4457 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1477 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2257 12),Z6592,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z2991⟩,⟨⟨Z696,(R (R Z4724 u60 60) u124 124),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5978 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6856 u40 40) u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3395⟩,⟨⟨(R u93 Z1070 93),Z5248,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u68 68),Z6126,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2590 49),(R Z7257 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),Z5433,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z6184,Z1956,Z1956⟩,⟨Z2660,(R Z7362 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z267,(R Z4175 u78 78),Z267,Z267⟩,⟨Z1356,(R (R Z5574 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2178,(R (R Z6464 u40 40) u88 88),Z2178,Z2178⟩,⟨Z2840,(R Z7745 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4544 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1503 29),(R (R Z5799 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5123 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z6018 u68 68),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6975 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,(R (R Z5470 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1976,Z6252,Z1976,Z1976⟩,⟨Z2736,(R Z7544 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z310 8),Z4326,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1395,(R Z5626 u103 103),Z1395,Z1395⟩,⟨Z2217,(R Z6504 u40 40),Z2217,Z2217⟩,⟨(R u128 Z2883 128),(R Z7797 u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z564,Z4608,Z564,Z564⟩,⟨(R u29 Z1554 29),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),(R (R Z6756 u40 40) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z934,(R Z5160 u78 78),Z934,Z934⟩,⟨(R Z1813 u103 103),Z6060,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),(R Z7111 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3850,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1221 8),Z5499,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6362,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2773,(R (R Z7635 u40 40) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4382,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u12 Z1419 12),(R (R Z5677 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,Z2953⟩,⟨⟨Z618,(R (R Z4683 u60 60) u124 124),Z618,Z618⟩,⟨Z1606,Z5910,Z1606,Z1606⟩,⟨(R u45 Z2393 45),(R (R Z6831 u40 40) u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3326⟩,⟨⟨(R u84 Z1017 84),(R Z5183 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1846,Z6092,Z1846,Z1846⟩,⟨(R u113 Z2557 113),(R Z7180 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3883,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1327,(R (R Z5529 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2145,(R Z6418 u40 40),Z2145,Z2145⟩,⟨(R u63 Z2795 63),(R Z7689 u40 40),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u12 Z471 12),Z4476,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1486 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,(R Z6602 u40 40),Z2273,Z2273⟩,(R Z2995 u124 124)⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5986 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2468 80),(R (R Z6860 u40 40) u68 68),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3405⟩,⟨⟨(R u93 Z1083 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),Z6134,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),Z7285,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,Z5445,Z1146,Z1146⟩,⟨Z1963,Z6194,Z1963,Z1963⟩,⟨(R u84 Z2670 84),(R (R Z7504 u40 40) u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4180 u60 60) u78 78) u124 124),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,(R (R Z5584 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2185,(R Z6472 u88 88),Z2185,Z2185⟩,⟨Z2853,Z7761,Z2853,Z2853⟩⟩,⟨⟨Z550,Z4566,Z550,Z550⟩,⟨(R u29 Z1507 29),Z5807,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z6684,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z906 u20 20),(R Z5131 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z7009 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(R Z6262 u40 40),Z1996,Z1996⟩,⟨Z2750,(R (R Z7570 u40 40) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u72 72),Z4336,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1402,Z5639,Z1402,Z1402⟩,⟨Z2221,Z6518,Z2221,Z2221⟩,⟨(R u49 Z2902 49),(R Z7801 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4624 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),(R (R Z6767 u68 68) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z959 u20 20),(R (R Z5165 u78 78) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨(R u49 Z2529 49),(R Z7129 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1267 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R Z6370 u40 40),Z2083,Z2083⟩,⟨Z2777,(R (R Z7652 u40 40) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4411 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1444 84),Z5694,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2242,(R Z6570 u40 40),Z2242,Z2242⟩,(R Z2967 u60 60)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4700 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5954 u68 68),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),(R Z6835 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3333⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z5213,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1852,Z6102,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z7212,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3946,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R Z5543 u103 103),Z1336,Z1336⟩,⟨Z2153,Z6434,Z2153,Z2153⟩,⟨(R u63 Z2802 63),(R Z7707 u40 40),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z478,(R (R Z4504 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1490 93),Z5759,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6610 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z2999⟩,⟨⟨(R u80 Z813 80),(R Z5091 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,(R Z5994 u68 68),Z1712,Z1712⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6876 u68 68),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3437⟩,⟨⟨Z1099,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1099,Z1099⟩,⟨(R u109 Z1905 109),Z6142,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z7313,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,Z5452,Z1154,Z1154⟩,⟨Z1968,(R Z6204 u40 40),Z1968,Z1968⟩,⟨(R Z2705 u61 61),(R Z7531 u40 40),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4212,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1370,Z5599,Z1370,Z1370⟩,⟨Z2189,(R Z6480 u88 88),Z2189,Z2189⟩,⟨(R u128 Z2868 128),(R Z7772 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z556,(R (R Z4577 u60 60) u124 124),Z556,Z556⟩,⟨Z1526,(R (R Z5814 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u109 Z2325 109),(R Z6714 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u84 Z921 84),(R Z5139 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1770,Z6040,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z7017,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R Z5483 u103 103),Z1200,Z1200⟩,⟨(R Z2001 u40 40),Z6274,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2756,Z7598,Z2756,Z2756⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4344,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,Z5648,Z1407,Z1407⟩,⟨Z2225,Z6534,Z2225,Z2225⟩,⟨(R u113 Z2927 113),(R Z7812 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5857 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2360 109),(R Z6772 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u84 Z968 84),(R Z5172 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1826,Z6076,Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R Z7146 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),Z5515,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6388,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2781,(R (R Z7662 u40 40) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),(R Z4437 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z6580,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2979⟩,⟨⟨(R Z692 u16 16),(R (R Z4712 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u80 Z1644 80),(R Z5962 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2421 109),(R Z6842 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3361⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z5220,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1861,Z6118,Z1861,Z1861⟩,⟨(R u49 Z2586 49),(R Z7240 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4132 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,Z5554,Z1345,Z1345⟩,⟨Z2159,Z6444,Z2159,Z2159⟩,⟨Z2817,Z7725,Z2817,Z2817⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4524 u103 103),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),(R Z6620 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u63 Z3017 63)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5104 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1735,(R Z6002 u68 68),Z1735,Z1735⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6905 u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3454⟩,⟨⟨Z1114,(R (R Z5307 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1931,Z6150,Z1931,Z1931⟩,⟨Z2626,Z7325,Z2626,Z2626⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26879 ok26879)
