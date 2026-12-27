import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7969876242132420296752) (lf 90117)) (node (lf 1035923583015338118) (lf 7084261372214724771856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503777927) (lf 1098963530625744908) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1153049057083326472) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 7379508363183486566428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1495254455284219916) (lf 15838961772) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 15906726061) (lf 1153035863346249742) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389090457605750792) (lf 864780749122306076) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025301) (lf 7896017206044386557996) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 138005085356148) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 114360215797796) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675913) (lf 864790088998453300) (lf 1543675913) (lf 1543675913)) (node (lf 532543) (lf 7896161336625625464904) (lf 532543) (lf 532543)) (node (lf 1810643) (lf 90169080578056) (lf 1810643) (lf 1810643)) (node (lf 17249067233) (lf 17181769832) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1044942878038360132) (lf 1335443)) (node (lf 3154485291) (lf 7379481334988652527632) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 792718756500865044) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 129751768203276) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 8265105201110486532124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 972867689868099620) (lf 16040648847) (lf 16040648847)) (node (lf 1958063) (lf 7969786154746709934100) (lf 1958063) (lf 1958063))) (node (node (lf 936845489248256136) (lf 1144021518205829148) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1396180759831953430) (lf 9371909854331165917228) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 65426780905495) (lf 936857579513495579) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 17181229094) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020865789331144716) (lf 963875879145439267) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1144019871287591070) (lf 1130485978969063432) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832803997) (lf 7969732104954111623176) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 828759099465662500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8560262135479863541828) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 7822320286348798918672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125705) (lf 1130511268676403222) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 1153035863212032012) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961376916589078724614) (lf 702640711203520528) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524526737) (lf 9371729702649489375262) (lf 97318524526737) (lf 97318524526737)) (node (lf 1843409) (lf 1130531060959739942) (lf 1843409) (lf 1843409)) (node (lf 15906709713) (lf 8560027923010472411158) (lf 15906709713) (lf 15906709713))) (node (node (lf 3557007381) (lf 963877533244899358) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 9371846805035894243374) (lf 1548443) (lf 1548443)) (node (lf 8191327264458147414166) (lf 1130537662458789992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985273) (lf 15570763880) (lf 17248985273) (lf 17248985273))) (node (node (lf 10551960982613777399822) (lf 1008916274136809539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 972862740790706184) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1153018270757289992) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 1153049058962374692) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 8264852999531353325596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 1507483) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 129751902421006) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745353871) (lf 963859940119330832) (lf 11745353871) (lf 11745353871)) (node (lf 1089970077883973778) (lf 7896161313535881281566) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16309215443) (lf 1130522265537675312) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 9002803823975835500566) (lf 7852679251) (lf 7852679251))) (node (node (lf 954862087519248516) (lf 954857689941966892) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 7896161325630509187124) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 7969624018563054534664) (lf 119311441764553) (lf 119311441764553)) (node (lf 25502318700) (lf 17181491270) (lf 25502318700) (lf 25502318700))) (node (node (lf 3557138469) (lf 1144031966183538774) (lf 3557138469) (lf 3557138469)) (node (lf 954873085387358340) (lf 747682759690207244) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 141302345441489) (lf 7969885227341442498568) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 8781587019075087368230) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 7969885249331675054128) (lf 1106053)) (node (lf 2617548809) (lf 8264852992934283558928) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 747682759824424974) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 7379562406379015110684) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730827) (lf 16846323828) (lf 16040730827) (lf 16040730827)) (node (lf 69826438324271) (lf 90169885884436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114908697059469) (lf 900805692213452828) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 7822284272944942678060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 936856485035114564) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 134151425392676) (lf 16443416757) (lf 16443416757))) (node (node (lf 153933104447496) (lf 900827139937992756) (lf 153933104447496) (lf 153933104447496)) (node (lf 516143) (lf 9371909869724328706120) (lf 516143) (lf 516143)) (node (lf 1827027) (lf 107761266884616) (lf 1827027) (lf 1827027)) (node (lf 141304358772929) (lf 17181802604) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 140751448506448) (lf 4630585349)) (node (lf 11611234443) (lf 9371729694952907980816) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 1130522263658627092) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 1153011673955860492) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 6641602572536254922782) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 140748494503963) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040911023) (lf 90170020102166) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 810734798842003486) (lf 5570207763) (lf 5570207763)) (node (lf 499763) (lf 7822230230848925761582) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 1044949473161969744) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365782) (lf 114361021104176) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 103914386137229) (lf 1008911880586788928) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028284) (lf 1130493675550572552) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 7231871349203642138632) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 891813892295540772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 8560226107782356140102) (lf 2617368583)) (node (lf 97318390292645) (lf 7896161305839299887120) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1098963531296833558) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 6124994650483552600078) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 878297594512916496) (lf 9731956875) (lf 9731956875)) (node (lf 11879702673) (lf 7896017198347805163550) (lf 11879702673) (lf 11879702673)) (node (lf 123709085524113) (lf 1130537658029604902) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906513073) (lf 6494001593950499291158) (lf 15906513073) (lf 15906513073))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 9076798001593970114710) (lf 1130537662727225452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248887001) (lf 2097336) (lf 17248887001) (lf 17248887001))) (node (node (lf 999886538786652302) (lf 963886874261880899) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 1062934733338279944) (lf 1614019) (lf 1614019)) (node (lf 53332690018385) (lf 972878683709308936) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 7969786164642314584102) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 1140924421) (lf 1140924421)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 16845930564) (lf 1663115) (lf 1663115)) (node (lf 1908937) (lf 828752500919402510) (lf 1908937) (lf 1908937))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363464594523139899412) (lf 9371909846634584522782) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1744981) (lf 1130533260654116912) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 936849887629803542) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 1008913530458210348) (lf 5838725143) (lf 5838725143)) (node (lf 499765) (lf 9371909858729212428340) (lf 499765) (lf 499765)) (node (lf 14564384969) (lf 6493893499862860808200) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 130855843250256) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436549) (lf 5829873768000938803216) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 101165472776204) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 7969930263337716285448) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506477) (lf 1153049059096592422) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 8781587024572645507120) (lf 1597573)) (node (lf 7046750217) (lf 7084324422609508073488) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 1071941932995690510) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 90169349013516) (lf 7315726437) (lf 7315726437))) (node (node (lf 1946263563) (lf 3178869) (lf 1946263563) (lf 1946263563)) (node (lf 131403519221927) (lf 9371810766343270563868) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 2097307) (lf 14027382927) (lf 14027382927)) (node (lf 17114718443) (lf 118757188632596) (lf 17114718443) (lf 17114718443))) (node (node (lf 97316510998665) (lf 954870333855924252) (lf 97316510998665) (lf 97316510998665)) (node (lf 3422871575) (lf 7822320301741961707564) (lf 3422871575) (lf 3422871575)) (node (lf 9003002018649834406036) (lf 1130531062973005892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800691) (lf 12349390886) (lf 8523800691) (lf 8523800691))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 9371954912317672259668) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 127552476479496) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 17181868148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 140753327554668) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 7896017190651223769104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754491495030974873608) (lf 140754333892628) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477615) (lf 7895981169550786134046) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 101166211096614) (lf 1712209) (lf 1712209)) (node (lf 16040960177) (lf 114359276273686) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161191059) (lf 900806791725080606) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 7379562416274619760686) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 1130531064315183192) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001705) (lf 130853695766576) (lf 17249001705) (lf 17249001705))) (node (node (lf 990878240020267148) (lf 1144019869408149568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 1130500272620437512) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523603999) (lf 1153012773199069192) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 140749837729828) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 1153049061244076102) (lf 9597689991)) (node (lf 103915728511141) (lf 9371909838938003128336) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668971721) (lf 11006148635) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781959) (lf 90169483231246) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671497359) (lf 878307490117713936) (lf 10671497359) (lf 10671497359)) (node (lf 12953460881) (lf 7822284265248361283614) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 101166882185264) (lf 5839167571) (lf 5839167571)) (node (lf 17248690353) (lf 7969741119849947774998) (lf 17248690353) (lf 17248690353))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 7822284277342989189172) (lf 2056371) (lf 2056371)) (node (lf 53332287348809) (lf 5239505895649074839560) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913527000) (lf 127556503011396) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 303139) (lf 1144030862041055267) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1130538755527983112) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 140749837500424) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408159) (lf 972878685722574886) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598025) (lf 3162467) (lf 598025) (lf 598025)) (node (lf 26941189316623) (lf 8264916049926136627228) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315480645) (lf 13959299099) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 7674638246268285353998) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 734173611149213724) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973740181) (lf 7379481350381815316524) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 140754334122032) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 9076770944255903072278) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 900827139535339566) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905638600) (lf 81372987424776) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1720444884026638398) (lf 127557845188696) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1026919682161262724) (lf 7379400270195359711248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 936833944040112140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 1153035862943596552) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 936849889374634032) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 9003056039848619868208) (lf 1597575)) (node (lf 7046832137) (lf 8264916043329066860560) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 9932333076) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 107761535320076) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020038157) (lf 3211639) (lf 3020038157) (lf 3020038157)) (node (lf 105015105872015) (lf 9371846795140289593372) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 792723704772952100) (lf 16040681671) (lf 16040681671)) (node (lf 1958119) (lf 135249863294996) (lf 1958119) (lf 1958119))) (node (node (lf 792713258540826760) (lf 1008892084880957468) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1396149972701069334) (lf 7896161321232462676012) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1761367) (lf 1130537660042870852) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 127554489745446) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 1130481580922486792) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 135249057988616) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 7231871364596804927524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 1153030369411907652) (lf 11074117765)) (node (lf 59926672416781) (lf 7822284257551779889168) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1130494776001740822) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 972878683977744396) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 936839992360697894) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248936145) (lf 17181098006) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 954870333990141982) (lf 1220629) (lf 1220629)) (node (lf 11584834534455200006170) (lf 9371810776238875213870) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 118211661586583) (lf 140754334449752) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 13154844740) (lf 16577798329) (lf 16577798329))) (node (node (lf 1302559) (lf 954873077803057219) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 1130511267736879112) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 7674638242969750470664) (lf 15101321375) (lf 15101321375)) (node (lf 3522833) (lf 8560181053094384680996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 7084261378811794538524) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 16845684774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 900827137522073616) (lf 11745222795) (lf 11745222795)) (node (lf 942131) (lf 7822320294045380313118) (lf 942131) (lf 942131)) (node (lf 102158438002440724053245970) (lf 891809493645049904) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153052362329948336) (lf 7674638250666331865110) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 810733704834072708) (lf 864785690951942188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 7822320306140008218676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288981) (lf 6124949611188743929864) (lf 6510288981) (lf 6510288981)) (node (lf 1153055660596461752) (lf 114362497499206) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1368227) (lf 1008923970718318659) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 698139315498287116) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490641) (lf 8560172030501967134728) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522847) (lf 8560172046994641551398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900799099506311300) (lf 3309923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810471) (lf 7895990175650529263644) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315529741) (lf 14496784472) (lf 7315529741) (lf 7315529741)) (node (lf 7315742765) (lf 972878684111962126) (lf 7315742765) (lf 7315742765))) (node (node (lf 44533509398537) (lf 878296495806578716) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916265447573) (lf 9371729710346070769708) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623764) (lf 127555698122856) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 96768029491236) (lf 7852564533) (lf 7852564533))) (node (node (lf 117658348609682) (lf 1008913530592428078) (lf 117658348609682) (lf 117658348609682)) (node (lf 12685058205) (lf 9371900858127027437632) (lf 12685058205) (lf 12685058205)) (node (lf 680011) (lf 82472499068936) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 135254426697816) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 843815) (lf 9371648630159615164432) (lf 843815) (lf 843815)) (node (lf 13490512007) (lf 1130531059214909452) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 1071957878195994672) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 8560172052492199690288) (lf 286725)) (node (lf 126455045701766) (lf 7379409277394614468624) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486466154191170060422) (lf 140747891376140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 7896017197248293535772) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1495254454881517580) (lf 16846258284) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 15906676909) (lf 82473304375316) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605734408) (lf 864776894858919964) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 138005219573878) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 118758262374436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972877333) (lf 878307492533633076) (lf 5972877333) (lf 5972877333)) (node (lf 4362592303) (lf 8265096218100487585864) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 91268592222216) (lf 1810635) (lf 1810635)) (node (lf 17249067201) (lf 130857722298476) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597587) (lf 3162439) (lf 140750643200068) (lf 1597587)) (node (lf 3154468875) (lf 7822203192758487072784) (lf 3154468875) (lf 3154468875)) (node (lf 48933166948361) (lf 138001058529300) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 135249326424076) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3375485) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 9371909845535072895004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 1044925283906158628) (lf 16040845455) (lf 16040845455)) (node (lf 17114718443) (lf 1153029266679037972) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845489248239752) (lf 878296495940796446) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953526453) (lf 9371954890327439704108) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215151174) (lf 1130531063107223622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 12349472816) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279038238836817932) (lf 963875884313002048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 10402988040) (lf 1581121) (lf 1581121)) (node (lf 123160135106716) (lf 1153011673687425032) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326211) (lf 7969786163542802956324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1153040265016705092) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 7896107262643771342864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 972862741730230294) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1153040261258608652) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 734173610343907344) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 7084360459103108497438) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 1062940781927301158) (lf 15101206673) (lf 15101206673)) (node (lf 15906709681) (lf 8707601875600417259542) (lf 15906709681) (lf 15906709681))) (node (node (lf 5704491029) (lf 1008893184392323102) (lf 5704491029) (lf 5704491029)) (node (lf 2056381) (lf 7896161322331974303790) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571222) (lf 1130538761970434152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580633) (lf 15839199340) (lf 16443580633) (lf 16443580633))) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 1130522262853320712) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 882806691161735176) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 1153051257985663012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 9371657643955939688476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 2056376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908965) (lf 130851414065166) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 963849490866397200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 8265096195010743402526) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1044931880975925296) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 9076590800270807924758) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 963864884029186092) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 8265096207105371308084) (lf 532541) (lf 532541)) (node (lf 14564384981) (lf 8559919828922833928200) (lf 14564384981) (lf 14564384981)) (node (lf 25502318652) (lf 118761215164496) (lf 25502318652) (lf 25502318652))) (node (node (lf 3557072901) (lf 1144037461594194016) (lf 3557072901) (lf 3557072901)) (node (lf 1026930679425286276) (lf 1130494775330652172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191888) (lf 8560181037701221892104) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391789) (lf 1153035864956862502) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1153030368069730352) (lf 1138821)) (node (lf 7046750245) (lf 9371657637358869921808) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 792718756098211854) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 7674512144379207122956) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3309935) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 7822284264148849655836) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415695) (lf 16510050422) (lf 14027415695) (lf 14027415695)) (node (lf 69826438291503) (lf 96766955749396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97316511015049) (lf 900827138327379996) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002839869819446395028) (lf 7896071249239915102252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 972885282054144068) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 135250937036836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 153937533648916) (lf 954862087988478004) (lf 153937533648916) (lf 153937533648916)) (node (lf 516127) (lf 9371954905720602493000) (lf 516127) (lf 516127)) (node (lf 1827019) (lf 108860778528776) (lf 1827019) (lf 1827019)) (node (lf 2105569) (lf 135255903092846) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1044953873154637912) (lf 1409392645)) (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1044920335634071572) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1153012773467504652) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719405) (lf 7084324430306089467934) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065159822) (lf 140748495478820) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718383) (lf 96767089967126) (lf 17114718383) (lf 17114718383))) (node (node (lf 82814444134824463330082835) (lf 864780749256523806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499755) (lf 7896017207143898185774) (lf 499755) (lf 499755)) (node (lf 119311441748119) (lf 1062963871671484496) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001717) (lf 118759067680816) (lf 17249001717) (lf 17249001717))) (node (node (lf 121506572181645) (lf 1008911876090257472) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702576) (lf 747682759421771784) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338079) (lf 7674593206973476683784) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 972878685588357156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 8707800060372300988486) (lf 4764852231)) (node (lf 97318390292621) (lf 8265096187314162008080) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 1130537656955863062) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 6493929531958414721038) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 810737552788455440) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 8264952079822667284510) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 1130538757541249062) (lf 14027399313) (lf 14027399313)) (node (lf 17248886993) (lf 828753600967917590) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516339626131) (lf 1144001175226966046) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 9371909855430677545006) (lf 2056383) (lf 2056383)) (node (lf 1777753) (lf 140754334613612) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 108864805060676) (lf 17248886969) (lf 17248886969))) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 1130533257969762312) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 1044936277747367944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 8560081975002093977638) (lf 3490077) (lf 3490077)))) (node (node (node (lf 139273) (lf 3490145) (lf 139273) (lf 139273)) (node (lf 26941189349415) (lf 7379472334386467536924) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436432453) (lf 13288128539) (lf 5436432453) (lf 5436432453)) (node (lf 7449976939) (lf 7674593210272011567118) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 1144003925214478352) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950764785700) (lf 9371954882630858309662) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135158293) (lf 1130537658700693552) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1044936278686892054) (lf 16577880243) (lf 16577880243))) (node (node (lf 188423) (lf 1144008871808360492) (lf 188423) (lf 188423)) (node (lf 4094009373) (lf 9371954894725486215220) (lf 4094009373) (lf 4094009373)) (node (lf 15101272277) (lf 828740405888663560) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640414) (lf 134154378182736) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810742502000967812) (lf 6346382602065745772560) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504451858498) (lf 138001058463756) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1153045214564909264) (lf 8560226073697495678984) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359023) (lf 1153051258119880742) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1153035865627951152) (lf 1138823)) (node (lf 3288637449) (lf 7379472327789397770256) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 1130534357884059662) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140957189) (lf 3195253) (lf 1140957189) (lf 1140957189)) (node (lf 105015240155279) (lf 7822320292945868685340) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845521) (lf 2097403) (lf 16040845521) (lf 16040845521)) (node (lf 1958123) (lf 127553281785876) (lf 1958123) (lf 1958123))) (node (node (lf 114908697043081) (lf 963859940924637212) (lf 114908697043081) (lf 114908697043081)) (node (lf 7986372647) (lf 7896107278036934131756) (lf 7986372647) (lf 7986372647)) (node (lf 9002984002601856041108) (lf 1062957274601717828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 107763280150566) (lf 8523800679) (lf 8523800679))) (node (node (lf 253979) (lf 1144013269854871604) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 9371954913417183887446) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 129751499767816) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 17181884534) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 7674737355146901635140) (lf 11074084997)) (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 10403102742) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 7969786150348663422988) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907479523466) (lf 3383707) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719377) (lf 8264916051025648255006) (lf 3288719377) (lf 3288719377)) (node (lf 6510223433) (lf 138001058676774) (lf 6510223433) (lf 6510223433)) (node (lf 17248936169) (lf 118757322850326) (lf 17248936169) (lf 17248936169))) (node (node (lf 12013723795) (lf 900827138461597726) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 7822284274044454305838) (lf 516123) (lf 516123)) (node (lf 119311441649815) (lf 1130533263338471512) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 134152230699056) (lf 17249001689) (lf 17249001689))) (node (node (lf 990895282651873428) (lf 1144019866924638272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 101165472743432) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 828759097586614280) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 7305793448880598712356) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 8560262142076933308496) (lf 10134560903)) (node (lf 97318390243469) (lf 9371954874934276915216) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 11007123492) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 91268994875406) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 900799095143424016) (lf 11745239183) (lf 11745239183)) (node (lf 864788446912544912) (lf 7896071241543333707806) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 138001058758704) (lf 5704933395) (lf 5704933395)) (node (lf 1153052362330144976) (lf 8781397859094644441110) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117108525670533) (lf 810742501865848876) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 7896071253637961613364) (lf 1400987) (lf 1400987)) (node (lf 6510288983) (lf 5460866824533992112136) (lf 6510288983) (lf 6510288983)) (node (lf 1153056760913395896) (lf 129755526299716) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 319523) (lf 1144030864524427348) (lf 319523) (lf 319523)) (node (lf 5704851525) (lf 140747891343368) (lf 5704851525) (lf 5704851525)) (node (lf 193520556769360) (lf 7305793433487435923464) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440927) (lf 1044936279760633894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110510650499207) (lf 3195235) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026184060967) (lf 9371720694350722990108) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315480589) (lf 13959913552) (lf 7315480589) (lf 7315480589)) (node (lf 9224444023324234301610) (lf 7969786151448175050766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 711654507528044572) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 7822203208151649861676) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 107764488822852) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 1153040261929697302) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532423) (lf 1008901980485435427) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 9371846814931498893376) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 6493920521460625080328) (lf 778323) (lf 778323)) (node (lf 14093884494345342271550) (lf 129756868477016) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526040113556504708) (lf 7822122127965194256400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 972862741059141644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925349) (lf 8560262102494514708488) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 972878686393663536) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1153051258790969392) (lf 1204363)) (node (lf 1333091880531165192) (lf 9371720687753653223440) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 48933703852101) (lf 738675560972320788) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549))) (node (node (lf 1946263557) (lf 3252619) (lf 1946263557) (lf 1946263557)) (node (lf 131403384938639) (lf 7896161312436369653788) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 1130500274499485732) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 17181081620) (lf 16040911023) (lf 16040911023))) (node (node (lf 936828446616682632) (lf 1008913529384468508) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1396180759832051750) (lf 8265096202707324796972) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 65426915254343) (lf 1107993270875504708) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783987) (lf 129753513033766) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 954868685058244672) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956932425629850) (lf 17180983304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 7969741127546529169444) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 7969930296323065118788) (lf 13221601413)) (node (lf 59926403915789) (lf 7896071233846752313360) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 792718756635082774) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 140749837533196) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 3539327) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737416605713) (lf 7822203200455068467230) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513262256791027728) (lf 972868789379727398) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248936113) (lf 828752501456273430) (lf 17248936113) (lf 17248936113))) (node (node (lf 1946329107) (lf 963857187447529502) (lf 1946329107) (lf 1946329107)) (node (lf 1564861) (lf 7822320302841473335342) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 1062977065811017832) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577667257) (lf 13289062470) (lf 16577667257) (lf 16577667257))) (node (node (lf 10551816850382935736334) (lf 954873085252239432) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231119024) (lf 1130512367248523272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827031) (lf 7969786148149640167432) (lf 1827031) (lf 1827031)) (node (lf 3391763) (lf 8560262117887677497380) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7379409283991684235292) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 11812429872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621353597059760200) (lf 114358739402766) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911367) (lf 954852740864573456) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 7896107270340352737310) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130512369932877872) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362061512880) (lf 7969786155846221561878) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 954848892909928580) (lf 878307491996762156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 7896107282434980642868) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 6493884492663606050824) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 118760544075846) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 10403020812) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890961617) (lf 8707745983091911983112) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375401) (lf 1153029267886997542) (lf 3375401) (lf 3375401)))) (node (node (node (lf 109960357789828) (lf 3342691) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810447) (lf 8264925057125391384604) (lf 61026049810447) (lf 61026049810447)) (node (lf 7315431437) (lf 16846094424) (lf 7315431437) (lf 7315431437)) (node (lf 893029) (lf 1044936278150021134) (lf 893029) (lf 893029))) (node (node (lf 10035244958226898321416) (lf 783715955829489692) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702859493557) (lf 7084360466799689891884) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308434414017740820) (lf 138004280049768) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 12349374500) (lf 7852433461) (lf 7852433461))) (node (node (lf 117657878806662) (lf 1144009971319988270) (lf 117657878806662) (lf 117657878806662)) (node (lf 12684992669) (lf 8265105220901695832128) (lf 12684992669) (lf 12684992669)) (node (lf 679963) (lf 6124994647185017716744) (lf 679963) (lf 679963)) (node (lf 9445881521099197104318) (lf 17181638744) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6912532487) (lf 6346391609265000529936) (lf 6912532487) (lf 6912532487)) (node (lf 118210990497927) (lf 1062934733606715404) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 8781695088973470040072) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 1107986675215024176) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286731) (lf 3506487) (lf 1153029268558086192) (lf 286731)) (node (lf 1035923583015338118) (lf 7822131135164449013776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 10403037198) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 6493893502061884063756) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 8264952078723155656732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1495254455284170764) (lf 15973179502) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 130307833233580) (lf 6493929535256949604372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724190736521) (lf 878307490923020316) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 9371756731943835041836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 17181925560) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547861) (lf 127554355527716) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972877321) (lf 900818892459933748) (lf 5972877321) (lf 5972877321)) (node (lf 4362592287) (lf 9371900862525073948744) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 96766150443016) (lf 2056413) (lf 2056413)) (node (lf 17249067233) (lf 134156257230956) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1044943977549987910) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 7895990169053459496976) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 1130511268542185492) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 17181016076) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715618958) (lf 9371954881531346681884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 1062939682415673380) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040943791) (lf 1153035863748902932) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 783715955963707422) (lf 1204243) (lf 1204243)) (node (lf 12886417588) (lf 7084360467899201519662) (lf 12886417588) (lf 12886417588)) (node (lf 103366625961301253300994070) (lf 1130533262130511942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 107763951239216) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1279055281468424212) (lf 963875879145463872) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1441187619047702576) (lf 16845438984) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 6494001586253917896712) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1153049061109858372) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 8265042144118633463824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013061) (lf 1130522263792844822) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 1153049057351761932) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 774708755769425936) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783057) (lf 7379508364282998194206) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712273) (lf 1130533259983028262) (lf 1712273) (lf 1712273)) (node (lf 17248919761) (lf 9076536757075279380502) (lf 17248919761) (lf 17248919761))) (node (node (lf 5704687637) (lf 1008895937332641822) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 8265096203806836424750) (lf 1564851) (lf 1564851)) (node (lf 9076770979996205891734) (lf 140754334580840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580601) (lf 15973417070) (lf 16443580601) (lf 16443580601))) (node (node (lf 105014031999119) (lf 1144024264971190339) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 891813890416492552) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 828759099599880230) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 6420241642551826022428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 13153894427) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 135249460641806) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187857) (lf 1008885487810928656) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 9371900839435329765406) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 1130531061630828592) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1153018271696814102) (lf 16577896691) (lf 16577896691))) (node (node (lf 188435) (lf 1008900885470511148) (lf 188435) (lf 188435)) (node (lf 4094074925) (lf 9371900851529957670964) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 8707493781512778776584) (lf 123709622509769) (lf 123709622509769)) (node (lf 25502253116) (lf 127557308317776) (lf 25502253116) (lf 25502253116))) (node (node (lf 99517413499013) (lf 1144037459110920259) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 792718755963994124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 8707754990291166740488) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 8560262118987189125158) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7969930285327948841008) (lf 1204357)) (node (lf 3288653833) (lf 6420241635954756255760) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 1130511268139532302) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 82472767504396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 7896071240443822080028) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966988999) (lf 16846340214) (lf 14966988999) (lf 14966988999)) (node (lf 1648386740300103782) (lf 12349243412) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 114908697059465) (lf 954852741669879836) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 8265006130714777223212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1130522266879852612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 17181212708) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 153937533648904) (lf 963869282075574307) (lf 153937533648904) (lf 153937533648904)) (node (lf 1040447) (lf 8265105231896812109908) (lf 1040447) (lf 1040447)) (node (lf 2056415) (lf 114358336749576) (lf 2056415) (lf 2056415)) (node (lf 2105537) (lf 17181818990) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1062977067757174888) (lf 4630683653)) (node (lf 11745452171) (lf 7379508356586416799760) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 1130531059751780372) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 828759097855049740) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 7379472335485979164702) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065127054) (lf 792724804284579878) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040960233) (lf 12349259798) (lf 16040960233) (lf 16040960233))) (node (node (lf 10134659219) (lf 864777994370547742) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 8264952088618760306734) (lf 499739) (lf 499739)) (node (lf 122610110881991) (lf 1071971070926241872) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896681) (lf 127555160834096) (lf 16577896681) (lf 16577896681))) (node (node (lf 121508719730837) (lf 1008913531800387648) (lf 121508719730837) (lf 121508719730837)) (node (lf 175926223028272) (lf 1130494775062216712) (lf 175926223028272) (lf 175926223028272)) (node (lf 8523604055) (lf 7969741112153366380552) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 1044936279626416164) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 8560262136579375169606) (lf 4764917767)) (node (lf 95119232770189) (lf 9371900831738748370960) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 1107970730551590934) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 7674521152677973508110) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 9731956871) (lf 9731956871)) (node (lf 12953460909) (lf 9371756724247253647390) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 140748629696550) (lf 15101206673) (lf 15101206673)) (node (lf 17248886961) (lf 7305658333195195957270) (lf 17248886961) (lf 17248886961))) (node (node (lf 117108525670547) (lf 1144021518340046878) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 9371954891426951331886) (lf 1466539) (lf 1466539)) (node (lf 53332287348821) (lf 1130537662861443182) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 114362363281476) (lf 17248755897) (lf 17248755897))) (node (node (lf 999903581552459918) (lf 1008922871206674499) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 1130534357481406472) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1062950676256882696) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 9002803832771928522790) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 4899086345) (lf 4899086345)) (node (lf 26941189349391) (lf 7822194192156302082076) (lf 26941189349391) (lf 26941189349391)) (node (lf 7315529803) (lf 13288824902) (lf 7315529803) (lf 7315529803)) (node (lf 16040960235) (lf 1153012773601722382) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 1143993478645571600) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950764785684) (lf 6641611587432091074604) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327403610181) (lf 1130538758212337712) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 140749837615126) (lf 16309182643) (lf 16309182643))) (node (node (lf 712727) (lf 1144021519279570988) (lf 712727) (lf 712727)) (node (lf 499757) (lf 7822320312737077985344) (lf 499757) (lf 499757)) (node (lf 14564368585) (lf 7674485120582419595272) (lf 14564368585) (lf 14564368585)) (node (lf 1720444884563640382) (lf 135253889826896) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1026919682631049378) (lf 6641530507245635469328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664485213765386246) (lf 882790748511567884) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1153045214430691536) (lf 8707800026287440527368) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3408175) (lf 882806693846089776) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 8560262124484747264048) (lf 1204359)) (node (lf 7046832165) (lf 7822194185559232315408) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745223) (lf 698140415546802196) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 96766418878476) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 7896107269240841109532) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988943) (lf 747687708499165220) (lf 14966988943) (lf 14966988943)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 114910844559501) (lf 963856087936163868) (lf 114910844559501) (lf 114910844559501)) (node (lf 7986372631) (lf 8265042159511796252716) (lf 7986372631) (lf 7986372631)) (node (lf 9003002017000365523092) (lf 1130533261996294212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 114360350015526) (lf 8523800663) (lf 8523800663))) (node (node (lf 221203) (lf 1144021519816441908) (lf 221203) (lf 221203)) (node (lf 12953575599) (lf 698134917183275016) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 130851011411976) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 7969885260326791331908) (lf 13221568645)) (node (lf 26941055082509) (lf 9371756716550672252944) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 16845553686) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 882806691430170636) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622097) (lf 9371720695450234617886) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436416017) (lf 882796796832153638) (lf 5436416017) (lf 5436416017)) (node (lf 16040927441) (lf 129752439291926) (lf 16040927441) (lf 16040927441))) (node (node (lf 14161207443) (lf 954852741804097566) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 7896071250339426730030) (lf 417835) (lf 417835)) (node (lf 135804250415255) (lf 1130537661385048152) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001657) (lf 135251742343216) (lf 17249001657) (lf 17249001657))) (node (node (lf 990895282651873420) (lf 1144021520621748288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9445602264933595545776) (lf 138001058430984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843423) (lf 7231916385199915925512) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 8560172045895129923620) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 1153049061915164752) (lf 11208302727)) (node (lf 130304007577765) (lf 6346391615862070296604) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 16845668388) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 96766553096206) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 900809545336029200) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 882802294390292528) (lf 7718232147) (lf 7718232147)) (node (lf 1153052362330144944) (lf 1153012774138593302) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 117110136348821) (lf 864785690750451747) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 8265006135112823734324) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 76974940848136) (lf 5973401673) (lf 5973401673)) (node (lf 1108019664322756792) (lf 135253084520516) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 352291) (lf 1144030862041055299) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 140754333794312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 7674728314962298044424) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473695) (lf 1062950678270148646) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026184060943) (lf 7084333436405832597532) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315529797) (lf 16846028880) (lf 7315529797) (lf 7315529797)) (node (lf 1941613) (lf 1153018271159943182) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 878288799225069596) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 7895990184446622285868) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308436063486623812) (lf 138001864130628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852679221) (lf 1153049058022850582) (lf 7852679221) (lf 7852679221))) (node (node (lf 86871553228934) (lf 1008901984982138926) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 7896161332227578953792) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 7674512142180183867400) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 130856380121176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 7895909104260166680592) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1130522263121756172) (lf 14430052551) (lf 14430052551)) (node (lf 1990885) (lf 8707836055084459556872) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 1044936280431722544) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 1153052358302613552) (lf 1335435)) (node (lf 1333122667527847944) (lf 6641611572038928285712) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 57729796874309) (lf 747682760227078164) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 118756651761676) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020136461) (lf 3449251) (lf 3020136461) (lf 3020136461)) (node (lf 7010555477762724118670) (lf 8265096193911231774748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 101166076878884) (lf 16040681615) (lf 16040681615)) (node (lf 2089199) (lf 9076545763175022510100) (lf 2089199) (lf 2089199))) (node (node (lf 7674638247921714299016) (lf 1144003926019784732) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1396180759832051734) (lf 9371900847131911159852) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 130853024677926) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1130484879457419272) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 8560226106682844512324) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 8265006115321614434320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 1130500273559961622) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 1153029266142167052) (lf 7449927751) (lf 7449927751))) (node (node (lf 25839664226311) (lf 109964249595939) (lf 25839664226311) (lf 25839664226311)) (node (lf 4362477585) (lf 7895990176750040891422) (lf 4362477585) (lf 4362477585)) (node (lf 1712329) (lf 1130522264866586662) (lf 1712329) (lf 1712329)) (node (lf 16040730801) (lf 7231862349700968775702) (lf 16040730801) (lf 16040730801))) (node (node (lf 5704425491) (lf 963859941058854942) (lf 5704425491) (lf 5704425491)) (node (lf 1548467) (lf 7896107279136445759534) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 13960151120) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960965571011592206) (lf 963880277192015939) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620096901296) (lf 936833943771676680) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17114587351) (lf 8560081958509419560968) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 9076770951952484466724) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 7822131141761518780444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 16845766704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908967) (lf 118756785979406) (lf 1908967) (lf 1908967))) (node (node (lf 10671480967) (lf 954870333050617872) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 8265042151815214858270) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 936845489918836784) (lf 16309199059) (lf 16309199059)) (node (lf 1153051262549885104) (lf 8560081966206000955414) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 954862087519248530) (lf 900814494413422636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575925) (lf 8265042163909842763828) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 7231754255613330292744) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1144031961552699427) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 16845471756) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345474265) (lf 1153029265873731592) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408169) (lf 1153030367398641702) (lf 3408169) (lf 3408169)))) (node (node (node (lf 109960827576454) (lf 3178857) (lf 109960827576454) (lf 109960827576454)) (node (lf 61026049777679) (lf 9371729701549977747484) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495254455284219972) (lf 15570526312) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7315693613) (lf 7969930266636251168782) (lf 7315693613) (lf 7315693613))) (node (node (lf 10035389073414974177288) (lf 810737553593761820) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 7379508371979579588652) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 138004548485228) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13724904574675183108148) (lf 107763145932836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117658348609670) (lf 1144021519413788718) (lf 117658348609670) (lf 117658348609670)) (node (lf 864795044384964764) (lf 9371909865326282195008) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1558297153620230170) (lf 6493929528659879837704) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 95668720124038) (lf 6420178585559972954128) (lf 95668720124038) (lf 95668720124038)) (node (lf 15503909063) (lf 1130533258238197772) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 9003056017858387312648) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 7305793455477668479024) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7674737344151785357360) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 7895918111459421437968) (lf 3288653861) (lf 3288653861)) (node (lf 44535120453701) (lf 16845488142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 7674485122781442850828) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 9371756723147742019612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027415751) (lf 16846274670) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 900809546141335580) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 7379562415175108132908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1130512371275055172) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 900818886352986164) (lf 5972860937) (lf 5972860937)) (node (lf 8523358271) (lf 8265105225299742343240) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 12349145096) (lf 1810587) (lf 1810587)) (node (lf 17249067201) (lf 135255768875116) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 140750777417798) (lf 1409359877)) (node (lf 11745468587) (lf 8264925050528321617936) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 972862741596012564) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 828752500785184780) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 1130533259848810532) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718439) (lf 1153055654958497812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 878297595452440606) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 7379508373079091216430) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151126) (lf 140754334302278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 108863462883376) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279055281468424204) (lf 963877535526600768) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047702576) (lf 738675560167014408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338135) (lf 828753600028393480) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 1153018272636338212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 7969930297422576746566) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 9371846788543219826704) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 1044920335768289302) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 878296495001272336) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460911) (lf 7822230222052832739358) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 1071947981182058534) (lf 15101206729) (lf 15101206729)) (node (lf 17248919729) (lf 1153011674626949142) (lf 17248919729) (lf 17248919729))) (node (node (lf 29139004465157) (lf 1008893184392585246) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564843) (lf 9371900848231422787630) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061472918) (lf 1071986464089030764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 16510287990) (lf 16443449529) (lf 16443449529))) (node (node (lf 855771350710796430) (lf 1144024269602144328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 7674638259462424887334) (lf 3440925) (lf 3440925)))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 6641602571436743295004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 13154607172) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 17181032462) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 1008885487811190800) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 8265105202209998159902) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1062946279485440048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 882806692101259286) (lf 16443662547) (lf 16443662547))) (node (node (lf 253975) (lf 1008900880973979692) (lf 253975) (lf 253975)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 15101272279) (lf 78074452492296) (lf 15101272279) (lf 15101272279)) (node (lf 208914994790460) (lf 129756331606096) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 125906229502117) (lf 1144037463741677664) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 1130500272888872972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564942040) (lf 1153030365385375752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 8781623047872106397734) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 8560226095687728234544) (lf 1335429)) (node (lf 7046832167) (lf 6641602564839673528336) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852103) (lf 1130533258372415502) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 828744804203675660) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 8265006121918684200988) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 2097179) (lf 16040730823) (lf 16040730823)) (node (lf 1648378493627318318) (lf 114359142055956) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 114910844559503) (lf 954848888547205148) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424645268) (lf 9371810775139363586092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 1044942876092203076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 96768163708966) (lf 2023543) (lf 2023543))) (node (node (lf 153937533632520) (lf 1008905279020490804) (lf 153937533632520) (lf 153937533632520)) (node (lf 4228243487) (lf 9371909876321398472788) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 118756383326216) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 135256305746036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 140753059119208) (lf 9463472261)) (node (lf 15772016811) (lf 7822230214356251344912) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 1130537656821645332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 7231916387398939181068) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 702640716170477700) (lf 3539325) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189365777) (lf 7822194193255813709854) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770662473870) (lf 1130500274633703462) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248936173) (lf 107762206408726) (lf 17248936173) (lf 17248936173))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 9371756733043346669614) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 1044953871208480856) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896633) (lf 129754184122416) (lf 16577896633) (lf 16577896633))) (node (node (lf 846763051944411276) (lf 1144019866924613667) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 792718755695558664) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054815) (lf 8560036922513145774088) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 1062950678135930916) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1153040265150922822) (lf 4765048839)) (node (lf 130303739125925) (lf 8265105194513416765456) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1130538756467507222) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8781325797102559870990) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 864770297789153296) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 7379562407478526738462) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 140754334040102) (lf 1728595) (lf 1728595)) (node (lf 15638077617) (lf 7674593214670058078230) (lf 15638077617) (lf 15638077617))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 7379562419573154644020) (lf 1466523) (lf 1466523)) (node (lf 5973401685) (lf 140754334679156) (lf 5973401685) (lf 5973401685)) (node (lf 15638143161) (lf 118760409858116) (lf 15638143161) (lf 15638143161))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 1130537656016338952) (lf 1728707) (lf 1728707)) (node (lf 193520556818520) (lf 1098979473275912200) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359007) (lf 1153018272770555942) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899086345) (lf 3539297) (lf 4899086345) (lf 4899086345)) (node (lf 61026184060971) (lf 7895981168451274506268) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436432397) (lf 16845946950) (lf 5436432397) (lf 5436432397)) (node (lf 15906726091) (lf 828759097989267470) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 1144021517400522768) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 7084333445201925619756) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 140749300785200) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 9002983967960930648086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 878307492130979886) (lf 5838725143) (lf 5838725143)) (node (lf 499741) (lf 7896107289032050409536) (lf 499741) (lf 499741)) (node (lf 15101272265) (lf 8559928836122088685576) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563509310) (lf 17181573200) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1026915284114751620) (lf 7084252365015470014480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 891797947766325260) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106994141370981130044981282) (lf 8781587002582412951560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 891813893100847152) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 8781623053369664536624) (lf 1335431)) (node (lf 7046733833) (lf 7895981161854204739600) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964745) (lf 1130485979774369812) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 12349177868) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946296333) (lf 3309941) (lf 1946296333) (lf 1946296333)) (node (lf 131403384971407) (lf 8265042150715703230492) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730767) (lf 1130494776941264932) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 134150351650836) (lf 17114718439) (lf 17114718439))) (node (node (lf 114910844559497) (lf 1008895937198424092) (lf 114910844559497) (lf 114910844559497)) (node (lf 7986274327) (lf 9371846803936382615596) (lf 7986274327) (lf 7986274327)) (node (lf 9003002018649834291348) (lf 1130534361507938372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 118758396592166) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286299) (lf 900825483422752832) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 1130480481410842632) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 134149546344456) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 59926672416805) (lf 7379562399781945344016) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125765) (lf 738675561106538518) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 936849886958714892) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523460) (lf 3441023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362477613) (lf 7084333437505344225310) (lf 4362477613) (lf 4362477613)) (node (lf 6510223377) (lf 1130511269750145062) (lf 6510223377) (lf 6510223377)) (node (lf 16040927409) (lf 135249997512726) (lf 16040927409) (lf 16040927409))) (node (node (lf 7748434236364146507923) (lf 954849988058832926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417819) (lf 8265006131814288850990) (lf 417819) (lf 417819)) (node (lf 135804116164807) (lf 1130538760896692312) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798361) (lf 17181311024) (lf 16577798361) (lf 16577798361))) (node (node (lf 8117414155484147122316) (lf 954873083104755784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 882790748243132424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 7305703361494888349704) (lf 17114603743) (lf 17114603743)) (node (lf 3490065) (lf 9076680879959936892964) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 1153051262549065832) (lf 13355786375)) (node (lf 130304812916909) (lf 6420178592157042720796) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906121) (lf 11141341222) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 12349194254) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 900799095143686160) (lf 10671480971) (lf 10671480971)) (node (lf 434227) (lf 9371810767442782191646) (lf 434227) (lf 434227)) (node (lf 5839151123) (lf 1130511270421233712) (lf 5839151123) (lf 5839151123)) (node (lf 1071986469257216176) (lf 828759098526138390) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 117110136283269) (lf 864785697394393132) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 9371810779537410097204) (lf 2056347) (lf 2056347)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760108089528) (lf 17181474884) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 698136016963354636) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490649) (lf 7969876220142187741192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490079) (lf 140749837746214) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900799099506311300) (lf 3260771) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 25841409253391) (lf 7379481341585722294300) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436383245) (lf 14496235547) (lf 5436383245) (lf 5436383245)) (node (lf 893035) (lf 936849887092932622) (lf 893035) (lf 893035))) (node (node (lf 44533509398541) (lf 774708756574732316) (lf 44533509398541) (lf 44533509398541)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544182333624451366932) (lf 138001998348358) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564565) (lf 91270471270436) (lf 7852564565) (lf 7852564565))) (node (node (lf 963857191810515078) (lf 1008901980485607470) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 8265096213702441074752) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 1153002877594271752) (lf 778267) (lf 778267)) (node (lf 9445881521099734106302) (lf 134154915053656) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 385063) (lf 8264843985735028801552) (lf 385063) (lf 385063)) (node (lf 15503794375) (lf 1044920335097200652) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 1153040260990173192) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 1062950678941237296) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 891820490707484740) (lf 1597579)) (node (lf 1400875) (lf 7084333429808762830864) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130494775867523092) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959783715651750) (lf 9371900838335818137628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 882795697320525860) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 828759098391920660) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845489248256140) (lf 1144000075715338268) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1396180759026647062) (lf 8265105209906579554348) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 65426915254295) (lf 140754334285892) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 135251071254566) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 698140414741495816) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 828752500516749320) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 1153012775078117412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 8707800059272789360708) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 9371810759746200797200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 882790749182656534) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 8707800028486463782924) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 734172510832263184) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783085) (lf 8264925058224903012382) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 1044926383417786406) (lf 14027399313) (lf 14027399313)) (node (lf 17248919785) (lf 7969732112650693017622) (lf 17248919785) (lf 17248919785))) (node (node (lf 29139004465171) (lf 963857187447791646) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 8265042160611307880494) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 1130534363923857512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 14497022040) (lf 17248985305) (lf 17248985305))) (node (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 1130517864806744072) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 9002803816279254106120) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 9076843009546522525732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 7895918118056491204636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 1507355) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 127552879132686) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222791) (lf 963849490866135056) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 9371846796239801221150) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 972874286937866288) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 8781442895090918227990) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087049461892) (lf 900827139401121836) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 9371846808334429126708) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 7674476113383164837896) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 135253218738246) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 738675560435449868) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 141302345474257) (lf 7674737322161552801800) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457321) (lf 8560226090190170095654) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109960827576452) (lf 3211625) (lf 109960827576452) (lf 109960827576452)) (node (lf 91276186993368266130636814) (lf 7084360458003596869660) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1495239061718728716) (lf 16846225512) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 892973) (lf 8781587005880947834894) (lf 892973) (lf 892973))) (node (node (lf 10035389090457605750796) (lf 878300893853155356) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 138004682702958) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 108862657576996) (lf 16443662549) (lf 16443662549))) (node (node (lf 963857191810515078) (lf 864790095440904244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 7674521149379438624776) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 135255500439656) (lf 2105599) (lf 2105599))) (node (node (lf 126455515504802) (lf 6641539514444890226704) (lf 126455515504802) (lf 126455515504802)) (node (lf 14430036103) (lf 1071941932861472780) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 9076842994153359736840) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 7674728336952530599984) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p37618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a42c584ac9137186c27986fc910f226c44351918c3e46428dcc785236f16dc2f451918a0a4642403c8b3100e0ce28dac3990f0e0ee21f6c3c307d942ee01880768a2f076485d45138a26160428b51b38f421bf28d8c03100f50f961e483e4a35f030c3d68826a35b16442c5853ea3570f2401d83e2a35309a434751a785f20bc41ac517b8c8e0f2c21f917aa34b0a3c87151a38bfe180401245378a6e166a8d0c63d0d1d467e31e83eea33b00dc057519b8e3618328c7c045231d208645088730bdd1e863d0882080530f0401483d4a3230f248c8519981a604828cbc7c50fa146560149118a32300fc8c851938c92141a8c8c44b07c9463e1e1863f0a360fc28c6c29121c5462e1cf91898b8a43d23cac8292312196a297c795103914ae297852b0b3546264308880a30f445443e51198782186c27683d48a8f0f2c21d91188a8b15142c48546a30b136c2a1518389de0f528c0c63f0a420fc2897c037003602148978358a2ff014c03d517d8ca2015c20147ad91361eb28bdc533080545e6006800902e945de0048176a217115c03e430f8986442a185c30f067a0c2a8bac1930b520e4c3b79073037d45ce2dd83f50a7d45c62ce85b30bc942ee03190baa2df130444cc5b50bd11c662f7871910e6228444c516d8b821a743ba50c1873a43028b5c36306da2bea8b4c02f00ea004c058417d9d1a061c79f417982fa00540bc51679b0e3d0410b8efaa2cb35c46cb82e71b01458e0eb803903d543e61c285ab21f145860968158a2a315bc8a8515f898e15bc3c585eaa2bb0264880867f0486456e45587e7911e1f9a8acc62d03e51406280859aa2af020c05641cd86820cec2dc81cca2ab035c0124e3f813238fa102c39b0409454e0968176a2a31e3c2f548378f72121440d8836a29f163425341cb8332441c0e5514d8f2a21f28a5c12d02bd45260aa8308a28f020c07151458b76166a8a1c0830161424e0cc90930b3545060a69138a27f076432982048bdb15fc2c184a48397170c0e545eb8bda15fc2f5513d863a44ee45b8801913a20021f3c3c90c520f9c2d0850b036544e62d081b2a26f097c1338229015d430e1cd90c2836b065c0da5135810602ba899c4dd0ddd44c643f88939142224a897c2f102b144b60ed8229004944ae1ca83b29047033409047958f2a208c1f75129802e1832893c64107df0f0c1f751258786013c1f8489591122252891c03f02b544862da84a6a23f193c02a82009077218441d4839a22a20e288ec4f5223722a4422c89d1089446601a83e4a22f18343ae86e90b3522961c183a68f4b22943d288650b9d0fae1e183eaa22b227c4115113a226445478c82071e09445610a820f1ded444e77c8f2d04163c3a888c05300ed443e0288057094d443603184a68dcf1d74373510b8b6a1792373c6e70b354426113808901c5441e096815a816f17141cf877a816702cc00580b6a1f343e42e7510583260e2c0b381bea2070e0c86e510186da43fe33f8764a1fb0d8c2d390fb8ba243e61d590f790d621b440b50f58332072a879c5b70eb61e24878c3990ef50ef629387a70fa50586233875f0b821a8c3bd83470ce505760ae800d02c10eee0eb80330c560bfc0f8407f877a0cec1dd407d80fe002403e50ef80a601f23ccc03f07c11e5e00387990f2d43b62e890eb8ee243a64588862a14b0afc85247c1913a1f02873c39d0ef9439630f83de8a0f076410144ff89fe141c2cd50e383b21924100429581120a5407150e18e121d5286fc03f02bd43761b183aaa1b704b40bd477d8eb61df286cc1d903f9435e1e483e6a1ab0f240eb80410049304e31283de912f18941f34883913e220a3d0c7a1112d1236243848d0a72166a608cc131822166a146c62d00820f8a097c12f06b102360ce808c85130a341448358a18f124424782a28f571f642e887ab10dd1f3e86387cea1a71a1c15150d18ca6080a867c1d9040943360998174a19704b40ba50698b3e41a2864c0e10545431e4598862a18b054c0a68024a187170c0cc80e1039943063ad85c10d561dea85fc1d90caa081285ec375077142ce0cb90b28ff71eac3fd481f9142207a85dc655040542e6431884b9166212a85bc7c510c91f8e45387e290a341e4432484f90da21423d3c7a7109d42d6428886d100942ce1ba81b48eef1d6c3bb50b1903e228443f50af870e0e4459850ad8fee227445450ab844e0a7a854d0651159429e0478675213d42961b983b2a147137c01250a183b607741ac509f844e098a84ec33f053d426e1058f0aa1330e048425097a1120ea284ac8110f8b229c3e247b7a1120e9a3d4c7a90f6d424e09a81caa1230bb440887f5914e1fd2847c3cd079e166a846c4d10a4d422e113837706b106960c881a4a11341e44085087836a06c41bc815e850b0a1419a831ca10b0b5c18e5083917642061d388198f562062438c79510e217ba3f7c88f0fdd1fae45987eaa0ff04b4012507d8332073283dc4db0a2141e645388a4a0ef203c83ac8b30f9d41ce45c87d790da1f5a458c8b3116141c60478262a0df0dc41d9506d86ee097a835c8b11166203a834c37b0369419e1c1836103220ab41d58095102e069c832c7a90f95418e07f90618f8a229c3d941b3832e06ca82fc19106c2069282ec1930b560e140df43ad87020eb282dc67306a6166a82cc4670949) (ReplayFast.packedGroup 6 0x474e1e191d30a1147e601981eaa35f00d403c515380aa01d2893c5bb0a7d446602b844300f142c62e190f49d8b00d4227807884cf04b4133915285370a6c45945219d8a14742904509809a1422000c0011ca1421e2e787bb10c93bf6025919f04ea46ba744c5890b2212aa256c58f0b32129a000c0011d12012c25684051e06115c2268f051dfa18dc30a879507dd3ede02a90868a17142c86b40019d120fa40008055095a152c7db83d1232611627dbcfb7095a3bf42278f049f6f3a2402584ad080a18dc1f7911510fa3bec25684050c6e196c309920b1e113bfe1f484a8810b19c404282309d13000428b8efe8f5b11ac41e40c3a162196a060c399077101261cb83b88003394477b8f0100923edc06084ad080a3a2422b844f1df23bf4781804b224e09c441387ad01860004412881f22323bec3a28f089d133a241078f049d13012477c40c1895a030474451e3872e2272744c04922250c061078fba824b0c0417d81b28183110c77f40499ca23bdc8f18efb1e0212b4202921f00a621847dc8eff0786449c41288270f5a01240e98e11010203040dc817722a604948fc8e88a443184c32d521f9d520c5c78587351e194846308865aa3d341ac3b851e380ae3c048f1886123d1480e180850ca3d311dc70851e3895a10ec77e517d829e04da256d203095a3aa49028ebc9f67186c1ea4ebd82da059c56d44ad9d7a01544448fb300aa01ec017807d095a047a7d9cebd00aa2224780880b1f651e6e3cd80c29d7b3af48f1874f1df53efe01a92109f6f03c477c4ebd9d7a47a27ccc58b0bd13af69018f0100ae45f443d8ebd00f600d47cc83171f7e10747db4ebd90163af2900c05700f5478e78091e300ae21ec900521d86ea06ca7dec397038d14862908fbc9d8b3afc28d8ec4a437021c057521985b604da90bc02f00f1485602a8078a427076401251e9a3d23c02908c61f07c53b067d68f97041e3e823cdc7ad0f353af6760841d1d7914be31b852e85230a4488f520f8b720722906c87d0cb5482e3a08f0ca413015c43d52078b8a073a902c5c30391480e029917f23fb00340bd4fb99ca203ac7084fb3a3fa3ee420e8fb2907720ec4404f9d8c9a100a7cccf9d083a3e6241cc8390975480678284271e0547fe3ac86e50ead47f620884071f6947ee31283e2a3f300ac3cb51f78b12164425351f588d20092898d1310df947a678284111dfd478e781840f1dfd46ee04f8024a3071e4403f51818b7241f28aec59f036144be2c48510a10f12a482dc2911167193c86748a78f1a01fa44fc5c3073e41f244ec5c320f9223e39e807e91131954201487b8c8e100a43cc3c9237521de0ce912e83fb017c0fe4875832e421a436c36d22b921ae3af905a90c300bc8f4485f80a2478a42ec3c3230106ee0c981ba8383064c0e041a78322069a0d0c1910341068e0c881a28387064c0e141bf832606fa0dec19303790fc61e183f087e70f0c1f9481b8842460a3ecc81b0fb11f3640d87cc8f73206c3dc480990da2022423c86d10d520d64368846901b21b441a47a3901a1e8a3d7c80d0f5d136643084d88f3f21843cf482990c220a2419c88f106520ae447882a8fbf223c3ef47b5911e1ed23fbc89d0fed1eee45387ba8673229c19c412b914e04aa417c8a7105d20f6459883c8ffb22cc3fe479d91121e723c9c89f0f2517be43d85ee90b721e42f7485990ee17ba42bc8750bdd15f642f857c90ab21642be483f90b615f241ec8550af9202642e857c8f77215c2be44d9907e13623cec83d09b10ce6404833882571eec09540078f3a001a3cdc79b000d1e4e3c980068f3f1e7c00347a38f46001a8cfc04b233d45c62af9170a2fb0f2c8be518f882e463a102c1d9040945660eb9158a23f076488f51338eba44ca8b6c75b22d9449e02791268f330f243cc50a5872a4292878c75b21e1304e1e48c12912f0f2444b50e5879243928f9c05f0a0d0a5602d8294a0d3065c8344137833604da377c75d0ddd08c60ed82308eeb1d6c3ba47798eb61de23bdc75b0ef507fe0ec81fe835f065c0d741b1832e06c20dbc197036d07ce0eb81f283e3075c0f841ed83ae07b20f7c1d703dd0f861e483e08ce71d7c33944038796100a170c1dd05c1139e1e784e683d7075c0f541c9833207220e7c199039d071e0cc81c6a3e30dbc3b143e387920f8a1efc3c907bd47be02f90d0a3db170429d51bf8ca246fa8f5c05f2325469602d91a4816f1d6c05b50bf80c642fa146c3c90519080601285ff040107f60ec8179019e07f28f4c11100e9099e063802484c3098419f8266a3cf160c25551e58d421b5a8f1c10b00e9460e0169182a3c300d422c51df8afe160c25351dd8c4a46aa405c03500f51f2e3e5833910da202a8edc055040707643278202a3b3015486851d781c60b4c8a380890d8e0992873c5bd21cd453631b914ca3ab015403d51d38f2e20928e8c5910a91194e0ec865303fd43460ec90d0a39f2194421c8a71085460e1e086152305471684a83a48a130f0c8e245018a1214021eac3c107a9473602f913ea39718dc1f751c981b200928e3c59d0bc5471628e83f0a387021c2cd453b8d56439a29bc53b0a6d45ee030917aa383127c2cd51bf8796018429e8402a37b18ec450c66b0d1e21ce2f78885114221ca8ddc03f07c546361c390ed8b5243b2256d18d0953)) (q (ReplayFast.packedGroup 6 0x38c01283c9098a2fc2608cc1127022fea608c23504723292604cc0904ea09c46634c098b32163c2c38595181209cc6084baf99ce2ebc5f24cdd9a76339c5f2937d175f32640cd819d08f211ec66e8cd5079200940ec85f9195a0f8c2248209175d4df61a0835304c64e2269dc34106a6098c9be8d3b271a4e249bf86b527154e260cd819d27114e365f08207041e2f7c9178bf6a717066c0ce8bf108f2435465c82071e014e260f781d70bee0092684c38507512fc65f8847908ea2fb25f8cbf108f634229c2d37f089e4e0e9c1820704262eaa9c1cc95041a2e9a9bfd37f042a083c64a537f9946081c65f537d86820d4c1318d3b03360674661937d004a075c9bf537d86820d4c1318d3b19864df49bfc207194934ee0cd819d03b200942fb937f17f634ec0f78ca49a770f2468984771a56085435a8d3aa6ff4dfc9c19385270f08545fb538587924e0c5f684750d6a2fc29c1c3c908f611e468482150d6a343a9bfc5f707924e0c23d81ef193d2fbe1a0835304c62fec32c8be50dae2fbc9bf538383de2f7a9bfcbe5041e2f824a8c19b033a25444a7802497df066c0ce81d9004a0f245f6937f17de4e0611b8bdea6ff07640cd819d04322e54019802526fb17dc0f74bef87962fbc20584bd12bd4dee0b481bca6f30bfc0f65377813a069a9baca230aae28829b9c3cf079615029b8c6250c4614329b7d0970ec94db640088128117168404580830b360d0c0da522b82ae48aa9b5c17102e600929b4c5a903221eea9b3c22d05454d9615c806b02054d8e2d385a916f94d862e980ff0f731ee4437535f857201bc081535d8b22162c2a1432b8382091e3e785ce8483091c1958240a6b722c483a8393264a070434380b9095d47462dd91d1095d4d6626d85bb07ea15848b9854126af1c3c0b19174a6ab0dac04a81a6a6a716a42d58ad6a6a340f46f5840d20914d3e203841f1b894d3606683ff09514d2e34286d6a6931bec3b3911b26894d1e1ff8024a68b13442a784f8a66f0d7c1569336a68716ec1ff84ae854b1c842de877885430a941a382a0a6831dfc390916ca67f1c848f6533d80ba100a99dc5cb22014ce615593378442090a99ac78526631a7c9985333903215f2998c39d0ef54cbe835876ea65b1e44975532b84420abc436532989c604da993c05b21b14bde28b84a891534bdc4545325872616c43b8532388d20232990c62703dd4c7e3c792aea56b04e495a531d80be432a8dbc789236d434e05c90d2a637167c44c531986460eda98bc32906314c5602f90d88fcb0d9416b81e105d21f9412353138c4e07b2988c3390ffe0c623f8c7d70fe142b60fb827e85d742b4175530f85a2229a941c59d250544e61ba9138906b1e0c86047f98fd241940d047f3872a0b1c1dc457b85da1fcc3fc8807106a15ec27c530d87d212ba985c67f0ecd4c262db87810bcd4c1e2cf92ee8fcb1fdc3f25305898a0482981c6fb25a94c061d392ff90224bf683c9100a5f3131497c52fb865e0bb297cc6a101a612aa97bc84509f14b7623492dca5eb1e7c42d52f38d061a0430652f1870e1dba977c78b22dd4bb63c592eb898217aa974c59d25cf15ac18752ab8f1a4aaa427c3690df61d8a293c84f0a4d4b9616691b4a5c71a7436c52df814e4b7a970c2270582034c355839d05454b7e0508024a5bb032404652db874e42243b252d9863a44ec3b752d78f164aba96ac369253a1d8a969c8010fa54b4631483e2a59f193c0ff52cd8d3e0e7414f805b05454b2e4108824a59316d426085e4a5870dec96152c791621dc27e5c2091f954b163e68848a587167c93a52c18c4e07c295fc36f257b19d43b2528f86e60afc94752bb89b6150295cc4c502454ade1fe860ca56b1bc418452b383ee0c6a958c0a9035d4abe26185ea9133130c44c52ad8b6a179a954c59f2551172e45688470b954aae191807ea5531e448b752a7a2b608fa952c39107262ae2951c3930ede4a8683981c0a53f05040d2529da15a0bb294dc30d25330d3412f5297811e098294ac3990f120ee2949c15503654a46146850ca51f0e541dc528d8b3e4872945c7150edd4a2616b82e8a50f1e3c94242e585ae201a122c2e504894a0e2d99282a4f749ec23f52858ad616742f352838abe179a940c0cf054549fe32481fea4fb49cc0c4527b90661f2293cc03300f5213e42788b8a4ef22ac4198480a4eb02a40da52738f8a1efa938c5110a1a49be01f91faa4db00f40f5526b8c4207b2934c1ed03d617c400490cea4cf167c0da52658f6a1f52931c62124c300cc0f752098886482292fc61f10f141fe02c907e9f6713cc7d9429b80b60a6a013c027084648b292ec03903dd496e31581eca49718b49255245807a491292cc5bf20f9495e01e862b060607c292ac03b07c1494e316804121ad49463388230a49f04b417e815ea49b0bfc0f8524b80820f92296c52d0a52166a924c24d06b1491e2828798a477187c91d51c189364702922c62124870bf40f85241915e1d9a91fc2510a0e17c40f8923d85de0a2486c425184a20bdc0f5523b88720f8a91cc24906b148de4228854a46b18ac0f852338afe150a918c377213d48be31081eea28b136c8a2522d89de0f52915c7090a2548a628e840f07e1489e31681f0a44b0d1c13152238c5a07ba90fc25303dd474e09380810056474a905c05300e9) (q (ReplayFast.packedGroup 6 0x2f162cc858f11362f6c689858f0b32443444d4ba78b1e16645ed84aa91372f945d38bc48f431e8444d4c09988e085c61b4bf780022e8a5f4ccf9042e32725f2cbe5197e08246514be58422085c64a4bab99f208446584ba79756082c5d34bdf833a066414780e297af189c12d81ee80033184000819b033230cc5e4c05302e9080e0198cba800300040178444800300041018861088912b60cd819d17bd080e02b800110be2f94256400197ca32845fb8c0b17ca058c2c7859500f601d4101810518122fa422184570a822f2460e8001040e2f5c66f4c098b32066c2c7819d03b230225fbcc0b17ca328403d8bf703b2306a650c5990b1e443a5f4d37f17d1306e227938517d3338c5f48cac98172f942cc858f0c4e32ec0f7825b221e147a5f2cbe50226045c28f80550d82343a5f2c95100fa01d4202845308aa10f4021805100aa2f2460e8c1b0c4e32ec0f7825b17ca30ac0c18d2e97cb074c31c820f18162f9466f8cd923a6308260dcc1b030632841058d2e983730ac1058c1a997709549904c1d9976060c60e4d2d8e9e0c22695c3530682065c0ce80af016634a601c825e87df10341f74d1b8226485a689d05b095533ce2b6846097b70a3c02d905b17b5335692681f105fa1442666c5b103812f6e2cc858f217e1292222c4450d8e3242222c44519e62f6a65ac36f0ec93216677820d1999316e83b83a897b7147c02e85990b1e129428f805b00a22e8c3608d0a888b33cc65a86c90d8212f45ed84c50a3e002403e8ba318fa1094216821919aa111466f4bdb86a60d241518c5b180a2f6c6428c7d041e300462b90bf18d932d66798cb49a1f316c63e820f18ad342e6858cad043232fa685c20d0422338a679c6af192132d62cc858f0955329600b80190c8632d264fc7210a7d2f7e2fb8b958bf200924a8c625006a11241f1451f972a2544019851f193e316a4a8c51f18b6083c4a8850718ad147e63e8cf30407147c1018bde993f08546294c09804a0f2c2534bdf994a2e5428f81d918b6066c0ce8bdf1a5230241e58025006608547804bdf972a147c0ec85990336163c0ce8bdf0066342a5efcc5b172a147c65281d917ee2f7c23b8d0f042a327a685c02519730f2c2524bdfa70e2f7a652d1930a3d2ede0a293488a3f316c28f8bb726fe1afc6484bf7833606741e4803500492f864f8809d14252ef63038684976f31cc5ed819d0336435423b8c66972b147c62d8ca51a162e545db86ad18112ede5fb8bc51a52066c0ce84771a1e43544354b958a2e2f846858bbd172a316c0cd819d2706435423b8bb6996b18741a785950cda18343a287390ddd2f866858c5b03360674106938317c232e486a84771969342e6528c7d19e71b0428f4ce78b32163c2574cdd84263272661d1150a320fc2652cc5b04322e8a608c6030d0930262cc858f0949300604080e91df92fee01f916087e301141f84bed8336065c01e815a97d3082c64c4bd987920f2c22f417f82fe145c29f4bd78a962f240c18c209793066c0cb85870b2a056c901815882ef066c0cc853302ed2ebe0f2825c95ff085c668924319311116312844507c525460cd819d2345231e2fd8684887310e443d451f98b632041a0835304c6231c28f8ba312a200d45e44951972a00d4019803118222f7c10a8bf712a21cf4601495197b22f7c5f683410b0e0d3c2ca8c01061a145457f451f97b6231c28f821908f6343c020886b8426328a28fc51f00ca4e0c0cd819d21aa083423d8cb48a3f147c32185068a3f231c007801106820d4c13185990b1e0d242c3859510d6254414f851f042608645d7834f0b2a2f7c5fb8be90c4219248688bfa975f161c2cc88c70b1e165443583530692254414f851f042608645d7800f00220d041318bd708f6343a5ebcbd708f633ca5ebc649069e16548688bd70c422fee30693790ddd2ebe0078011069e16540208ca31812327228fc3530692254414f85870b1e16642ca886b118e003c008834f0a3e2fec1e88baf042a2f145d98c098c92187c868860d17ff1d143774bfb8a3e2e5423d8bb68a3f0d4c1a489510546034c4638033182200d41a0835304c60d244a8829f032e163c2ca8bfb175e2fb410a8d0f23b247ac8858d1b187e342c2a1851f14de025c50b4bfb86a6231c0198c1100620d041318bfb08f62f7a5fdc3410b0e0d3c2ca821508f62fdc5ec8be90e8a442c6008511061a2bfe27982e715fd2ebe5d78041006a2e9a5d7cbb70066327a445c829111525464a88baf17f62e9c9c18219219e19246514bfb975e25449c18213042a433c3248bc497df16ac1954baf97b6231c4a88035175e2f5e23d8c9e975f00d410a820708f6343c8718cb492a306740cd90d5118e00cc4a88b95041a2f84867864904322fda4a8c47b176e083465a90cf0c92086468748c786820d4c131938919ba0d041a9826303360d240ce8baf12a20a8c14f81d9004a0f244638bf117ae2fbc5fb86cb18052f5e1e48bc988f6319a463cc11032e23e41e48bfb194a344c04b8477118e34ac086821317912546608819b033a25445eb8bff1a8e09cc661820183b208025ffc9510b32066c2c7819d08f230245ff8d2d094a09cc1e59213197130262cc819b0b1e067460481d9004a331e1e584ae97ff06740cc84c501c52f5e4a8819b033a06645fd8bff04e609d45f08bd703b2) (ReplayFast.packedGroup 6 0x4dde34986990c194d264f389e30d3649d2092c66916fe0d8c15e806b070248a4408881510261f8c83c87b50f8206340b68b930ad2049433a869516464de43a8871d0e464ddc04c9349266e2d329bcc6f10ecd1a5633a89e713c61a0434187670de21d4438e87230c1904962b48b7f06c60e0491488150f6a203c3fe87eb057a19a409287510e1e1c743918694824b2dfc1b18381245220443e28709024a2e446778aa4a5270de40d9528b8a9619a45bf836313ce278c945875124521c3c4078811102a204c15e806b20ea1fac3fe87e30f6a1f049498b930e3a1c8c34a867526ee18349a48681169a2c8c04c9338a6ef18943418b230132040c258936587ea11629a4c9e713c61a6c30686810cde2c8c04c80fb020602e4258930b8b7612aa34ac6690d2a2d340fb831b066a4a8e140868724e91a5633489e713c61a5430692a316464a7e1bb929ea54719a435092a30da54ad633486dd254712c4926529f8586079c113825ea527152c642816d0a9e2bac18e831f03122e440cc82d503ee04e42888b4d0a26164c1cd83d907ae422c0f78b2320b60c341bc8aa4a517152c3348b7f06c6279c4f186f10e121c1c3808b910a9e2e4c91488110f8a41e46778767154a19d409287570e4618343499275897a1b4a34ac6950daa1b4c16184b11646493604c9364a45b0fd42a2469b8d2a1a6c3065229857a0e9264cc5b519312ece2168bb28117065c045522386c64dba909c62907bd33462d08cd0989b0e5c62652078c6648421f7c04507dd2ede1b48bb6a40716bc9bd51eb8b624a8a8e9c367253d46ce0269228805b00b491651a3826605ea26cc3c709b11e761e3879c82570654095519b86d64dda685c5b11a15338e1c68ce28e3f170438f417780c205da8cac42323293ece0168fb2a3030db4985515986f649d2894c5a125252176026885ca21f0e5c8c0463d8c7a09d4335868e99bb170c66e450b8c52142a886c04124453efe2278fbe9113018c444510b80824562878c39320ea22c42d88d0b037e1c3c0b18542a0b747149bb4efd875242549bb4d47851a477412e4d3b836606d404190c49a5f054c0db4d138b62228c4579075116220640e0932504ea440a685c3930edd33e61b787c520f2069495a91f099df050c673c36f0349338e2d6928a99bf0d7c15d83a499bb0e6c07081ce99b316a42e74cd182aa32fe384851099631e1c8784cad8b0a06da655c16720b932962d385ce99471a7c5fac77f016d2fce5fa8bf30b350ef61de81be994322c43b8876d0aee0c4c4034c9d838249940804c998982325625585830bc532162d78169037d3206068811a98c3154c2e94c4d85960ee2624c5c3188f034483e4c438b9e30fe874876e987717141cf8778986f43dc2e84c338d3a02da615c37725320c1a38fc6a70e3e1dd25efc39917be2dc4615916f07322f7c3c28b7098570e645ef8b71073a2cc41cf8acf146e02fc1bf859f1512025c1b781a70f86309e83a8c2182ce06ea60ec7cd115e1d9260dc7210ee9305602d913e97bf0e6451b84b70b8e2f7a5fbc6a30c192f7e1cc839f146e2dc456785ab06fe0e7459880bf03821f443e2907510c62fdc19d8c0915122f7c0da4c0b86de069a5fbc5cd17ee2db42d08a8918130dbc5f4c097034d2f7e1cc8acf06fe0e745988a37017e2dc42d581c10faa1ed45f48bde97ef15349a08b6e97d30e645f2c4b7146d2f7e0478399146e0e7459882b301fd2f6e1ce869f0eed2f5e380860c97a71c7c8cd4bc5873e171405b87790d2e466a5e0c14b22590c861cf9206863f0c84197831e97671854061919484b3189c12c81ee8a1700fc2854ba788863efa5cfc05321b52e6e6338c79081231b2435c105094d187600c912882ff05140a189ec804f21443b240019902009c0008bf71a16187444d851f00c600045fb861d1136147c685805b02fd187630e8ce3042e326230ec21910d505fe5fb85990b1e12bc0008d0b0c9e05fc8f9861d0432084c6238ca30c4e226c28f800903e20bf40c08c2a95ff1014146461d800230ec67182171932189c44d851f00122bfc0c08c2082ff33e410c8cd080031ab40bf889b0a3e00045d1861d1736016c0318ce68c3b1ce430e8001174619245cd874b190918760bf889b0a3e00045d1861d0e96329464283530692016c15181fe8c3b18740bf889b0a3e00240f8801900022e8c0eb835306920d3c2ca8b9b00b607fc151866d0c1a1c043774b9b99620834668489b80722f5a0bfc89b000205fc5d9489b9136326466e874b1955226e1098cd10e9633ba013cc810d86009a0bfc74b17a5009e6408bc50002066c0cc889b197600f4004802702fe2f045cd818302ea2e7a0bfcc7d0422315a013cc811136189c12a81ed05c62e9c9bc8bc51976010401e8009000205fc8688bdb17be311c61f8c15188631346248615004e13bc36f91b297bf06140c08c2697b72f045cd8183173d226e44d8bf69757016c5ef489b978a000444d817f18122eac0c28d2e82ff066c2c785950332017c8f7817e9757085c6294ba780022e9c5f48bb2974f000465d86c91756002482d8ba6978b00041a0834f0d922f145f286271976095401e81ed06121d0c5d58bdb18152eae5d58bb2981716643648be5197600242c78d1297cb2f140008bb3178a1b0c5f44bc58d9200045f2874f17892f9665d80390889)))) (q (q (ReplayFast.packedGroup 6 0xfd42545443a0e606faa20c7c5057650f2a1fc1df061550f640883aaa87707749e75439870e425a869d32521a63332a1bd0a918154f4635593d0a86b0d8ca19d42b075550b63af822b06b150961bb81e70e0e0c1a406d42528590c460c990750fd60c44403448587a62034242539d8b624e72650cca1050150c634386d6a85f163c080542781ca0494a13542d999a2982a15c8110f8a2fa2a14c05100f1509e15a8b8b03ee01bc10d542594c202fc53d5423a38a0692a10c1e70e0e0c2aa0fc0bf1566419c530541d807202c2a0dcab326aa2982a0ccaf726aa29ea8aac0dd22a9505e0b785af074a41dc0df53fb8ffa1fac0fb93faa82b17043bd5413843e097a13cc33504f20c6aa08c38f0381503e110886ca393037c8e4540d83360b6c845540b86de4ffc0d254098e0e1d529eec0db27b9501e73793271f89501659b93272801420605f838f2101500e72b93271e2150060fb8f10a7ff42a48f853fd8fce1f229fdd2b3066a09fa9f7cbe914f54e9e0f29134928b4fbc09282fb27f61a7425e93a7128a0b4a9d5d1470012450a4a2c77f22da1c6c25e869d0cd21b4c38f85c119721a0434192f3275625144ba80bf1cad4fee9d28124a7f34f54306822112f14fde13286c704b94fd61bb868303ce09922ccc5a30b3506760ce8599094a12ac1fc80e2a7e7052c0a88024a2930de48a453f1a0ee07029f7d28b02494fb61c18385157d4fae9b590f4a7d315a491653e793c62bda9f2c05f219d4f8e15e8f36a7c307dc7e253df869a0cfc18353dd81aa0092663c3cd198d4f6e9e1834d067e4f5a9ecc2dd0ddd1e863d08fb2a7af0c1c184803d03dd4f564b289690c194f4e40c9228a7a30e7495e822701c233748f782a6a1cf1c84873467388ce19ca9e7c2db00490c4613f831103754f3633486d2983b0db460e9354a79741e43b353c9811e06da9b7c36307024dba3d4c6f10619163e3d4881685f7049417d858f25161a7425e82d3274d4f1e2c884a4a78b00e418653c3853e4ee415153c19c3e082c7094e5f9eca3c041058f149ca3394c728820b1cbd4ede0d993b703694efe15a82bb15ed4ef601c922ea777016c86853b980b6141a9dbc03701614ed61bc93b3836a06cc01b9142a72f42541d649a98576278a2c7d397135a26a42c786810d064ea43638bd322d94ec659b82b31caa2cdc993865f83ee0acc787458fa72e163c59b93a515aa02fc3bf838f0d3a12f44d489ad02c245b4369870f0cca197c30681f70e4a2dec2d7816f03824b4c18f53af83ee394a9cbc363272e1a0434193a905521ac436486c7058602dc2e0916d19721dec1bf83a5101e41d45e98945184225d29d5c71f0e362f4c30e93aaa75b394472f82170416359c9bc8e52a757007407153a9897a1a749d3c6690efe1b6a9d2c77f18654e8e07a8e14a7430b741ac539f87920f2c22c539d817e0702385c3d70e1618ba9c0d381061932e61e68cb8a737079c130539998b644122c7c3770eb60e7434f82c3044e42ac966825f05de4344845858f0ef94e5e3bf86690d3a49d29cad077074948e61bb82ef24714e4e01d90d6a723006c0bd538f8172058c0e3538983ee4dee6c28f0f26f3015486c5349811208c299bc2ef06b14af62e2839f0ef94ad60aa81b685f70bec09252a3856a440a69dc5a11a750bee5aa836325162d5459682b505f53c4e33f937a85f72d5417d877f074a45b4407872120ea3c4c5b3528b8efe430288fc819075142062d781c0984302fc6104f13990a30cc56542fb87060e145968ca3159504965b5812505f64af45bf49e386c6440443688af0662420217dcb7f06c64e2c408881510261f1483c87b50fbe1f043b287630cea1bc415e910116460bec334874d0e6a278a34ac7e7266d0bee5bf8363057a01ac1c092291022205440987c50fc641e43da87c105f64e2433a85830afe0d8c2d08b910d2a2c8c04c9337020603ec5a684b101721a8425546958cd23c4c0c6816d172615a434a4f138a96153c34a8b9285f72dfc1b183812452204c3e088150fbe1ed440890790f8a203c3fe87eb057a0bec9c48b7f070201ac15e86691e262c8c95a809905a6040c25886a10da53c4e1bc806b0afe4a2c5a681f70436077c88f830d027206ac0c4826502c6059c1a38f12a23f15fc16a83450632058c0b38f13a1ea2baa17dc06b0cd21c24383870105fe0bec3a3937917224d246778b4d154a07dc33f8b231e26099410f92a29e27023c055810307ce12c423a84630da6447c789521f8072487a894c37922514e3640c938b857a0eb29c4cbe915494e1e0308024824b2dfc09292bda57a0af433483ad102241e49c38b7f057a0eb440987c1102a1f7c40787fd00d60ddc1c0938303ee2d341618f22a707086c0ef830b060e04e416a818f0636152c3878754a57b0af49c141258cd22dfc1b182bd075a204483c937d024a1d3439a92bd16fe0af41d688110f8a204c3e088150fbe1ed483c89e3270f44045915385a21a07bc019846293c701ac4f1837700d64a2c5a681f70436077c18681390312058c0b6922d17254a2e1619231011e040c25891e493c70ddc4f389e3069a0bbc16d826504be023c36886bb181603ec55280b90156028c01283f9095104965bf8381251604929c1c36326fa22bc40c838107554e061a68264a6ff1bcc410537d8de21d8a9bdc0990485) (q (ReplayFast.packedGroup 6 0x12ba6adcd691ab603ac6dc549da212451c13153af87ea4eb62dd84a4980f010c5d5837707662cdc1598f2297574ebca4e804306462cdc0fa80e521b24c9c02f81c715aa02fc6038bab24724eb26d1cda31b614f1e2dd93c6995b0ddc91c825305fa32b2a50c0e528f22dec671949fa2761e5aa4ed3af00860c8c59b81f701ca01ac6c1949f15aa527405f8e52a93f01f4858920b00a60034a3c817aa93b0144071800b10bd526e0358d82a93301ac6c3549580a2525403a549780a201e4a4ac00b01c5524e0b38ead1b0e52468bc920aa91f1e0c1db548989ce166aa02cc0b20c203ea5fbc5c10e3e2fdc3bd54038b5e0e4c671816f28854ebe16693aea4fb0dbc93e81a4a75f010ca448b3715aa02fc9d781f528054ebe59b9405275d5226a24804328022cda602c1f71b4d2eae5d58c04a903014c0bd547b805e0972a38c0e1053951b61cc83b6a0e7089c14e90ab01721a1c8398ccc8f7f210c3df54678546476c14e545b80aa141aa24d0d9264e017c0e34e73a8b63742719ce331b76039c7395073a0e64c92021c3a300851db6343876ca7071ff43de52b583ee37049bc8fcea53f152c0c752978ab6063a8d0c2c30fd3089c3f447a98d064a7a021c2bd01ca1ea402147e987361fa2846c0ab04b904f62a7908c8257059409e812a90e7059c18e46f382c643d216cc4b5020107e62d092b480870af41b1804306ee03941c083a5101e204440a881320ea22c43f587fd20f21ed43ef882b0f8251c49c1806b291201f416c897312ee2cfc6718b491c0207e494b818f031a04e418b94490eda0f4c25a87650ec610bc30c866b0de621cc8d052978a96156ca3d8b4485b301ac16c4e019c02087216ccce303ee087410d948103be074430b92971c02270416c4e019c0236c485f81ff21b251cc6f385f10012158c20583e51bb94a5e32c8b87252e36c485f9466a52f1d34a3684b10da21b1494b8102a8db51b4a46d2cf27dd522603580e52912338c5a49479157e522e2d89104a91303949ce920ca90f03ec080948588f21d92906c40519c607dc10e821b03a2185ca4082d9128e51e44ec42d9a9061db4959868b05b24832a41c7110e264836438920ca90308943448280a8ff194c96790bf21b24c9c02f91d09c031d34a398e010da23692a3ec00921b151ee26d8cd0a8db38046d75383a8e20e0415e8363074a204c3e088150fbe204483c880f0ffa22c4072806b28da0394334938319c62d242b4947b0e1e342ca3c8abea8f74df43aa53838cd201ac1bb937d03ee4e0aa3cc5bf0cd215a425e83f508c2116401a807500a60374a3ad1f70a8151ce32990bf21b2017c2a2547187020af41b183a510261f04407907500860b8c072894500fa44a40359471274a51cca3a8b45157e156ca3bc167031951d63bf806b03ee360c329916ca8e72cfc6108adca8e32d345c58b9103ee0f4c6c18d8903fe17c41ef546783fe43646f385f10012102c1f18ddca7df42fc99384a89c0336ac2138dac9b47368c1058e0080870af4021480d87020ea2021c04301ca1ea6161822706ee0b8c1b183ad1e6e204483c937d1e663c8c3a5874d0e6a3cb47958f3500d6184c31a86df1b0a01f4202865b10fe224c37e84f10eca3a2c33a82fd04bd049609c87a88087519c092880d00851e5e0b68715063d049e9bc8d9a80870e1c0728363074a3cdc408907926fa3e440358d9b00fa10143348f810c264de479081d3041618e4786865b05fa0794129887f1d36217c90580751c4a399c75c804300ae00ac0408f61024e0f0c3cb537b82e60722406d467024a1d2c3a6874101ca2034795806b26f636140fa911305fa0794745920b03063aaa406c387075a204c3e088150fbe1ed440887c5101e41d43639471101a0d8c1bb81a527de04e41a68249061951c603588b106ee51c41a2834727de29ec0fb8ce304362a840ef85bf061a4fdc09c808f031203ec0b180b903914fbe03583631816023c13281df043607dc9f7547191620e1ca398a7b03ee338ca3885bf154151ce1b18387034a33bc09c93ef1162338c0fb94710b1215fc2df8511171951c63fe87eb20fa43d405c816328d709fc19a8318a8cf3d240928387075a204483c836326fa0eb440987c1102a1f7c40887c5101e1ff41bb8f230d9a4fbc0fb806b2705509e0729211080a01bca364125824a0eb440887c5259a513c552412581ca04943bf869d22da194c79094270e723e04a3382110da6366c25e807ca84f1dfc7a4412581ca0ddc1718125154a2d34a3583632206204440a87c520f21f7c0d28c0b26fa04e4047807d284e366c0ef93f728df0d34186546d80fa361aa35c0e5024a01b45c542858b8a02dc61d90f520fa1a1c387816301720a12a34c3630ec5519e33a936e8efb1a743be54658aee1dba864cab3273a2bda3f4c6a1219112163f484b50909518e1b0835f14e151861a282db28bf455483e522d82c648b213cc2790ed951760fb821a97af50845eb830aa8b74de47eb54598cd211825e2c0b70d222f12117c22f0ce54d7e25a935ea78f4f1c2a0545787ea116aa2ac70f23d9514e7e2927f1fe94b36161822725994eb69d6927f1ca55146387916ca82b1a74a0a4311817e0c42a27c36117d15136343870f2579512e01d850ea8932d1425a85a12792040a966c6a1259a0e748f690d12155511e88f88baa88b) (ReplayFast.packedGroup 6 0x3abc83b90c8a79741d4901527582aa41ea4bac31106f251b44ba515b860e189c9eb497592ea456c188837928aa010c1db8abf068a4f5c2f881f703fe3c428adc31106f20edc93a831106f25154a6f915b12ea010c9398345060e30840ef87d10fc64d7a93ac975169a16c4188837900d649d41db535f813219fc1205275868a0c2409c8167220a49963e987c10311456ea73804306220de4a2a927300862bdc559838f164643243e988010faa1fbc93a4975a9ce456c04c9265062225d41bc945529be010c591804306220de4a2a90c90fa620043ea87ef156649d605f816703ee51aa932c04324e5456e03f82a9062225d41bc945529ce1bc4021915b29be2acc59180bf219201ac932515b8442456a4bac04315ee026493a86230cea010c57b836d06220de4a2a935f05521ac4364806b00862bdc1b68abf12ea1bc43808767114622ac83a87b50fce03ec12180b9066212a46428b4926160ff423393f8a6bf2afc37894e5169a522c9e587d0a4eb010c57b809924e9499693280faa4eb010c57b897912ea1bc48c088ab0f6a4d7c59f866929ae49d29fec2b5055e2c32739d3fd04850c467398311151e29ec0218a71055e278a833c2d31e4532861698f36913b0e443f58ca086230c4444e9067062222741d18043277e2514591941f280925161b0942b1d5d227602193bf06c20b8c57b9419012a1f243e287b510223abc5a683a301ca22744a2889f167e02e403680fa9d5f0e1c1d5489da7da0eaa188c1910622010c1718e73166e2c341b78095055e08849aa943f27fe3abc19d94c1017202fc44e8ad4a9830abc3e487b501ca53aca6080faa9e301640ba543f86d61f0c3f081a1287e08f2757c36b060e0c240ef81391d5d09e61c488b10ffa09e440354ef829e0c22a6ac39929a953b6110823ca9c741f487a80d726d541ee2b1907a9d5f538c0d04e738f1a3abc03581f71ce550fe09c943e9d5f0dc43c68eaf0f1a010ca0c87c70f820dc4188830902720edc1cb8abf02ce518e0358188a7ff0b541c48806a6fb19a43ac4311a7fe0c440218a8f277e518c53d8383151e0eac408907926f950163b4804305c6039458693bf128a2c5403680972809507e05c80bf113e507c56a54eb8722088415787c30f921fac3da87e704fe03ec104823ca7ff0c44378804327fe2c3457b8361277e0e0c1d594e9a11247c2a6dc39720f9535e383870126ed456e1b6918122b63c4aa47d0bf09510c46a478310a0df0e5c837548f872e535a188c371291e536ca6f94e90de24ffc1888a60a9d3010c5388b2321921f443e28cef0e122c6aa73c39928294ffe9ff9354a9cb0e643c383b486230db411082af0622228c9be54e3a7fa08f2920c7cd2481538604a9404a9bf0e3c1c88aeaa91f0e64a475459897a5162a6ec6c920b1536e378804315ee50643e688af230153662c985850a1d535e1b8878d076d53563c39414a9a71f0c1c89075273953466c38f1104223d02939c2b305722bda8a3c16303153f2e84a83a8877b13442d783bc9f4b49cc0c74f95a28e002489a4d9d9b3a3e947e58dbc9b3b367410882171f29533e1b094cd82860692a65c20b1e211aa6354850705390bd61a682f504bd53260738db2a98f0af41598b36a98b43647e254b79b823f3c1048fa69b4b0ddc17794b69b3b36741058da4a987435c929803b04b942361bb81e5211951ee1bb81e528f552c6008802302b551561cb83b69d5f0d141db465f80264362021c65f28aa0e54021839b15aa059c035839d16fe522c3e987c1031a06243e887c501ca1ea46048a8f225252bc5bb90d709de3abc9058d88a943028c046549b843208347e95499a9621f4aa2ac0e50cbe51541cc876905c6526417d8043166e0e7c56a80bf298607dc03e8d83264e359aa4cc0430cbe51541cc8b37073e2b5405f876905c652649939379298635aaa4cc0430cbe51541cc8b3703ee0b8c3b494c3073e2b5405f80e5128a360ca4b8e52a8ab5154855865f07424c9c86c947180be4812a2ac04321562dfc59b865f074207dca4d804303ee0394a50807ca763455490250e787ee12a2855c323059a229a845c4e10e3a1c049ec4bafa5e62eae339860c8d5707dc790465f8086197c5d590ab298a52645d786ab03ea089c151947121ce2b545bd838b017216bc0b781c10fa62004a2a831e975f2eac02193b1175e1a1ca638ad4975f5264a6290ab0cbe089c07282a300b64f0c5d7806b0c92422aa4cc65f0d4242ac32f94c5044e0a8c02d80e5175e5262a63c167298d51c605b8735257942ae0218bab0cbe5314855947115aa1aac6038b7ea8e3197ca62822728e1531e5bf9443872616c4a219324a98b0b0c32f54c381ca5306037894516e1422e5d1908aa893161494953b1a186197a845cd85174a3644845821505de36025d7c377294a2eba852d1f32772071a839c40b1bbd2eae1918baa980f0e4c8394baf975e01d25d5d0a50cbf010c5d58c0706464ec4a24865ea97f16040db54b18f8206329d8cb3715aa02fc9d8465f808652c459b8bab0cbd52f61e98d88a97741d4a4554b9856607dc6d254b7849e0d62a5ac5c3296743d402c907ca9630c8c60354af86ee054405581aea95b01d4a528031035d52ae45194a99162338aa53cf0f1caa09f479854a5805e01d2702d155038d35a66b48e0501ea39c2a51c57f0b06))) (q (ReplayFast.packedGroup 6 0x38a734c61d003e038a6b5ce691cf6085c6b555718942125c22c431d87160b5c18e556f82661bae37582e0a4a30e3438a925122764acaab6c58122e555ae311870ca107420c671508986c6213c84488a4aa0705bca8153eb8b7e4faa4bac16712e934be2d0837b015634baab4c1f726f23c82ab3c397216155961c69250a73b0e449ce551982825462ab1c5bf230955861c685b102ce499693281beaabf078477c4e179c2e458c77d555d84fa3f3aaadc5bb21e155661ae835f16055196aaa870c84f322c4a328278aaaf0d8c3b2529da53a5502aaac71d09c214faaa9cdbb1b7a10546db55518de21d42aa7c71d0e464bcaaa6c5a12289485e33e9216aa9709ac18c554989c604dc1a8859aa22f194488b5547896a040a9a2c145268955163e9880110e5550e1ba804890e70b5c439554186d21d9aa9fc7d10fea0bb2a9ec00b0036057aa9dc0ab036d54e62b18752aa6f1b9c3865093a1264ada9cbd39723a54db616b8381101a4db418d553583e20982a99c01d002e038aa98c67504c10b961c482e48f97474c1c482d70f9554be1b3814125a74b4c8e9552d806e0562376c6ed09c60b82a7ac2bf072a0dcca7a54c1872653028f3c57f23cd50ae1c3942a89cb1394377513d871a494438a816d227954ae70b8f3d01ee3c8aa94c7330e7e1bbaa93c633176554963ae82df06b1548e00d800d015d434e83a88b121a5548637d814525a949462d69250aa3f0fd4230551d856a50caa8dc6dd092e1b52a82c1a523e204e4a825519828a2a72a8bd4e72152213aa8ac36f288d544e7e591d2aa2305b4a81550da0ea22c417d932501725432a87c5af1725543634382a6aa1702cc70a55098c8e1832a83c7830ef15416378907a92eb0e2c3fe9075063206ec0fa80b9053921b64ba87c6852f0a5c4365503871a1c5489e8ce2a53f019494f5501870a0eaaa7fc25d29ef189ca7b54fd84be00e4a7dc62103e153e637f9132a9ef00cc0f854f5844e429c45a87d121a50cc633a86dc850f050493e4283850e0cc41415099a13253ce9b683a4a9d71c143ac54e786ce05240d2530382924c0aa72c8111019429e1b787c520f2429a869c39321a5538e0188158a9970e2c64250a79816429c3b252278082489a969c7c70fee0ba218ec16f0b5e0c7496981bea9930b1c1ca83b4a9271fdc3e95475801a005403a54618e0a1832920c36f2482302aa13c01d001e02baa0dd4cb1e814dfe1e783c90a19485601c8037060947f60778d849cef1c8c1fe86569c6f38dc6e380e71ced39be71694c91cdd416e2e1908e9e8b19f48fe80b09e87059c7724ccd8012056a4f1c309007a0c1a33ec013001202c233cc5b1072606fa188c02f24290bee1c98ccc80870c448618311251619e433e8f43008651847a282fb13c62b5217dd12905c603941c5905b19be203c40990750f82059ca45806b05f62e440c6855b1715416e894806b16ee2dfc0b3948b0fa21f4c83c87c128c6063427891809e8b0c44021928b1e893d0e33e83110086518494580431e8a0db47a18aeb15aa506c84a8eae9e870db41c58f4329162a9482d8b7e9e8b538c559467d864619e633e86789e871f4483a87c5101e4d5466f8a8e928745e4888467da5160c4233cc04328ea524c4a3894315662bac56a836d05763abc4088f231e921f1483c86bb0d8e1b34a0d8f451e863d04894867d0cf218cc571942710fe4dfc3b154e387162c34591836329830ea483b948aa8eb0c441b89474a92703940359492a8eb0e5416383b2a8db0fd4a35c5bb28e9518615e82b91619517e0b6816715cd50fe34380b905414bde97b82a0a78b00dc9e2542ba88e1dc2116c22d2645507e0ed81d9053d4f9e2718174a743119c8a252a1a5a60c62939d325072616c495052518e2a1dca906c8b1241a1a1c992520d8716064c83a88b1199a0c5405c8807043e0a8a18ac38d0b62342c18a81bea1931d749d04e31806e00e418546a98d520a8a700cd911b06082c6c04d959c26387c1088d549ad3160c23493b6862335a4072804305a60c42189cd671b0609f46ca43119ad20c4c3b48043062249cc17180e500d6361417d807c90db02249284313862635a44364313808649cc6b490c9166e2c345bf8ad5071208841b683129ad30c8c1884d5b9ab635a407380ef1c6121b6021831103724f9c7008221277e21b2700c389277e03945918b0d06c60e9403581f7101e205445887eb0ffa1f7c671920d163e2c5403e8e00a7cf2cdc02193bf27cd50669fc84a8a81f138c2cd52b78b86423ca2f527586be0eaa92ec7d312eb1f040c5431186221dfc4ba514983ae077418347d5895612a423392b686231f5499583109943450c0d749658e12168493a47efa832497418243118faa010c591896512d2503c4ba83110f1a4efc5868ca106c6440c4078811116241e46718b1f0b7e1d943f793fd29c51fbe1bc834522920c1c9298f231e721b4423a8f3c8fab010c57b89750f1a4efc4f18b368627064c05f939d23d61f443ea83390fde0c4c13f540f8086507c9df940f21934fb44f190c8a81f507c02193bf281e2cdaa0fc78d12e95066182862b0611503ea078b0ca80b11a425753ff8b8651829fec37902a20c2c01c81aea7f301840bd4ca18de22c341b19103102241e43b14975808625d49df80e519414efe9df93fd166d43265868b2306c6) (q (ReplayFast.packedGroup 6 0xb0c147910d1b3d369e1bc83e71b4d4e8e25e86cd07960174608878d0e821d342318da701b20a4c161828b221a57548ebcc7f18aa085c5d24da786f2494c86b91d70bf2035c9f993ff061930461bc815113c606bc23180390e9a1cfc18549e386f2054401d81ae912f57749d144e79f463f241048dba887f526c21f820f1b4d10fea4d8dca84b31e3421f83f507ee127c24d83cb097a02e42e386690dae19d400084e7112e118c2a5874d0e661cfc60889e304b2145c8894c1183ba0d141a682dd27fe4f0c97993ca93c7456c1838309284a1a040eb815b09ca183244bc4bd0cd2180e44b86d689cf0fd425e800d0c061d3439f948913c60d0c1bb85a30b36139c2fa8c10a91300342d194888c07003433484630c4a168cade834306ee180c2cd55bd801a168ca448041007e56f4b15c741061956f6006803f0082168c182948986a20b74a44443f80ba0f2c05c962b2b7a152c21f878d0e9a1cfcb1880d701b242fcaed95adab5a570ab18c37928760c2418381d727e556f6b1584bd0cd256f436b4da1ac6236b41038da0ac63084c1068f9aac5f0de40cb805d079606bc0da82f10b0a0d64850808927e558b688495c4ac5758ac3a6873f27f958ae0a88379097a19a436b8463272606bab13c3631a1147368e6853eabd7302452c55abac4e27ea9e5c0b3279656acadf83631c2a3ca46c280f52bd558a6146830aac4f466c4f45625812e29520dec5ab0f5606f2b11d5bb057658862ae8aacac3f0ab4510536fa6de28dab0ec0b31e5a38547948d85085603d45f0561b87c6003c3065619a42a02d29e5c5ab17de0cac1c785cf166a4f2c43156178cfe2ac28bec2db22f92ef62fc8bbcac2b189c93048c78be2231aa25c0b502ae512ab09cd8f041a3c5a89bc26104be44dc1a69214ac23532c5125609851a5822aebc2fd2bad583e8fe80ed01e236329b0c5d310de206443287c510c641d405c960f2b860eb49b0560f8b5607041938385071e29d45f48a1eac1b27ec15b95b88e071c0c899541ba8363beab05d10d2c13143c181850cac0f397c07a8e00ac0b32e423183f70a022ebc3818308aaeb3be4aba8f2cac07002c00480e2ac030984acb8e5897cb2f941c095c6abff57fc15e82b3166157fe51b82b1144157f62e092bd073e46fc87a55fbab2e576a7bacf2b1b1e3d3c78b8f631eea56b420f8273157157e68158dc904223f425cacb9521ad57de3e2919aabeb411c82984191bd157ce7b88d8f04223c5a63ecc7d18ae08445d1529b86ee4a6aaf8cf710c6e3d6a9e7c377049e07949e753938c4a4e4a301c6850c06139aaf7c031061939667878ef904123612695ce611cb211ec701488b81da03a46aa451f890e14b41ff8d2b0a3d1a367978f2d1caa3cc479386330cd6012c20a868d1116472aaf6c37704c2097c1138f94abd743e44fe89e913f657a61c19274abc7578caf48e1b01ce3632af4c0eb01de3552af3c0572bcb00cc03c47cf8f9e06faaf1ce5b1c0603d46b355e19ee63d8c23c8e1ca3fb39548fe8f28848f16ac12381beabbf00cca14533785ee4cdaae6d1d706ee0b4a3d0ce911eee1e847a753619402296404b93609f2f443473d84629b3f57346cf820b042e369a6cfcd9f04223e5aae6cfad1fa608246e54fbb9f76573410582171b5957366d082111f353eee7dd8df304123f929c0c377007600fc9c055bfab7e5732aeed5dd1c3603cc6c655dd81ee03e46aa53a39e524e8c6c255db9f8a36cc1088ff4abb31834a0f8e68ab5f56bc15e95b6a8df44dc130825f006e51baadbc32b2b6d567622c86250d09565eace9596abaf0a3417f8512abab0de40cb95d3a1424f3e9e78358ab572aacad58ab6aba309d41388f1cab9f211c2e855cd95562adc1578a00ab2f565c57782b9143d3f9e13a82711fcd572e1d6959d857a567280bc27d202d57261b183a8ab8f0d8c3db9468ab8b43245d755c3ab8a0af4ae155c593fa0ac450055c385662ada9b0c4b726c1570633f9222ab7f56fc55382b513f556fe15682bb13f956f644b8462ab7716ac1c285d10f9e0702adccaab05722802adbc2b713f556d680a8dbb08324022ad9cd8f1e5608647b855b18fae0702ad7d5a52b5b0e2c5f755a59556569450055aba6562802ad4c55d15e1569e1c78bee9247440449155a5896e026415c9360a5670e2495955a3898a02a409155a1836e00942c08136865716ac1c2832aab3f164425754b980de52e2750cedb1b760604750559d85620adc506559b8ab22902a17c55d00da12e42174e79a85e0eb2291c5a70a4538e673c8dc901ce38e2accc53d280a4daa9c8c0132721565e15982ab142156562d09158ab27465ca655583871e064cac154618dfe518293ad19b212a49d2ac8c387070a2baaac7c0d1113d56361c78c84ab130aacac4423f8fc608faac5c263007a4b02ac4c2210501561e16b8141292656141049560a9270b5c1b381412916524c17455858726059cac2553186de1f1483c8c0b0eca023ca984c478b860e5c6235585a542522aac1d0750ffa201c0dd82770631560626d90f0aaff458c93681ae81830dd4060554587165512abec5a1036939a6a998e690c1955beab78358a9e3006ca78557b864a3c8aabcc5a10a1d55de1cf82a502f542661c09098aaeb085c6c255739c2a36140738e54aaa701bcaa94e7b806601d200dc01b002a) (ReplayFast.packedGroup 6 0x599ea5787552c620f3c30480230bfe1ca40ba8540a79f4eecb31878d0262022405c8f23279e152c6508d8d04323d929e7d6630dae19d4000808927761e3409881cb1e46599cb2580df01b253448b395a10532141c2ff93ceacc71e3409893bb03960224365873d0d7e1d247918c2b03ca598cb2b966781725996b2e965aacc702e4b2d965d01be0364b188f3d2cc312dc25988d882634eec07081310d96570ab1cd0cf29a104c607085c32776072c65c81312b874c9ca68413181ba035c32e87310e7a1afc61581e52c6204c29ddc78d0396022405c877f0e6a1d043a5874d2cc258e425884950d8a12449dd96632cae4d84a7895c2acc702e4ad9966301be0164ae1d5c30a8a56ec9d1566386ee02e4884825f05fa4a4c2c0853f274656ec15e8e68ac731b5c33a8c132cb658fc25b8f6d1ed63da46c68f652c723d32b30c74d0e961e3404480e101ba4364ad9965d2769597e86c86d72c925094b2ec55d2bfd56865da821919f554360eb82532b4136b6a868daca4930ddc17782fd252606bc2c29248abb74fcc0d9443f887e576ab2dcca11ec559666c78f71042e3c0ab2bc37701b2089c918825f007202bab09d6131e5559561b081a6ac9f593c820840d2099594e0ed825eaca3102c6f0564f8832109481a560dac663c8cadcd5b9057a5832757c3631d5d236e46a855711b559367b28f1504223632b25c1d722cd592633a8f291b0a3cb4795842b2c764dbc8ee8896ac6b1e342cc56338b5656ec2e8886310ca4d6c83c9623a2022c3aaeec55d1425328625b8ca0ab5f157451b4f258966291a650c4b314060cac51b41cb8f1a022405c8ca1039612c436886cb09223c9479195af0a96588cadc93a3037a058c2a2872327725342792c0e10b33565c79141cb811232843c680b90efe577479285990dae3cf479191671136225cb1a81ca9e4b1e3431480b90d9a1cf435f87491e4a58ccb2488972c6a3cf2b24ce31228558d6b1a82b72c8f156451c56339ec612dc0e54f259e523cbc23a8f24abbb0224650878d0b86038406b80dd19720b4cacb95dd0dae231c86795daabbb1cf4aee93fd2c6132863c6808901721dfc39a874b0e9a328425886d1092258cc9dd95af2c4656e49d181bd2c87058c2a25623ab76588c73453bb9e564ed49dd95e8ac6703849f3d597264e4ed66c28f2d04223c3a650c74d0e961d0439a878d01121dfcb198ca105a6037c06c829305160a3cb2193b527ce15fc2c2917919725752b21d5f318fa590cb22d24b19124cdab21c0b31b2a397cb20c4b71c02549e2148be09913321c63f8ba518d2549c64453e7832e0de49da85810afe16142a1933706b20b547dd8e5f1c0210a425b93e71b4d328636b8675118e4ee4a12932101be59041bc93b52c7a432c8bc8ca0ac8302cc44b963f8aba4dbab1ec5810afe17b42a18402ac7736147988f351e663cb479296398c762eca990d6032b2e4c84aba56338e961e3404485c301c2035c06e8cb905a6565c99386d72c662ef41bc93f3035e226c6ce55a186f24fcca1d95a097cb12cc5f25637918e433aaf4d3a3075a205c42385d10b52169c6d39553171156de32e86630e7a1afc9eb81dd069a2eaa301d5b72c6a57a430185a90b9e57dc43256358966284aaf4c4b3146e57a451055b7896627c2ad2d19b0f9a22bc88041cb839656dcad2839317dd58ceb0e95dda1ca573605988971c2a3c947948d85083e2f82ae2d10113f556f615e8f228c530a341ef87990c520c2a815cdc9043240aa61bc5a9186d4f9ea888a42a77716ec02d93bb28fe14fc2a280e127cd543610682191fc936b66d6820f1be5526e74581871b0952264f183e0a84b3cac78b820f1ee14f2e2ac8a9ea74715642a98b74a7030e1cae34efd81c242fa301ca1b14520ab451f4089897a0224a2c86690e9a1cfc22e86031dfa1b1c8ab925321ae17c49dc8d9ea2af01049c04efd86ee1b5c31294c324a64f7a301c089097a19a422e94590e7e1d343c6910d061600fc301859985a611be14794d085eb0ddc17a425986d63bf20e5ca0b065628fa044c2590d9a11bc16190bf27960222098c37701ae50eca12830902b613940e5408984b211bc16190bf2746022436683f700ba127c24d83cb097a1dfc2e38463026206720e5c1cb02b60d1c0108bae833b1b34a68413185860ddc3c684bd0e6a1d0409895332b9a44240ce83a103ce5712098c3770332035ca1d90d5061a072c0ad81310696166286ac1d703ce092486a84e5175d11be3c682590d9a0b4c14793cb274609643c682d301120384147828b0526455c36683f5093e126c25e80b90efe118caf98d95221a31f48eb85c70b46581c2cd8c431b4e39a426781910b520beca8687d110c61eec23785d0a747022412c86cd0d8e0fd424f849b097a171c9d1837705860794b01819929121d3439f8e3127be0992a44d5bd08c54e8e3c682590d9a0b4c14793a327971d34a6853a38f1a022412c82d301c2171c147828b05261b3415483f5093e126c25e877f08c600ec0208c7d2be63654ade960706b6310c6d38e692a1a0e4c3e1880f034a0e940a18a389cd315645024da78aa62942621c55913e530462d48c428113096436686c707ee01741e584bd06f21e3460893a31b4e118c399873f2c62022404180d701b219cc0da95cd05a616040f393d91cd1369e3c686cd1b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x10fa8f4d07d1c670d1419d830699bb0b749bb42a78b860224a6d90c305a602242e194db21860a9c35985c9ab2e4b3c9da42a7854e02242e194db21861dfc059874b0e9a1b5cacb84b1097a39546c28e151e56039c94c42a78b86066404483790f1a1d042e486bb0da20b4c66384ab095233741cd85830b2e11a428b8061054e42849f9834d061a50740db45c98e9a1cd43a587410f1a0de42e180890efe430c71986870d724b3c2e485c320fa0d14902846108c651e41fc910d21b60c32719d59706f21b5c6b484bd095e522428b963b256d1726acb92b70b9236e403592988b93172425b95af1e4a572c1c391e88a43565c86c81ff2bd2002402f867d0be236ec80490152b6a38cc0f782170a42290a990d5971b394a66ad7937507064a6295bcdbb202a08447e45299ab2e56bc1b195cb21f620442d49215a0f247ae8808a1aa26b43dc1d64be585ba44ca24ec47b1c3502265f280890d76127489484a10d721acc679829b087e1c2435786bb0e9a424eaeb917c893b1e3424e4dab840e084c6d5449d81121aec24e91349cb3118422e873f24a630aa251c1d72ca512765f2808909461aec250849d0d421ae4357877f0e821d3414d94591cb2424c00d960302b647ac94d50938b8e424a8f5d24b2429424e0cc919d22fa168c1a3835503b607948494e598172065c8f583a12cb64924b2e8e58a3d752241bb91eb068e097c17e9215a42a3d3c7b184751ee54856b2e949aa3d752bc0cb83772492097c130929b06aa076c0a581ab256d46761bb825f274e098a8bec37728dd44d63598ca09dfb494c8b34ca1853610fa5f2c0890d761a84359878d053611beacb93b4826302ccb004089811211bc09886d10d8a2f948949656988756846694be588de04c43688be50d961b141bb8efd293a016c21f424998560a34289413181123bf45f280b90f1a1c248948c4302620922621ce31226909260448be508de092477e878d01be44a465086bf21c21c3c161867500021a043d482270e120ddc05c877f1ed6225c9fb81e5188647ecb2d851322fa053c2dd954f02ea4dca621c37708c2310c24d849f068a0d2cb024ca18586595a124c78d01123bf45f2912904921afc3638ca121c2305421f4ca18172152c2b68ca126c109265f28249233904c62a5856d026146763c68efd17ca02e436b86690e9259947915131879612562c68597094911be77e8be501721dfc23784b10da21254248848b0f1a5832237cbe522624674366846ea33b02245f2913101be1c248f591e5118e46742838627222547ae384865d0cc646769ed834506764f5a898c78d05a6022477e878d2252580c89886bf264145f66d391eb0aa6281a898c6d70cd2198c1f1912bab2e573286ac37122553bf65f280890b86038406e87091dfa43542ff8cb90d9658e286ac37721aa0c1c18581dd02ae4ffa86ac37701ba035c0eb81e522aa50eca774efd8f1a03845f28efd0da2166277ec0890f1a03740708efd05a61e3489490d52213565cb0e50d58f1a1974acb90cf2b9a0a3472c4efd81122f943c680e10cd215b423082d301c23bf4afd41f986f207e27b5c1d703b64fda644c0af03ca4a6490a4be58f1a2f92621c46117b201741fb9109219257625f2c0890efe2f9489480b90e961d3462184b1097a1b4424a86c50922122caeb95ed2c6656e4aba4c4397ca1dfc64480890e961d343638c4305860e84993953306ee0aa439a870911ae51642318bd905ea0f5c63e805d2c59310e169828f225202ccaf9964d1886575cb208d94988744a405980df18863e5c6ca9607118a027445f4c898e9a1d2c0448be522521b5c64483771ed6575c8898295264e4fdc6a380d9245602ba7b5c3770e9a1d2c39a870928b2118c5ec83d900ba0fdc89a910927ee075c177913325e532263a586d70e9a02245f288c7177a4ee49908cad188751642318bd907b20fd48e4817909bf137c8be4be5811244a406b80e10f1a1c243a5874d17ca12f436886c52bae4f9c130919d25352f960709327011244a43c6874d0e961cd438480dd01ae170c3bf8cb918860aa436382d31912235e27482e32bae3eec7b48be51c020c0c2148f251442235c469936f0cee07dc30c8f1929063c7a7b4cf671ed236347b28f6d1ed6186421692070dbe44c2644c37708c60bd41ec943b226a43549fb830d029e44b2621d3270dae310c6448cadabae444a644c6d708c60bd41ec943b22664bcc0eb91129887565cb248f972ae91c0e036818c899f0b7438142f587ee195a0e5c425207504c66508f3c811304c404481cb0586092636695c28113072c09882c30da21b343c680890efe1d043a6932704920e84b0180b92cb60f8464482f518fa48e217accad1cbd09260e5813105861d343a086d10d9a1e3404493272c9a4c9c06b80dd0b8632e417a8199055232b40eb81e504920bbc17e91552be6591425b85c9038a310cb1f9375026e064426784e32746440c407846d107932b6b2c8e01096e10a4acd42f586ee52bca1d82f5061a4fcc46dd65911b60c0e25b8e5e85eb066465681c52a1904c63c681cb01121dfc2e393bb0262598c9e784950d8a124479182f50a9615c4399873f1856079418180df01b2595cb1883cf004605d42a44303817256b217acf2306ee56ccb2e80df01b2089cb2b825f032e599c17a8303252616141ac829929a1) (ReplayFast.packedGroup 6 0xbce17988db000a1aec09883770d5e128c35c86b30b8602242e3874d17ca47dc2538629079a1cfc3998baf27b24dda5f2c6bb06ee1abc25183cb29ae30ac0f39377211615c2179c8db0ada236c00286bb0d721acc35781310e9a1cfc3998e59185607940f3837709460f2c1fc8be526ee0bcc272815b004a44b4051826297cb0ddc2518c2b0612079c66e48db800a1aec09886af0d721acc04488db17ca1c246de90e1185646fc8ef91f72c1136f638486bb0d5e35be84995d727252f9600286bb0d421acc94c80890262001446d86bb06ee1abc25186930d321ae435985c30e821cd45f291f7094e51bc9ec83cd175e18325f2c3cb0112001439a87410262236c35d83770d5e128c35985c328de2ebc9bb82dd211613949fc81c89783597487e48db8d760ddc35784a30d721acc2e1819928b2118c1fc8bd90932535c46d8c2b03ce4ddc3ae82dd061214043d748db8d760ddc35784a329ae1cd43d783d717ca4dda3d7d15706ee494c8be825f17824a6a26ed609226d001609883770b8602242e38cc709ba1cfc3a4874d0e66452400286c70da212ac254859127b21ebc446856327ae4f6a446d46f0ae21fa65d794c28f5f12a48738437175e08aa002c13106ee137439f874d2292170c0448cc70b8e236c00286c50d0612a4a6182db0ae1001604485c30262137446d83770e7e1d348a487330e92331c61581e7000a158c16d84af0b224f6c9ec93bb045651c432b42dba7ae0c241a282db27cd001604485c30262137446d873f0e9a30ac14681e70e921fa41bb91490e661e3466381b90b8e3dac257859127b208ac3188ff720420014062cdc308163712002cdbd1bfe37f46fd8d6f1bb237e46f182750dbe186433583c1009618f4442888d10421ebc00280c4a0433fe410c84251fd93fe6810840d20493fdeaff8ff69ed70ddc8a485c3198e530c2b848db86ee1cfc3a691490e92331c25e90e709561b5c979859105ba54a226ec0890262170c7b58ff90d9a1b4416184a9217e1dfc3c686c711b6137431495f9175e0aa46638d9f03ae530c87e48db895242fc2e184ab0b2213741548cc70e821cd4a3793d9175e4dcc87e87d503ae236a87ed3a30aba0d8c1c090fd0b52566c25b90faa6e73eec12995e09ff302240988f6b0b86331c1bb937528f23fe426e870921c21b1461584a3049207940aa907d240a0d1cacc8263272232227fcd375026202242e194790fd23dac3c68cc706ee18a4a4e86c509462ebca7784af0b22543421f86530eaa1c04115863120563fe4aff85570aa22dd415e8a489ff34dcc7fbcff51fee36cc7fc8fed1fde54ce903918707dd40ae8158ff2aa1b422c29f8723045553be09880890b8651e49ba87e92905530e84583fd04552ebe3838baea93b1fa42549483a17e10faa3cccc706ee1b2c32e86630e621cf435f84ab09461644a0ed3d904554dd604481311ed61d049ba84dd2bae1b148be939382aa4a6a9bac74b0e6a1d0409887e901123dac3c685c30efe4dd425886c528de507425785910a7e4e4c86c805f039151be8ab83e0a83b022409887e91ed642fc1bb93750d8a128c258874b0e821e342e18cc70efe4e4c84583fd04562ebe0f3862e845718341158baea7270a9cb2e93a3075a205c42385d10b52169c5a5838321f94dd63a587350e8204c43f480891ed61e342e18cc7095612a436b859108ce42fc34193d926ea075c30684012cbd4dd67dd965d1b393dae2e18cc706ee12f4873866928b212ac23183f507f2164423384691ed6494c9c986c726ea1d048ab943b061a436c0e453938dae4e1c5eb4f6b8e124eec9e74bd78d060ddc9c9925321ae3dac01f8bd6a70f1a0c1bb87410e6a4f6497981d703ba076c7b5830d29860554a1352b7a84e3daa89bc377226d47a6b278daca25716a487d4dad9bae59446f942a79b5a4ada098c089054e04c48f4941d0d721a8435d878d0e121d34a3791df23ee4e1c0aa8505225551be2b185c31f3a01840e4541da3d204c415385c301121c242b187490e9a507425784a927b61b449dd920500be10faa0ed1e90e9a1d2415385630e1202242e1813111124f5c9ed84ab0da210fa9f3d3f9038d4f6e2c88583270d4f5e9dd806124094e1eb148514a3d304c415385c301121c249c386b30d724f5c87091bf23be47dc8f451bf8b8646fa9ebd3870d761a6435086b3054e1e3409881ff2b2e575c6ce5387854e1c243c681310b86022426e86d10d964e1c87091bf095e16442c191e9ac1247a29c3c7090b861cd4aeb9385095e16449e7853f21864eec902959700be36729c2d5d70a2e0a849904cd18be2100a26ec5c3198e1c2425584a90b22160c23493cf0a1a055c0a78879240a17e49c34131854e170c04484bd0f1a1c24334856d08c20fd41fc93bb279e12ac35786bb097a170c384856d0cd211841fa83f927764f3c25586a108c60f5c5ec9385259e04c4384837919a20c3426e81dd26ed4f3e2c885830a214eee0a7817b24090a9e04485c3054e1abc36284ab08ce12a436386bf29b61a1497b85170c4e4c82153c0890b864eec15351bfa37e072287ecda7096e43f45c48557171d4eeea6d93a7a1860b4a9bad25326ea1c04383860d001e435a9bac5c323d130feae788b88b3330fc2e842a7854e1e348618598a6e7554c2ab855114914dbe75793a2a6c311a42535299a59e)) (q (ReplayFast.packedGroup 6 0x27e4a0189e889bb56f45488a8d28062962237d10114210c4e05f941085e7302453942a78e92053a127cd5b01da03a40788d5e83a30f2c98583ff23e9053e3c6814f049e0b0c35d80890da212a485f86cd03a25342127c1d1029e093c35983770d5e128c35086b9011204c415382f31d6a477c69588db0e12422c615937f03ce4dda179c6a129050a9e6c78f631ee23cac153842b217e5164aff424f829e0ddc12786c5094612f404482f103a240ac1798d2b11b644a487085bb21161c8c89b8cc703ce08aa179d02b11160bcca518d67062644a426e431386ee128c3148baf1b7a56f49d142f386ee128c1e582f32252438489b8c890ca2079c00994c308050bce1e58377094618a43f48dfa849f1dfc0448005029e074417886d7049e12a409882f32055093e36b867500023a248f383770e121444286914924de093c97b83a085e7053c34083cb03a234ac1fb8bd708c50bc61bb86cb0d7e396474484a30796191c33187310e7a50720e8c77f000a053c0e882cd0586022435d86d123ce1ebc17884a9217e3a2436686c705520ddc3a0873507424f645e082f308de235c69542f3859a1aec36884a907960b0c85f86cd05520fdc1fa846308de369c17983d7256e08aa179c2f31cd24dbc40790752c2241740c2831288df12a416190bf2bc6094c2378e5e978331e491c8fba85e30ddc0cb81b52526092c17883a106b11ebe2c685970955074604481d10d7204c43d791f70d321a8472c8eb50e6a07fc153912711b507463c6814f06ee1ebc04484a90d8a128c72c8eb503a21d048be8d6f03ce0bf46de95b32936236c15e93a28f5f1e3404487af0d7204c435086af0e96053c5e08741217e0a9c6b78d2a97831ebc35c8005029e0ddc35784a30d421d2c1e5877f07f2118c3a0873522ae42fc1d091131a1e079c17793772192139489647af8f5e1d2c1e581d1029e0ddc044877f0f1a1d0428b82a1195a1b148be84a31ade079ca618bc1054d32b60989425195a34aa3d7c74b0796053c04484bd07ee118c74493870dad074604491290f5e3ad472c8e51000a1e3439a874101121ebc72c9129029e3ad43bf84a92946359c70186c525264c74ad982fd0a1634ac9d182bd03a139663658e589d6b12f42308e598d6612a23d7c14f22520014044877f0f1a1d2c3a087350a2e1ebc7018e518d7204c469595b29c0744a4a5783e1032e0a841d092491f765974b1d47af879644a425e83f91c06118c35787ae9c070f2ca57912906ee12f41fc91e7036a4a4c05193f30bf2128c86b86bf08c536f66b385bb198e5432285c5bb0a81093e25483cb06ee439c23192f305ba432412783050a164f7a6a8c0f901ee35426b3c5892b3d2f9603084028d1b1f3c2e845c98caa1832179ca390a9a28ea0dec5ab0f861f1483a8865038203c42e8415783ba0bca0a7c1bd01121e340a786b30d721a8435d81570b9244a488445c99ace51620abc13117ca34ac6c78f631ee23cac2158a132c3e28da0a7c1bd01121724894868d029e12f436880b32b66222c46d84db1bfa528cb049166829f06f42e48709011212a48f38e891e7e36f4288814f02ae14341e591292c1202cc1f193df2bc617e4991934711b536f604484a9037a1a346b3c3f91f2e459a346c5c90e1206f404486cb0d9a479c744960b27be38cc15196348b931e340de80890efe172425884bd0da21b1436586291b7a34ac34680b3111755cc4458d6701e6380a346c6291b7a34ac1bc8d691bfa12bc2d285bb0ba24e8c4318865116241e4a3486f10eaa1c3c978868d057637fe2ae8b169bfb145ca684dbd9b1e39747b88f2b1ee63d3c07684250cfe284a2e4c1bd011217246de8f3f1a5602ccaf14dfb911253426dec1bd0cd22f9677e84628b9306f40448e8909520f2c1bc8dfb0efe36f42e4865517ca3cfa6fdc7310e7a4f64adb4dbda3ce0de40da9293006e12a4873866908c60fd486b850b0bea1ca43aa4bab872643b22e4d1e7036a12a46b4867d2616100a179c34d05ba2eaa0dec78d0e961724002878d037a1d2c39a874101120bcc25884bd0da21b14aeb93852b660744adc8d938b5633762e8852190c60c0e83a910485e706f427480050f1a1d2c39a874101120b8c25482f30a2e1b1c3d08f690a420c0a46dc55d0aa6290a181d1292bae02cc70083032a4e3652290c51722520fd40bc80b31b2a11e475a81851b2506f6002878d0e961cd43a080890efe236c25884bd0da21ae43628cdd0a2e528cad98521037a34ae2ae959a837b145c69581d12b7216ac2e8886f103236f4059888b1ace06140de4dbd86f24a4c9db931d26ce15141bf95c9274507467978f351e5a36147998f311e4e3be430886df0c7619ac1e1918f03a24b2a695c2fd221a4a4cb1d80b3111634aa290c51728fe148266ec2a12b2e4c84795910d2c75236e3c6874b11b6172635086bb0b91236e002878d0e961cd43a080890952145c17982a911b61e845f2d64d096e12ccacd47a185c63eec7b18f711b1e3ddc7bc82fd221a10ac36f87a091b712a428b83f507f23e5c7dd964d27460eb4407907508de39a482e81851c0111be70080ef1ca10bce254851725ee11ba16dd1ef0a7d04c68fe960f1ace03e472d40058112170c0988377000a1abc35c86990d261aec25188db05e61d3439f87330ac630ac16d81e723ee129c9ec83cd0c19) (q (ReplayFast.packedGroup 6 0x26c61b1942293470e1c2d6932f1d5d25763e28ce6925716a461f92f09153045c03c48778b3a1432411cdb5081236da3d0c1e11f411dde1ba957c8e7b16442c1850c8d4b16242f145998b521662339c0151999195e1e98f568c8f0e5c9f5455182ce0e2c12344e58b3e06da26ecce7232e06fa251d1d3232e321224fc2d72a210e762d48363070e174417ad11f10dd092687b85d283a30e743bb41c3909e1bec454405b80b6438a0cec3930385055e1c88c10810b055c3bf8005033a0de4262808505520b3c1d886cd05921aec3a693ef05ea029404f81072252479c25481b307960bf40a581d10b86072403086472bb63eec27383ad1cbe2044259907912ba0d8c87f41d186f2479c0d9814b05fa12a41e587af22524fbc0cb83a12142576c0e883f904910bd61bc811b036a03442f683a12c5d09260448fbb09ce0e041d68363101e43ec83a88b10966092475e81be84932b7c6718ada810b00142628157033a1dfc3c6874b0e9a092435092cf0cae02a4042930501a212841d0912905ea118424f95f2849306743a58741000a13140ab86d70cae02a4052809f11362ef409080cd0491127e27384a31b390c46088831086a70dd4a2a434f86e6313216fc2df09c908be352822e86830d4c00086750682098a17cc5b126b5099e02c826685eb065c17e9449266d09266d3837927e650ec186415782ae0014262878d059e048c0ce877f0492034406983a105ea1acc14d834e85eb1dfc00284c5033a1e340ab82cf0492034c06883a102461d2c9f7834e8493055c650800482af001412482c90d9a1b1c35d82a90f1a0674262877f0e821cd43a682f901a2041c9f78c7d2be61374230951f08c64e7c17a849b093e02248868d9523ae055c1b18381075a1cf487d4157a7461c2c2808157061a44cc19f86730c1a268c4d8940312551376af982e30aa213a4aeb8f691b2a13741b183ad0e7b204483c948489bb13747008429013a2c1a17cc005098a092435d82c927de06743c6874d0e6a1d0436682a90efe479c74487af0236208c1d087a1011e0be42a8951f27460e04153873c85f31444a2582f910ed208e26285c3189212ac1a2833b08d24f1405a473da44619fc2a98a6e8aa3139c1c0855d0ab22c4493a8a9289cf15742ac8b6c89bb157454444a385620adcad442a786c20a9a124c19d000a131409080d3264e1d2c06481230492444a1fbc215040e3f7a1a7d1131a1e4ed41269337174a086463f42f19b42139a124c039016906760ce8005059e13144118005033a0b3c12486b30d321a8426e425b81a20482124c005033a0b3cad1819d000a1314167878d02460284053877f06ee096c35f874905e2198c398873d0cba19a425180d101a6033461590cf049a584c3398bed04920c241a2834f06a24334a1d8551278e0fda5f6c24d0142029c26283770742432cb1e8c8902b652c45f695250455096e0ce8005098a0b3c09186d704b6459a650c2cf26092e561c18d12833b067435d86b3000a131465081208fdf16a487585ce833b1fbc36694d1000a1fbc0ce82c9264d067600287ef0592131425490bf03391fbe00284c5024203240668123172a0f2c6b78379014a58c4a1d873d0dae35a43f74d6f800a131409080c9024636f435f8d6e9b7b1b5c39e8e3101692e5600284c5024612a406480cd172a1afc2f68bbd1ade4a4c9f98da78bee18143424d6f816a00e48b34b95972a516400284c5024612a406480cd01a6034405c86d70cc61cf48718e3103de0c2c86593c71c6202d41f191292c620fdc7ba4d69977a4fccb0c4cad9bae10746f94c89ac120f3c8514bd79fce405c7e44b95972a1afc00284c50246226c8b34b95800a13143a486d6911b0dac0d34657a5720012323cbd9172a118a2a6cce315ad009e01385ce87ef0fdc4df854d1375180e4df89c7280624ca2a8c3cb2ba64324200861c89bb433c21f43f78aa2155c4e542a79f96069a0a7cdb904123f1a044c5a90b56169c57440058112001435d86d1029e12a43a686cd1bf9001600286b3029e1d343509298845b16a42d58a0a800b053c39f874d000a0de48a493fd22521e3439982a70a9602242e3822d0952479c74486d702620f2c94993d90cea052c0e8857107ee4bcc6b484ab0b4a1372116c14f0e7e1d34002837922924ff4894878d054e152c04485c7096212f436285d30ae2219443785bb20f220646638603036a222c2c194a326862234b18846f045a572a301c0890b8e053c0029129097a15c4362873f0e9a4ff439982a70c0615c42dd8cc721160de48a48c2b0146079c44696310456474402f86568c0716ec1bc8d691bfa12ba26ec5cf10ca41e4aab846e800b0a9c26e86d70cea053c39f873301123a249ec84a9079600143c681310e9a152c3bf86470ad20ff4301837722924bca301cbd725ee180a323c64706de1d9445688470b9e32942d48a5097830e1464244dd829e152c002878d0962174c431907510ca1b14399874d0e7e02243bf84dd0b76158c6638bc111162f5c1bb84a3226e079c13181e529860d348e8910706112f5e2e9886520f21f14431907517ad2f062dd8cc7284e02cc71880af226e079ca61940489bb41e43e284dd0c8e2f045ebd5ab195611ba5e0c7c51816023c1bb8263069a33e226ec88b011e302c26e48d7911210fa3f4ccf918160d34838464793ea) (ReplayFast.packedGroup 6 0xb41dd8c7f0c6e206c40e9115009e1cac682404f9e66340a016c10918fe00a42a585930b0a1434019806306aa0d2c31b8dfd009e3464016850918960f549058cc9022e083c675402d80c6209440f802d185e340429882fd021e189c1a8926c809f11541f7804f08be1cd428d8cf1041e333a28dc0630c6e00a42848825103e152c2c985850a1a045c087864888bf00a403186370a1220a4440859307d216342a581630a821d743ad87290c9632cc1078cff19a6481c3648cfc809f1154014854b0b2616142868c63006600a4031845f0a3630e4027820f187a045c0878c170a5e206a28dc03300a6482c25f807a88bf310465b920b041e045c66b43ef88aa00a42a585930b0a143422f83ef09da13c46208c251e6233d21f7c45508be00a42a585930b0a143401981090c36146c2c683e90a96164c29f851d07dd186e6278ccb2416083c08b8cec8a3b152c0298c39041e30f4368875088bf16341f480290a96164c29f85850a1a00cc0eb81630a3a186c27689cb08be059c00a93b115c1186e68e8317196d1156014854b0b261614286805523b2115422f84ed09e23094a2d8cf50be214c222fc51d0b1a0fa42a585930a7e0fbe019806307dd11562c683e90052152c2c985850a1a476429f80550066018c1aa834b07aa313c620851b09da0fbe5c084cb00e90f5602a920b021a045c354937883a70a3c9bc402988aa00a4646873b03a50a7e6fe86370f29074e0148d370e6a34e2087c03305fa0116a3a815e805304241f48455005201146988b9908bd011601484550c7e04241e180630e8e114c0878045178e2f3c30a865b10fe21f440f91151e5a21745ce8ba10a623cc4274829e808b11540878109008a1d346a24045808a18fc0318615229a0fc2087c74d1a3d00a622a810f18d21d1c31f810900c62e9457f81d30c2a00a42748f3107aa2f3c1f8887d222a0fba1f8c0630cb50fbe31f83ee87ab185431f84f30cb621f488a83ef173900a60e9861502122e9457f87470c7e0f0c03185850b260a7c29885150052030e5e78b9d01863eca014c0291786330c40e429f80c617c431391f300060a7c5e740038c2a1b7c32d887f103e3c9c1ea80031795074e0848ba515fe1d1c31f83c300c616142c98d41178e186c36f8bbb103a44541f88519177e2f0c28a85310be2189c8f98d3d1982074c438866b1a7e1ae46a24bc38ae201ac2668a40977f13a42798f3118592eee30d80631f6600a461684e91e612e9663f80630c7e185432d887d222a217461a410f8c7e04240318d311a1a18540878c450f2a2172087cd0d021234c422a8b991786165c2c685850b26084410c8cbd19c247cc36485f11a66487c087445598f6115467a81091a0a1b143688cfd19a6310c23d820f08a62fac65981131bf52e660198d0d0c2a18fc03185850b260eec2868d350cb621fc43e881f222a3cb442e8c29249e311257fc03308a645fa324cd4f1a3e3cb46184531807a490a22ac10918fd10063648c8286af045c03e429f84223322084c669021104de8ca881d222a0fba087c47b17e5042609b81090cba1884031875f0eba075c306806b11b104261aa8357021e1ad41a5810908aa192414f81370802317222ac6210ebe0d543ae834303ae1834360801104c607ba200c05b041a316209bc6c1026e0fa42cb858d08aa498c35a83512bbe12ba1abc58d07d21ad4200435186aa0d0c1ab4137826e0d445e8873117a90d465e78bb90c420fa4031875f0eba16342c2859303ae1c3c5ea87490a1a2f0c29f84ed0a362e044e586610c1904de3a28bb480c714c457f9227080a492c09b806306a246446378ba5082e31ea57fc13700c631bc5d2840d18d10d461a1858506a2164c3848d2d0a2114c62988c7e92a339445dd840b177114c6031813718de10645d243578226045c1314137826e01442c680630b2e129c031840506aa0d0c03e8113022e31bc1ab840b18d244344a8826286af018c09b8051003216343af85970eba075c63f862106ae1832200c597095d0d5e32184ae826f00cc202807a80c7018c57f8c6880c70f2c3af875d03ae018c306840103ae1d743af83cb00c6183432686310b1a16142cb8357222e17247b4841d0842109430a83c1080a04dc5e18bbf175a2f445e68491173209f429881d30d922f2c335868f110a208436f8bcf0e8e2ed27b5c6d117a914c61078bb0826f075c1e5835506a2164c01995e703de45fc8d88137004a4b7c96e40639ed2108421284051ed60184031805717422eb45e183170a622f427b5c6271ed600cc01c8bcb08f62e5a7b5c07b17493da663f8efd83ae188477e45318eba1d6c32885308b931d7c3ae83cb0b913cce28d83ea800719dc00188209e6300f49274f2d88163eca793c615084a00a277ec75f0eba0f2ca844eb58072094c08391428a6314c43944e51883210946834e318e4614fa701cd231a2210345e34dfd8c2a184c68c4dfb80aa57926fbc78d064653226f3c375035d36f617e91629b6f380410b82111ded36861c2835d05ae0e94ac1880e9adf33646b4d0f7101921b60a1886d2999344e1b982cd077133361c285ab21f532861cc9506991316e41cb90f498fb014c8d84c4d989a379c81c8423209d31366268df7081a410a626c409082e3772320c641224930fe39887391e9130ae77d8f110412361a5f6c39f21e9)))) (q (q (ReplayFast.packedGroup 6 0x11e47a941298b52169c2d284b107960f3431089e080570dbc3e29079290a302a003c02b138604a446c84b70056270c00383cb079e056c2e885a50b4e16a44df8c9f138d056e00383c910ca1f1483c845f19ce47c409c86f10a2626ec0fd851c825300ac4e1800707920f3c0ad89bb0402117c3e8886509ae174425885c9025214322e4c3cb0bda477c34e80b901a2271c17d89328a5f11dc23a84ee89d742a465a44d78b5616a4499958f138d080600383c91e9e08041dfc8650f8a41e4605847b1969080601589c307960f342e985cf09621694315415b8056270c003819f079213a40ad8f4f18f631e40fd88650b9e16942d1908e83f71f1483c8ce709e647c20adc02b0ab2270a015c00725ae00aa094c50f0de204e4a05402b91b2001c1b7819f00220f2400f809717d202bc3e688af23e21bc401589bb0f1638f42768e4280570f241e78876800f0dbc0cf80110792007c2a5800700562364057809717d21f143e68865115e329465a89c3025217842ee85d717e22f748474129879238f460184750a5e3902015c0070a9617240cf8191004600441e4802b099a04a44dd84d102b633bc0a1878b0f863a8c3d68ea4825315ac015c0070a9617240c889c30b9e21943e2907919ce302c8cd91f1196a00ac04784730122257c33a847b0cf619dc3dd82cf09a2135c26a88bd077e008c00c80110792007c8e989890dfa48c4448820100f621c40fd8792800f152c2e488bd06de06441df8023003200441e4801f137e159c4e185cf10ca1f1483c8ce718162fa48cd91f1196a00ac0478473012223644af867508f619ec33b87bb059e13ac37081290f3a216400391d3131248c4100807b03f7019c0fd8da88b930f2c1e685a50b9218cc4df8567138618ae2d4862a8c6716941e583cd0b5a18ae4e386218d3a12922e4c5c91386186e2f08c910a5d1726258836f0ba621943e28be9098a2362297c5e10baa176c649908e8a3b0f247a744efa86e32d2276c4ed09de502a28dc3c91ead117e83c87c5079247c467386f1027213c428989ba88ab0f2c1e48429082e40ca200c66900f10fc608994a487df01548d843d586ea1fca076cf2b1b1e03b472e435186a23dc47b184111eb50d461a88f65082a3d621a8c427081e3d7217fc59d0bc904de226828c80c70dbc84b8cb4805b10ec14640038006494c146856d18c6000c31680410b0a164c66a4003805a000c0318efd1a0e04dc23a8d24826f000c77e86bf1a4d018e0018c6f00c60bfc0eb83d51a2a189c1a885c9026e335a1eac02d08ee075c641889b0c4e0d442e483d485ff018c0168d3d1a22226c23b8bf8853f0a3c3d74137841e32da031cc6908ea00b2027c441236100b60168003009e348c031874b1a4d018e0018cf6809f3bf463f802d805a31d40018c6f091e321a016cc75026e318c14f82ff0c66013c335806307de21fc43e881f11063174016845508022ee45e7847b1f662e5c1f88b9c88ab46a485f4401805a207c0278063042232dc664847b1f662f8c60f83f184a636f2016c75d0c56495c01643ef809e18441f842ff80060bfc66d86d11a4d0bfe0618c5c826f31d414f8137053e0864107851717590a7e0018c6e809f000c0278d250d8a349a027c1d71dfa013c69e86270d9217246728cc1041a2f1c09bc03300ae10f403d404f8802013a061c43d022e579a027c3550696013c62e820f18b1013e86390be805b1d1c0614003809e00b4001875f0eba075c22a81370c42190c30e860d002248bc356835506861adc13184750d6e33a417f829b198a08345e58105820a529209bc02d08ea11dc09b8d3d11362fe209bc29f026e115214fc02d08ea11dc03183511a7a2ff490f8eb50c56303c14f810e826f04dc00183e90b2e1634253829b07aa117c657821907de2eb222fc211041e2ec41f7c05107dd0f565f3820f17c504de23b802d80060fa409b8d1107aa00b468a43d587aa11561f4800309290f561ea8675026e3444310875f06aa1d741a181d70c86183400881ef08aa1adc1314455826e3444310875d0ebe190c14d8cb70c3a487c66b820d17720fbe0828e7a87ab000c17fc3e90b2e453a09bc0630c6e04dc606810f1052220417f8cd706a2484468a43518ebe189c12a868485ff018c10c8cf517720eec6fe865a826f18dc031813719ae08641078cf5177232dc0198051077643446fe8d1d0cb621f488a83eb10ba146462081fd241504de00183e9026e2ee41088cb70536125209bc03310bd043e02591ca82130a6c253404f800631d2016c6ad092900a6334939e800700a4084802d00062f1c0279257030e30b2027c109000634440168bc7005235048ca881d222a463c6a18cfb0e6a3512001c637005a00a403180031772084410c8cb719ae1af43648d171a2a481c43e9115231e142468e91ef1881000e31b81090052152c016875d009e000c315925701870bfca6c870c80070424014802d0c6e013c30a80630006189c3648531018608645d98cea800700a4084802d0c6e013c1e18063021e000c5e7821919d5000e2768bb317aa1cd40018bd0821f00a431b802d021e352409b8bca821f00b401486bd1ed618dc031810f2a663532087c6371765013e6218bb50d9233f40278bb31a01013e315921f08f62faa016c02d24ae0eec087804f1845043e01683bb19e9013e03181090052) (q (ReplayFast.packedGroup 6 0x116248dc55b00e2063a453cb97002216840f989ad075e0d8c2fb83c9079e0ea4408907928d21d943788675179e145416780a902aa54d2062c0c51ff2372a1d7c383070e0e144bc89e719462522118d2d5115e0cbc88f41fb8df63a5a0f9c00712360dd430285ff0bee008c008860903f6229c11881f327aa0ebc4b480a92b2a057c0d7496991d217fc00c801100ea01ac6c282070a0e360a1d7c5ff0c0a18242fb81f327aa00440fd81f1000e246c00c83af2b2a2f9c47443af932217dc30489cf0e1a1bec78441f383f6264430285f7002208cc0f981e10d0a2f3c78342319322001c48d8375032e18142fb80230022182400f82c7059a0ebc118896903e6078462a82e106b12f9e03a806b1b01229e0fd89910bee004445382cd12d207cc0f08efa83f70b8c0fd886b85a24aaa3d6c3d31e99177e0b38e8288b719a403d44518032004422d891b08a22fac03d445188b6246c3d6814113221c2409c83c908b6246c3d6851308a221ac2ef83cb079210642128f4a90d7116c48d81390f5a0f2428984510796362c6c4840b0bbf15b44e1445b8bbe116c2d089cf028a07ec228865907960f2425f886b08b9177e22d85a1138611542b889cf028a07ec2bf83cb2682131465c91df13ce172434380b924e6252222dc13908b604e4228865907920f3c5f885150ada1d1c39f85df138511465f3801908a2004403a4be788a20064008807b17ce246c5f5c7ad0ada2faa5f3c45117ce21ae09c89cf028a26441bc83cb00320f3494981af0afe0fc44354be780220064228807b027215b45f8445b939e05145f3445182720f241e7845111d201ac22d891b17e605144e78bf10b4214543a18d9097e711440fd445b828207ea228c3cb0792114422a89c30996116a5f8c3c9079e55e25f5c13907921eb40a085130e122642228c1390bee008c00c801107922fac3a1874f17e2060403889c30ada15a422889cf0f5a051448d8991061607bc054817b1c1e3b9c23b8ee897e31d3c3a183cb0792373c6e184f3139e15b44e1934f098a371a5f5cd91030201c44e185691e82008c00c874d02f63bd25f3d293132103160628419084a407a5f1c40d1b211ede1b487b7109d2f7684a81a497ab07dc0358db097a313147b74bcf8cfe25a25e6c39726312f2e16883b8978f19a436e488387963d84441840b1f012f0e85b85d2977f0e443f74bbb992632448474bb99b3608247904bb5800e24825d9c36310191afe2d285a90b56169c35f4ba5896e17425d0c5a925e11e4e22a8793133125b6880896c973b000c6538d3d042a33a25cdc0791b3d2e6610a82071fc92e5e003891a95ff0e5c92c49db8792276c20484152089276e1e583c92072108482849cb8b72167c2f3498987a6267a22ac4050022006403d845492830dcc97248dda00210348044877a39e13da30dc16702da250222ac3cb0792115430d879d0d9631323ced64f082e10b421190368c37115430d86cb10ee0f2c1e4879d1123102420a8dd88c370f2c1e48c4c88ab115430d487787960f246d648718b8232823cecdd30d1b10846f146439e9e3d6c2068d8e8c370f2c1e4861b1bae37842038de88c370f2c1e4861b0826107c81a461b87960f2481d840d208d177e1e583c90f3917762d5838b0d1917661cd907c8a37146c00392ef0b3e457c48545d78d8a1b4412f451b87960f2428d85d90bae2e6c63684070c3517661e58c6f0816101c4418c7e8baf190c28d83cd079e17642ef85d70bba166a2efc3cb10e2220c1a845d9879a0f3c2ec85df0b35190e28d83cb1ec21ebc204861b1ef5146e28d83cb079231a47ab8f4b18ce103c3218f4e800f001c20283cb079221dc44188911e963d4420c88dd1b112246003887711061014448840d0816364446ec019002201ea448c007079621dc4418f5d1ec210847ad83cb0e9a3cea441c3cb11063d643658f609107220c20488911ef622f63a78f489123220c20487490d963d8a441c3c91eae1b2c7a64877800e0f2c1e487af10ba1d244388f4b081e3d3a438c41b080e3d6a42ec3cb079221747a584111ea12176203841d1eb91ebe1e583c91eae101c7b0445588aa0f2c1e487ae903f109483947af8f5e374c2078dd48f5f106c2048dde88ab108c22a44eb89d6339a3ced0272046102c81746498c923022319c8650ba5117e1619230877f0dc46fb40078f3a0efc319845f033e001c3d694b11d1d1eb60a189ce800f0efc319879d139e545c0fd84bf000d18ce22f86330c37186c6398c750c863dba319c0070c660f2c1e484c908b2117c2f5874b1e7918ce003879d0c66117c0cf8011003e02bc3d7881f09da1eb240fcf630bbe3dea3d7c6330f5e13b463d8c790b6a423a3d7c011033e007c00380af0f3a117c3d6c8dd012e131c70d479d800e1e4c2b68006877f18cc1df845f000e174c2a58793897a00a23aec4bf0b911afe1e583cf1282327c4a64633800e12f431946a98aea1742324c09724f51476419847e8a37147428d83c90bb2177c6348c67211d18ce22f851d87923d3222fc00706de117c297851d0a9615a42b7856d13b6273c26886328c8717742eb908e8b930f2c1e685c30b9118cea6681430c571f1c42284f68a3b117c2a5802b0a39172606884a68a3b21942b4812889af0dc41dc41298252173a22fc4b1005108061c383a883f723a4021899082b7) (ReplayFast.packedGroup 6 0x12430285f707960f2425f84a911d24564342866908ba042c36b48e98796012425f84a9017223d45fc832a8b9313142e448838cd21b5a3d7c7af110523661b082008c1302e430446bf9cea557480e41f380920f2c0f94609aba2529a301c3971a2517fe054825c803f007c3c682cd01c601241e5801900220f34304834f111e01ec46c85ff094a16ec3d786028bff00642ff801f0f1a0b3435f90cf1be2404c1068fe291b31314304488f89962442304c01f0f1a0b3403f8019002201d42ff801f0f1a0b3435f90cf0bee0c8c0f894b7111e1d3c6d1860904323f02447c45511d2252415989708d7f007c02485ff072a089c9e1461b8b522e9228dc04907960f342e184bd094907ce26284a8803f146c0f980e3003e23642588bb50b52001c47c83cf8ba2008e97e8864803f2364262861b115a211c3c6851b03e60f3c46c84b10022007c05880230ba2174c2a586be8c371e3446c80490c0a17dc342861b05a2132c36a807f1376253230dc78d0a36038c1e788d90022007c0588023124625b40f984b10b56174443183cb079a12f430d82f880470dd40118011179a057c6f3461b83e616942dd85d10ae2219422a907912990f3e46c89950b4242cc0898115243a065c49c908f07920f3c30d89c70a1a2f643a2888e938f065c49c85a1211e265490e856d0c3704e428d81f30b4a23642588c470b761744432886720f21f044a6855d0c3526ee3a78454932b16841ba801f276d26461c98c849313368c10482171fd125be5dc8f0c82533b040948215040e3f4a4afc78d0cd21d5a4a8c7491f252536880895e922319a436d48d98c0a17dc342851b03e625bc46c966100921e3448848d992de01241e5801900220f244a68da7209640fc3c6891100f223642068dec91b3257c008801f016238fc46c494d92a225bc00c8011132a253416880791321254633a804912a225f63c686d892a300442fb81ef1e0200644b782d100f225424b7c0490c0a17dc342878d2799254616386cd21c637c41048fe2929b012430285f7269524e602483cb092a12f449c845512be262430285f70d0a19fc4b74939929a24e430285f7079600441e4868512fa26244dd84bd285225424ddc3cb07920434265895192a2265633f895e93130d0c1a586cb0d9e0ee24bec343069625bc36586cf0e9e0ed24b7cb9d0da2352a4a6c58d0092331a49cc0492261249e1aa8bea92230b4436c48ff882210ac6e9414f9e0236ac0a748c98f1617a2024c0490ed7146c0f946b589a205140e146098426081c10a8dae82533f141058ff48093012409486870b9500a62a58455005215644dd45158f1a0f520e0c9891331012602485150b92182435081290b52012434383cb096624cc95293250fde22e42a587d7038206fc05c816328d626fa304c12900921a1c35086091806249a304c12900921a1c1c98bfc8a2b04a402486872cc212dc3508c03119104a60718129136a1e3428a80e30092182425b88ef0d4217244be894d071e19a42e4894d07960f341e484590a962fbc12380b902d2129c2dd89e08a2b012407189c709663dbc359885c8253012428a86b30252038c35082b112f904a607183cb07921ad422c854b075a205c423856902511ad642e89c68a2b038c02483c90a2a182425989c70d4225f415886b50d5a1adc80d847520091ad61e583c908b2152c89a85ce8c1301247b7451581c601242d5894d0b9223bc249c4b71edd012607184b10d72012425e8883138d012602484b10d0e46344b790ec8093124c35c86bd0962038c3438371009243b41bf83b8809301246c9894c80930dc40244493892612c4071868706c646345da89950a2a0ea41c186a112f91456408881720f2211ca34884f0ba61bc44eb854b17cd124e35a86b90926152c4ed86b50d7212c407186870a2a12f44e345158b5243b42e8832710c6219445890790ed61d8c38795508927001c24988ff1222260a249c6b901c61a1c01180110c1214540ac85a109262eea488c6bd0d7212c407186872a8615442e5894c8a2b12c428a89210b970e34876451589620f241e785a117e214542b186f1243a4d8c1b485cb0ec5182635e86b90962038c34385f700460044304870d02be303c488899f2a8624e2607c1450df63a9a606cbc323a5176606785d898070e445fec7ef17f3152c014496f87221a844b74bf3811e047a5f6c47708ea388230dc61b03150b2e1658373252912767a6849d1ecd2fae001825e92a325447014bab86d608e40d3493993ae2eac49c4be78b424dfa1d9c37507652f3e1ae8b97978241dc684485d90ba0f2c1e48f4d1eb2102c7b249e782de3ae24dfc553137d273e1b08ccc93870d8c66641298252174a441c3c911063d5a47ac00711e926461e583c913224d4420589ad88323752071c77f01c526461e583c92066207c82440e38b82038a4bcd4cd02863e92310d57717d9038e99883cb00320f3400f869d095e188461980e292d30e7c1524621898a1882474c45512922362436c16d10d9229e0f082d72a5d18861e583cd0b82188227cc0a9023d114605482cf04c10ebea7392c509f107ce45388e900d60064008807503e626b415e836308a20ebc1d288130f82063c2a58455138625263348bd8914f07cc4d68363075e229c4e789490f82204c1d4494988a20f2c1e4891b1386132c334845d253e))) (q (ReplayFast.packedGroup 6 0x7ee264915081c713cc07188cd25d225fc2fc800f0042182c386815f03f6266a071c6070bf2003c010860b03ae177c2cf80e3061e1c340af81b306f61a1431088bf0cfe05144b048bf9e0e0b9c7c246219d2a3a5c37d867f12c10c3e2ef859f06c613cc2b59309117e23ac1878d09172e203c31088e0917f177c2cf92e68c4316ccac040e38bbe167c27988cb25864b9c4a986070bf2003c010860b0e1a057c4c590d70d0a19fc0718e948bbf17e400780210c16056445f870d0bbe23f44c581430f163a6a2efc5df028a050448645df802e008474b86fb13a61e0431081750bbe24d245fc4f30b3a15ac98492e9119622fc5ec88ea861f167c0078021061e15ac0af81b306f6159c4c2893d1186232a49ec59f03660dec007802110ea0074058859f03660cec6248935127a19fc5db4985918a230e3c5931a861f167c18788c30c871e2c4e544f3a2be17e400792ed0ad60f94010815f0c161c34072801700ee190c03681d71b1235c48b28d9709e6262a321c00f0042057c2fc860b0e1a26144db81fb828a07ea204c4090c85188600b80210b72188263ac00f002e01d4639c1d903ae31be6db8e011e3208247824c6daa625392634d3411225319e263891093a724345ec89d298c71e044b44c5d8e2a421262dc16d210921b62a7886c98b30e1c62acc45109d313e2ce856b0bc531360369296989714fc2a0870f02c64b62622c8af18872064302423b86fe0e9211ac2391e0e08d47974239847608e477c424f8132025c47b40f39ab6093c6a88d6d01e6381a620c099012e29ca61ec05900c2477a3dcc1010f72174261cc043148930d64488dd298630a8ca0f895a815f004c00480ae985f316c0df4579812e0a9a0d1c14303460f4c3e487c71066211423f857909ed30b61c182ad24e930a61c282b5272a0c4a612c1690aa6091a611c0d12409307e1568385183719fc5fb4c17896e3332607d46b0952058c34394428f5b12d43d64c03818e00125fcc3750b3e499c5fc81b297fb41f4a5989488e4f138c0b885428e4b1c9c392860c97f7154c6524bf999122ee48874bf786c64b6a5f8c361012a510444647a58b521e944274bdd86c22f7446c495d827225725f5c51117f614325f3c5bd0ee92f661c38bd386ba544a5e2d25d037d0ebe1c38c10829305241d746a78d4e1a8c3064bbba3ee45ca5dcc083006e00125dad07d17630cec0da46e78cda193430644ff8dce13fc3864bad81f641840d34ba58ade19a43a84b9da50a15ac89747cf8b561f3c2e64005800a41fa323c0050c8d2786002961a93b70014aed422b800a08aa4ebc0052ba5271e00295d4937f00149f949bb800a51824dac0052a9d269e00293b08fab00143ea499f800a4dda4ccc00517ed26560028e04930700149ff4971800a47224b6c00522a9256e00293dc929b00145e24949800a34ea49cc00517a524ce00292f28d37001434d492f800a4daa493c0052189248e00292de84cf00141334921800a44b2306c0050c1900960028024921716f460d4839882220e4087410d821a50a2482c03508760f8a204c9051b1610246c449058846105c7a540278b52009a47cc03507c10a7e14f8c6291df00c4029812d02f645c40af48d195322d7ca8b8b84853f23444778c5d19261b44468829f000631641058c5491a3234463f4495822201f214fc8f919260a7c35d8c5c853f23e462e8495053e42fa1aac00306aa0d0c12e91dd124d23e64688c7f11df08540018c5491a31d2c64947af840e084c5d64793800632bc64d820917611dae19d81b286430c8429e84a8837b0e141b081a70f8a06f4a1e475d836e143c288803b25a1068e0a181a28bef4a8c83b939c8baf0ff48e845c9869a0cfc182424183c2090228dc005014a46ea22acead1b0e060474643cd9b8a372c2088dc687934e8c1e443cb801a45da1e4cb770a9e2dea0f9c5591639038e7a984f31f0901269da80491b22083478c40498432083c6c14029844e1722008c8451061001ea548862800b1dac00380050a96115400880291216038c490866903e500a6002854b00922f9c01441f387960f240e0845880530014071875d002200a40e0c4b1073901263788011003f51a4457801990322eca008c0050a96001c00f89050aa6156407189a7133e26d44b28be70b52260c37883690ec6228c4569075108e01242e84005800e171c0f9801f003200441e488ef120a234407187af10c6219483a90790bae16843c9899f109e260c1e6856900ee26640e0806d000a37721e6c5f70a3615c2024c04907960f3425888f90949175e00f88ef01c61ebc4319075000e24140cb892f0bee416c00f88ef0f5e219483c8007120a163449185d71775248e00f8922925f007c3d7886520f2001c48281970b76423c64985d7124744044ad45d7832e423c1aa800300920f2c1e6837b0bae129247cc5bb0b8617da477c85d03e6038c47782bd226a1eba47acbb311d312dc124485d870e0d8c17a8cd88f5f01241e583cd0b9e174c2d284b109491d762ac89d68c0b0d741d445f7803e26d44978991134d17261cd928083e707cc22a87af0e92131442e41f38ed6007c0f989990eba007c07189b5125e0e4c02483cb079a12fc9d784a9134e02e42a98bee83e717242fb893300920f2c1e684c503e6129405c85bb137e0caa2fbc049079617dc25f85ec8bef) (q (ReplayFast.packedGroup 6 0x82c7bf404b9e8e1d2c7c9402d826e36640168fbf1efd00b609b8d990096112417e802d03fa3c2c10a8f3507763edc78f43bb83fa426a016c1fd1e1604dc6cc82151e6a00b401f885e85fb04dc6cc8ba70876012c7bf4137805a04dc7bf82fd1e1649147a342fd826e3dfc109881d1e6904de09b81fd805a18b42988f46826f085c785404b805a3d1c0258f0b042e082c6cc83ef1e3d012e31685308083330c78f402d9e8e012c0168f351d32322c09b8f1f03fa366417e8f0b0082324c02f81811d6d0bf609b8f1f009607f46cc82fd042e3dfa0fec035089a475209bc2fd1efe426c02582fd1efe084409b8d98821f085c6cc404b9e8e0bf47bf8e991ef2012c6cc802d1e6a322c10b8f0b0082060c1088eb71e3e017c649404b9ef2012c78583bb1ebe0bf47bf863703fa185c3ca82fd1efe18dc01a802d1e6a142475b917f241611240858f6d021e39921ddc035087648020fec035005a3cd417e8f7f080a10542138f5f1eda015c454404b805a3cd41018f870c5a487c7118479103500b617e8f7f0c7a3c2c223802d1ebe18dc0fe851900963de420a83eb105222049108f8f07763d1a025c04b1cca111c028863d1e16010421e41fd8c7a3c2c02084470096399402881fd087b113403d41fd8c7a3c2c92982fd1efe111c21e84491eda00b47af8f79082a18dc0258e650c7a3c2c31680410c9e0eec7c786130cb621f488a91b31d6e482c0fe8950887b18f421e464fa1c207c2016c4470c7a00b47854447888e366231ec2fd042a3dfa025c2fd1efe012c10a8f0a80970bf47bf84471b32333402a85170a0e3d7c327804b1f160a3420291cb1802209c7118887113618f47c34ccd85fa3dfc4a8c20f1e3d206e7b684490519111e17e82191efd0bf640e8f3505fa3d7c5d38d991036254217ec81d1e6a0bf47b684471f7e0a346cc895184263c2a21ec28d1e150bf621e82fd09623bfa40ec6cd1f250bf674c82fd00b2014475b81811b310bf617e89511ef110f63598f9285fb0bf47858e99087a061c6cc481b808248ea21ec041089e01ea17ec2fd1e3e10f48d28f351036084c8d78d989037469479a844f0426366221ec0d300b50bf61038f3505fa01440858ec485fb08246cc41d388ea3db208bcf790cb210147aa843d1ebe116408b82fd1e3e0a447c5915300623a6440d881d222a467c0e98e6485fb082c7858f470066080c9058f871d6e060c74c847b05fa388c12991f8887b10f46668f6c999f11d47c34ccd80ae11dc4308e229997198ca754cc98ea630fc3ac4cc78586427a5d8c1c9038e15fc5d84cc5801a00240bd4cc380664752660c5a92855243648691d2997b02e40b1946a834b0d84407881120ea1f1482e8183034932ce1ae936c930b0e24659458b8b162612633c78b18cd2e963c58ba4979b0dc45e64891882e224240fc41d103d325e018920a8e4f16fc393410f8822043a0cec5b10339000e0018c969753000c5d44c9b8006326a142c389050932e61b7950484f30e2413c4cb7a7223d123eac5bb0fa932ce15893fa995f304ca3749db86f2276a115c99f0455329e1ae90989943000c6d24c9f86da3c4a649c003247d32468949488990f000c99b4873871621ca4c1c1dd130525363bf894c990716f4392877898ff203c3024c7b87321e0c1524c03a312300c44f4c7985ea173a63ac6dd02521cd48b94c69aa6220422ffc37b0bfd2eee17d82752649274e0ec8f2103ae3c34139827d1e6e399c08582091b35273e0ec8f210d763c724dbc2d72a05182630494a71cc609cc729499b870a505a200d09b1e3d03ae1b083850b56273c1d580eb27e102b60eb80e5001e00740568e1103b2384c00b8209041635542008e1e931707640eb93c11c2126162c884990a7d25fe1c3912a92c30d9c5f4495d87ea2eea48ed205002e008408d84a902f6003c00b83f500f5245e0ec81d718de1d2c615491387623c822f7c6f90dea17ba486c7c510ca2fea483c77f18750c2e1b08381101a0c2c49a48f78f0a30ea478c2cf023d14be2978f5691d71e04a0a4305861a1d1c182430b8de220444ae830a8caf1e146194601899a46e211cc5b72669038e1b1823901c6245c300891d0b520d8c5d98d6f101e152c2ae85590aa622c4483890d12264bc426d870f22e5180648b801700421dfc32b88f1073e30ecabb82a5122605b42a98eed0e763bca071c3a301c60d8c0ed81d70c0223c432b891d11d623ec5ca91012aae23dc33a82cf20d923ae0ec82c91766203c83a88b111d5195e5cb8c688c031e2c30386010bf2182c2dc915f250a241c4f08657121908e663a8239001e005c3a78669120e01dc0388d8f25da157448b423983b2003c00b81d7047219a403b8c2a8473003c00b80752c9508de33a9556846b08d471082391c2208dc70a432f98aa0cbca90495385ae548249ec5ab220924d6a7483a891fb0d847e594ce91d70beca1f932491c309f413a8fc6919b1cec61d48cb9d0e3bbc1738ebe917f15642e743179ff63b5c18b8fc485d70bac8c043138b560c4a386c1671d711afe34386bf04ea09cc7364621914644022efc1f7063113ce85b8c0a86030c047cd445b83ae0764889800f002e13cc22d8f0f041219a403d8d8488b707640078017040e084c22d8d8289e7075c0ec9113001e005c77b8ef9041a116c6c044c98b6a4a1a187c3e30a1d) (ReplayFast.packedGroup 6 0x17e40ec800f002e00840eb81b1120a013c43a850d0e82506a10bc6cd18e5074e06181db098a075c0e98111123a1a1c35d86b7139e3c341058f8084073fac7f184791c5507c61b691010cfe4a9a0f7cf011c5211e47e141dd9312368c7cf82111f81076e061810b03a707640eb81f0835b1a1c9634175896e25fa08ac5ab185103662cf85b909822322061c00f002e01d40ec81d7122e25ba056c1d903ae3c1c78d8e61041609f47be86b71f05020626d855f0a8501e609b84db0ac616ec35080ad0592030c03c86690d9e198c36184ab0952479c117808113761cf492f93ce8103075c305800f03b2278488c8c2b0e8a143203cc4db0b76158c03c9173015a0b240ba918521de030c040813701b1043e4dd810e81b30b0c35080d90da21d44384925b18dd03662558467022a245c06c41159376074c637407982ea030c05682c30ac61a8438e873500f2036408a86d280f316ec05682c3059205d42b1872f0e3a020409b84bd0d9208bc0d6860d03a618bc1ee8c6f00f2015c87792ba83a7080caeb81ea835b075c00b800f03dd05d635080ad018602042b182c3059204dc0d6871d03a6332c3ac870924b6076c25e86c9045e18740ba89ba83b71b4c5de87d483a706b4040856309b61b4439584a923ce41ec28683f507fe443401f8b9a835b02042b184db0b7614fc8b990e10eae1d541ff86d10dfe1c1492d87d502eb003c5cd408189b6158c2dd808081bf136c2b185170a81030e05682c3058e0b24861828f01be0a2c14980c3053e158c2fc800f03ba075c26d81750cd201e40e9835907c630ac3a285130a1a06b48d3837c83a7314c62b8209174505d6007802103ae05d41fa81ee82eb158c2dd8175257503665de86d2818702b4164813703b60fd406186ff1376074c11786c30d8e01f410a40c383b602b4149828b01be036416182c70592158c08780c30ebe17cc11786c30d8e1d640598445046a144c482910d042b3c347c082171b35080e88681fd807a144a061c563015a430c16480df03b6126c1fa828f058604dc2dd81fd230a1c7430682030c5a144c01e80c324d9080e2b1828f0592136c101829305160b1c14f8663042a143431785870d8e332c11ad1a70649085628083dd0959080e33185630a260f740f741fd8ac6432c289910d21de07c663786cd12dd076e06f80ad051e0b242b190c3026e16ecaaa92bb2196076c4dd860d0a26198c1eb83dd0c5a07be03c8c6e83b71a84a6e822e815b1a842dd81db01a602b20edc4db0ac60a84040c51701024aea09bc4db0ac616ec1fe8e30821b01243a58f371b36083479040ad8b7604dc056856309b6043425e849100fa555471880490d82198c117860c822f1674964410d8d4204342dd813703b6045c1ca878d213a1fca0edc0df2186136c2b185bb051a07bc8c281db0a8107be8bc90cb0a261c2491a41db87fa02b42b1871d0a7a074c289803d12e2137ca7d92c123c9074e38287090456496a08bc6a1021a430c2dd813700fa158c08b9179230a444c39c8c2a822f16ec08b813789b6158c28b8e312771045e056897101b201f426d85630b76045c0029113185604dc39c853e826f444c61587452476144a08bc4df064a30aa056d0c30d42136c2b185bb03ae008400b81db001e07642fc8607283e0a8419d83490696034c056810d00f205d48c28541093614dc2d0942704ba225c46286850469043626d85630b760fd48b9866919e64aec2f686db192e1cac83d40ad8bf2003c0ed81d709b6158c2dd84bd0922122c08683e30b361684a13840904ba235412780ac822b136c8f393710fa9043e2d0892720f5030e26f89708103145c16d4055a59e194c3ba404b8db619b436e4047815e01d2020c04701021e6a016c02d1eaa012c7bf8041081610742128f5f1eda366402a8f350a2e030c200405580963dfc0168f55008210946cc840b1ebe015c20281fc808304547c380550082366202ac1d31e3e012c7bf8c8b191a086410b8f351e8e0bdc7854041822a3e1c0e98f1f0082012c7bf802d1eaa01540878f0b042a3cd409b8116821f04547c381d31e3e01540878f8b1916080c44d86270066585479a8e2303e2141c32a8f471ebe32846009379053239920e9c04b1efe0844105820f1b323c2c1018f34821f012c7bf81d31e6a043c78f8211041636641018f0a821f074c79a804b1efe322c6468f4705ee0a440878f0a83a7012c7bf8219041e36648ed8f1e822b012c7bf802d1eaa045479a8219041e366478f82fd00aa074c1f88f6c83a700b423a8f54822b01040168f5500963dfc08a8f1f0422366408b845303a50456020802d1eaa012c7bf81151e16085c6cc811700aa04de430845307dd04567a3802d1eaa322c08a8c9300720bf208ac02d1eaa322c64680091e8e045412982fc822b09440f581ef05de17c414481fe808300b47aa804b1efe322c64680411b32086410882171e6a3d1c78f8f0b026e3db417b8f8708f6388c01c8253022a19f464942f78c4e095465d81ed00120bdc91e4137805a3d5423b8e23199e012c7bf821711363c2a020c1371e3e012c7bf802d1eaa010478582151e6a0c4471183570775010609b804087df388c1ddc4771ed907f610a807b00663c2a09bc02d1eaa04dc785804b1efe083c79a82031f0e07f417ec47b1c4507f60258f7f041e125479a41378096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cc42288ab09ee27544799557136521063ea89e507820f1c33a867f12d60dec2298cc70b4225ec4ea84f71082212483a88190626252c41f92a3136520fe3c682cd2a85120e3ea89e507820f1c1e289271366311c4a581930b5620fc42a8833108a120c8598de70b4204e427b89d489070f041e2808f0152120c33f896a924f0e043ea89e5122e252c911867f12d6131406882cf09f123ce479894b120b16fc0c048f38faa245c4f2488189c605c40a592188d2f1a5c485461d8faa246449385a9078e0f14499861d1102241447948818372220230ec7d51232249c2d4801107820f1c1e183c5210e173c434882b285e242430e84bd096e3482499c7d51232249c497c5a90dcd245e2d58916924f247c008934112291a9e1e083c50d4e555a492c91d17611b261e083c50d91247606580c70049245e1e383c5120b064c84346e786c61b9a008c16d00211b9e1e383c5122d18363e086068a4b19fc241401180220f0c1e385a70a4a1e9c43385ce8a4717140c0401180221f5448c89cd07ce27949d28947032616bc0b486e687cf1f54894849f131d06061ba8397081100463ea860d0a46247448c89470302004449288e680231f54008857f0b0a0f9c413898e87cf13a492983c1078e0de44f183e7120a210427b8139061a06bc1a2834d013e52cc4e349058a32241446440118faa0f041e383c522b2259c33f8bb7131e0de494981b50272023c27b80110905249627485190faa0f041e38905008623244c78841028a13da0c0c1810a3213a43ea83c107863d3c7a58d89088215c20c0c52309d2146448285ad07820f1c46486e71082060248ec523123a13a428c89048303060427b454780ae33442a3492380ae3e72482c7d507820f0c63b8c6b120a319248ec8c910c63292480c78d179923ee1cb81d92439148e30685230faa24044f245238faa0f1c1e18523128e169c47d8ca4920b10dc2b8490385a242f2291c90518761c3c4138903078e0f0c29190b9194924163c1890492071f54481898e920b209c3ea83c7078a24144c0898f06c6169c48bc5cf210e21bc199911e920b240c480c5a71202173a481c7d50086563c4734901878e0f0c47dc863109605b429248d583ee0c7a464c3c7078a16b441e48c58b6a22a63c59284913710b46cd464987820f1432441838306339a440c8c11206311c47946e7878e0f0c3734861913e1284afe40818b66020217fc56b05fd213614f859a89cb1e6492a84e490531e142db869d22da130464a85e30bda194499e482787820f1c42786fb223920767a788f91b1d1f563ea92ec9037495483447d58ad6457c2b3878b07820f0c7b08f570f370f841ef800919a11df60c983c7078a1cbe99996268e4b0d848e291d28c571c3c0b68ca689df0f041e381430c56533a198c097286a13bc15483308d670fd428593c728d6138427186b32ae20bbc1ed82908dcf157c42685248d93440433f86a7915620cc241469b8f22344a33ec5b90b3e17a232ac46908b2118401a82348c1b16bc0c983c7078a153c3dd860c8c9f064c1e383c50afa1f640df464787ea46b49d7460d909a18322f2c59f0bc918f639091728c5f0ad4a1a461d87ea245230bc3f5181d18361e383c302d21492305c5bf2575181e035818e8c0317043be430197320c02126c24d190d17e601c80248be741d44588bba8ae704dc2d081970ae5161e09b85bb0b42065c2b184db0a7e15ce1ff829f228a119c234800e8abf0f141e387ba8a6f3f2c0d041c38ab2213c0e188ad0ae6211c45f453186f602a4663451b9e723d042058f3a8187017443d404f809e030a284c5a90b562b92283d1c5034d137e2cf8600895b33bc2ac8bc2892b30e45ae445b9b9208247d54457804a05640af80a32af9114e1bd81b4821f043c0a081451525043e540814316b1003e007810e889b003c6414449801e300a223c00f1771111600786e68887003c353443d801e1c92204c00f17f910060078bf887e3003c28d4005801e00121f7c00f0c8d0f7600789da8457003c11543bb801e26fa1a4c00f13750c4600789b485fb003c4d342f7801e1f52177c00f133d0b6e00789988533003c4ca4293801e25c2148c00f12d90a3e007895a8517003c4a64289801e2522133c00f127109460078932849f003c34d4235801e24ba117c00f124d085e00789228407003c13341ef801e1832012c00f0049076e33a9430801f003c22d41d98afe43d20ebc183030e35f20e9c69d0db5056e22b85ea8237441483b83ac822307dc76a40e386ba266a061cbed1c3102b671d902908f240c2027c49d17da056a010cf0d003b3e041058f20802f15bc2f5400f818607640eb8021001e04444b7400f83b6030c262811b0042003c00e81db018613140eb80170d6e07bc056820b009d02b60ec8202809f4154722847920ad005e00b91e709521b4c0d892090886013c9858c7d187e4d7200ec0c3059e2ef2007c0c305a20b3c007801d016a074c117801d01860b3c00780b503a602b407141d380423892056c0c3059e0b24056809d129d02b601080c303b2075c7908f0d13a6082c7c686b71f0100860e981db0186131416882cf05920aa40ec81d70d761b1c36691e71d1212a410b81111316397c010822f046a093c0569275129d093e1c18385124908d606182c911f602b623c80ac845f255c04e89008043) (ReplayFast.packedGroup 6 0x273436489670152239c1f389ab07df1f540418155139a010c197898e87cf1f540418919014602ac00883ef0513153c4ec41558faa020c48c85a102aa48744d5828911ce1a9c0d8428981061f54021898f06d20a244a389190b8606044d5850513b214945fa83e713c914963ea86870d3a27942d6942a8a0b1f5404189190512251c2e1818113560554499428982aa020c3ea89190b4214143ea808302aa24642d083850512239c0d9837b12ce337c3738525101d0a261c280830faa064c48c86e7051207e44c7852518fd1b9e3ea85af0b621b9c4ec4505a43a26aa144c08f0faa020c48c83c1078e0f1428241a98352054c07384470512017430541558faa020c48c8155131e054c0a6877d128e0a4444f80e713ca127c4ec477d81061f5448c8155131e0da43be8977071e209c4f2816705ae560c40794d50c0a26aa413c7d501061df44bb85b1071e193e0b3864e8efb1f54041891902aa263c1b4816707161df44f285b10c9d1df63ea90c1267e1e0c4ec8b9713551cbe2df8235039d1b9e9a089e4866f3114aab4083810600442a5855d0ab2154c484890f122a136c19b863d123d0cde3738083118216a40088559121e154c48a84db0aba24242a583c7078a16ec1fa84bf071a10dc45a87bb066e312a373c0830b5200442ac890f0aa6245426d855d1212152c1c691730e1e1dbc45c88470c35148e9ae930a89ff161c2b993570a15020e008808309fe148c2ac855313aa31ec4e4452389fe148a323c721120d148e2ac855313aa26744e487210a46241c49b4523878e0f140c985ab0e5d13fe2a584ff0aba154c2918647129615860c985608c8f31ec3c1893f191e15862d585608c3b1f4488245238a46187227fc4ff0a960f042ae85530c3a191c4de877f05160f5c7ab46478b8a021c39084db10c214fa30ec9c5010e277a27fd129078e0f1427f894b1366264c0c985ab070a20f463f44ff89fe0f1c1e28647032616ac41e880f0c39191e2a9893e8c3b154cb1389a489ff1c842c3423186c608c4a344449873e1122241c3c1078e1bec4278343a23613ea041c0110106154c1a144358df613ea1a1c5a9078e0f141a1893f032620f43dd8863114622d43e885d1264a0bec25886870172479c25b910111c645644b14343886a2694623834311c510d61c3834311c615644e495952b82258a1a1c343078231941e18c6b0aba26f421a84b718e10d0e2d483c7078a20f4199c8630c35022e43184b30ba1020e2d480110a960f1c1e2855d0ab2020c4dc8333126e064c1c9883d10c6022a199c559071a16fc2ae89b90b52152c199899d072e43d40b1808b0686218a045c5a9078e0f142e884b101161eec45a84378ede1dc438786870c8d022e1e1808a86870f041e383c3078a1ff441e833718d6323c62f8c65063210ec1d881f502190cce2ac855d137216a41e383c3078a2ecc407883d01170fd463540838b520f1c1e2808303260e4c3dd88b50115020e1c68083120a44a426d85a9125224c42dd83f5065b0b5c62540838b52020c40788b1011703bc3b74083a252020c04389870c0a265a043c5bf2252136c2d08197011641ec0d9850f03621c1419d834307b213fc87a80870469022e2df84db029a054c073808b046a00941fd860a81cf16fc26d85a1032e072483e8bb5046a0d2c8e1408392521814496401180221874241808301cd0b9e1bd92b081071b9c2d483c1078e0f0c1e289170666421c2e7832d10ca41e43b18c6518ee31ac21b8c91051a3144923808318320b9c49443338666209c27485a9078e0f14843877d027224bc4c0837907820f0c6328c7718d606bc21b925486670ccc42e899c86671b9c2d483c7078a421c199832d1822009c387885d0cfe25644169595119d20b62e788691056136c1e083c3285e23cc4cb47bd8b9e006600c886e8dcf16a41e383c5122e421c49f832d004e19fc4b1883f0dce26923bec3c1078e21dc2e740e78906187400880e68d4f1f5404780a912921a9a073c7d501ce27622b0c3c7078a44143dd87d08abf16c4292c193078e0f1441e40e78faa24e44a385b101ce1df44d540ef8e1e161a073c7d51272251c2d8819307820f1c1e280e701de27344a68145131e010c4738de7011e1416054883d12ce20b429240efa272039e3ea8939128e16c40c983c7078a04e44a689cd0b4205544c7883d0f7a158428280e711ce45644b3910b03c23c0a073c1930b62157c3e882fb078a0f1c41e87bd031e20b41e080e701de11fa2b0c139031e0f047a787d50ac201c44e0494d8b62064c1e383c5246e253249cc7d50b7e24e409c894f13560e5c0c090f5139a058c4a687bf0315253e1c38939027216fc3ea83630752204440988430f8225344e6818b02c6158c2b992ba929b0f041e384f692731f5404189ab127227341b18827101a263c4088379008641e40d788e70eca02a44a4c67f12cd020e2df83c107862bfc1cb8de7010643d41f7803b1e9e14cc7a549398b7e1f544998181135524ce2d0907b124f1bc400f48f38ac245ca420c3990f0e240a319d4af0521120e00884830faa18cc418d34113b118ce48b9341274a24fa241c0110c3a277c3ea89e5090623b425b83c1078a20c4047847f105e18ca418c48311da20c409c81af1bce0dec4d989a912d520c63ea89e5090623b425b83c1078e0f14420847d1062)) (q (ReplayFast.packedGroup 6 0x7dca468f18828f0d8c2af413f8082281c41f813e822301045038a17028e28ec0888387055a306a0a3c13f0f1a285c0208a072186289411083972a860aa433f81f11f12231c36190a5003904fe3108a51027e285c4fa836f0082281c8d08a250722051c51d8561078f00ac1e341478f1a051a310c77f028f051c52880411866281a2b0c38313ea0dbc15890fa828f27d40a38a3b0ac2174443785f3903223622b0c147147627d4015881111b1157e158897e828f051c0208603140d04fead289f48223430c5124041822216ac527813f00821e14241c4c1078b45b434e871b0e3e094411586630da5044602083c50222293a21cc2b107550f161e2877f00810f1602083c50872157c51d84830235157e09f804107320b3485e443980820f141c789f506de04fc0208483128228ec4d895c713862fdc87c813909e21bc425886750a9629242e0869d279e144c25286d30956017421c4483808209a434e916d1f1a09d41398e67182a3c821e2d0c114490f0e15692ff220504fe020877f027e28948608040827f04fc51d8c1f142d051e1e089f4827f5354020c13f14a2010451285b10726051c51d8eaf06c6203c83a88b105f61dc413d8314828f0f0c09f82cd028d0f0e09f8a51142e0f0c51d839318350f0e1e18041144a285c110813f1462285c0f081f0878729440208a25142e56944fa92a9149e0db411085b106461e3418a88631146173c8c0854b0de2332218ac393032641d44588315100d051e3c68146827f04fc51d80410562289209fc13f146201045128a510be6228c43187c3055216c41b491d313ea4aa452785cf0ba21d9446d84b10cea1e345e3413f8082289452885f3027e188450b413f8082289409f89f507860ac451d43c394a2010451285f310c60aa42d883232552293c2e785d10a9612c42598a4306131e344af86690dba47fc36d864b04a104fe1bb8041144a29442f988a30f860aa46058ce7196a47c404781390cea1bc4131834d06120ac41918a3a80832944020813f142e0f0c28a848282ab0e543c690bc827f2944020815514620da41e1813f298228ea09fc13f078a293a0aac155147614961b194c0878727d41e18a3b06c20aa42928a17044e157c853833b11b2434c407455f87260f1a292c3c309070adc51d43c790220ea21e1c9f5072a0aa41b794f5142e48343e188a3175632d2020ca51078601045188a3b04d2237c00885b107260d741d5880f11621dc43b7863b2b8e2fdc37a86f911410f163c883d4808314540204147837205e47a1413f858e0da41ca85b1044e434c43188a30ba21d9425886750d4225f2020c011078628c41348a510726237c4fa8367078a28ec1d5880f102241d43e2867905f6417cb2a813f028e01021e2c9f514a253d41e043c394a2004413485b10726237c1df8a3b17ee571c7578619101e22c43b787710dbe46f21e0d5a5142d055615f832321a904460dc878102f2059c860871f144a07fc0884083918a2922008c62f078205544ef84830022020c0c883c7078a154c8434155878218bc008856113660d84292815513aa430c2b1897b0706157ca1181390785157e2b083c10c5e26cc29290c3056225ea1e1c0110ac20f044d9836107860eac5fb95c710221bc43e28513034e56942af847912d623b416784c52a62401c1fa828c82ab0f04317856102aa26ca282c7c310c6228c282462fa74a14962928011010606441e383c50c5e24fc2d393330a4a00442b0892d0c930d84406462f8a4a0f049a0894a8afb0fd47b045618a4a0f04a6a894b188e23b42afc011010612dc32444438c3e110a292c561010514160d394850ba113be2a58522878300441b7801101060f043e681a70b520f1c1e2936910ca17440c88809115a5212241c0830b4e16a44ef43c18022020c0c883c7078a16a42be41e58e461c740f74155810600442ac84ee810700441e087d5010626ac1b0815513ca0644ad28bd912ce263c1bb804311ce0b3c241880f102223243e290792a6227640d3876503ca023c33a80d104c60d1c114872e89071f540aa89e50022020c46c89aa87831f541e0443589b6556a041c7d50106311c1e0c94702aa27941c985b10c9d020e3ea88e7078a0f1c0088191078220f43e180110faa010c04143c18faa05544f280110086263c8e987c306ce06441c682d7100e1e343ea815513ca16b44ec83c1139a01e44bb822112ce0b341f7c06b05664ad21e0c7d500220f041e3814307de239c021898f29ce1f1c422843487df00441f787c319dd0fbe3ea815513ca157c623894682ab4e940aa43e7870618ba144c1f71f8d05563ea894702aa16bc418415580221f54a6a89ab078a0f1c0c8883d101e0dbc6844083a3a6263a008c7d5010605544e680110512020c3ea934113ca0f141e387d501060f9c4a381930b621eec3e8948a87cf1f540418155139a24641f3850513560fbc0d881af0afe0dec1bc8967131e1b2404c88e70bb225dc1c182ad0f6d0fbe3ea808312320f9c0aa89cd002204e41f7833b068e06d42c18483131e052c0a882fd0a9e07144ec808d04690fbe09c87d5010614144d58155139a24641f38483131e0de40a58151036a15fc83e83ef123a239a282c0830faa24641f38155139a0e5c6f390b30afe41f4a5981390faa020c48c8483131e035c1dd43e781061f5448c808f02aa) (q (ReplayFast.packedGroup 6 0xe443e688af23e21bc404b87c90f6a0dbc3c5806b05662eb408180b9096a2dbc5d2856f0e1e1db464c41958716059c0c4c14309b905ae56987810d4d04ae8318c0a824f12a425590e707f2119c1a4822f279d03de92a879922b901a6983801d808203dc00e8069024e2dec8d0812a824f01a400e8b7b0082010c5b3836316920e0c15a83a510221f1409391d31541049e034801d00822d2407b8b7b024e04ae4d48b1e824f2dec0218b67065e2e341b18383056a0e9440987c1102a1ed440890790fea203cae387650de219d49d28b93024e12d45c386690ada0b5c07f8278824f0dec2d0822300d60dec0218b670206023c0db81390312058c0e3834704ca077c9444069824e007407b804100d212dc02089a902560d8c02091a1057a25fc6518b2082574e9402082bd06c601044bf8b4b07064a8cae390fb101e205c3788577108e174c2ac855d171e2e24334912916d2152c1c182d7100e02ec07fc70f01b70c943aa40bb994e32cc0c282771cf101a6020801d01ee01a48d08b0b096e4404049c67f013222ac4568833108e1aa4240406981ee4e9400e8b35024e0104995801116fa0e444d08b0b06f6186c25b886310ca21a443390ed20f21ed43ef87c10d121a2c0498b5306d2213c3b2876316ea19ec37a85ef0b42208443f82d7056601a404781b7027201ac0fb8607043a15749104069802203fc08180bb017a09ec0348807032a1e8a049c01116fa0e449b1861b10c622c43b784b721da1a2c34488690f6a219483c88431342036c19482b300d6040408180bb017a023c04981f916ea4e8c09587610cf611ec27a86e309a64bd2095c0110dbe1bdc42d879f09a604aa06dc01116fa0e44458876f13421d943b1867b0dbe216c159806b0202040c05d80bd011e024c239879f03f206545ba84d310790356161822706f60e6c0cc87a92192423412782a31862036c06a816b281908962ae87028447168405c80dd01ae03fc11793c883c711a4a50416b8b0a0f72093c01d008203dc9d28127218605ac15e894507ce2d2a0b5cb7d02cb30243e288650c35049e5468aa302ea430c53c4095935229ba00ed4d5003a2e4c04a80f7003a2d240938041107e2c7c1b68b1f04420abc1ba839112021e345b3957f00d6078416b81f704361f6c6548806824f0104550804316ce474c3e387f70f821f243ef87c30ffa05041b7878d00d60acc30381f705ae4acc10e854b05da1c3c32c9550803b007404ad0c301ed0076a6a80f7003a0104480878d059a20fc04a84b70b52174443287c507de29e48e98b2a812b00444ee8b4b15462da40c8836f23a6050403582b3071207dc16b87c30f921f1c93e952f100e1ff43ef87f702d605940f18223044a0c6c10e82ed0f4618d42f7401d808224043c6809506ea550cabf8f0d096e3dbc367806b024e007204ac0411202025425b85a90082174443287c5047a4d548e98b00847b01042af8a78812b2d2c5518b2116d20abc1b79355012a08843e487e703c208f2088c78d0221157e9958a6e837b1e34aa14111859a135a07bc041022203dc5bd8ae700860e145b381bd0abe2d24302880f0ffa47b4310c70f10e5157e1b18ae7070a02fc15a83a5101e41d4a2f81ba837b2dec1b194c1172503de08881bd2516010408881bd0c4203dc2af464f93522c822afc041022206f4310855f16f918865698ae906c60e1c31082c3057a33045fb897f1e6e3c8c343867509621d2c36b462193522ac20dec1bd00820f1625b8d92866712c40e841bd837a01045698abd056a0e0c5fb96172546205c42384b70ba615740e884bd15b507463bf83c4837b01040448621037a074208ac363022907465be836303a106f61998b3501ef0d8c15e8c1681d706f407580e901ee56ea310cad3157a2ba40bac363056a05d20e8cb4b18522df2088c0410c9e2b9c0218b670c421b2434f8787196207442d2870f02211b265c986c90a2a2a82364cae70b620e4c0218b670282517c26e462180822d2431094d517251886573838f00862d9c310939c8c9f1b2432746e78f1a4a3a327c0410dce193a386d0a710c91b9e3c6928f07aa1b9a37cc3990f064c62199c3332739193e02086f90c9e01042af86f9957a01ac3c695691b351b9e52f8ab12c2e3072364c78d0d4f05e4386464f8c9e010434dc5ab096e18ba327d4d5169518be05f838f00d60acc64e46218fa62004a2f82d70bbd157ea458333a0ea0cca1e0cfa723f23702185cab1055e2af202fd32721b2017c7de42db8fa21f4c19c88012a95076e0fb82b11f89020e2e080828223551488240838ef21c6c16d40418abe29440ed89f5022216a4527804114760e1c47e808283b7044452885a9260e293a020c041140e076c20089f507820104503856103b7044452785a903b504460888a4f06164c1c4fa430b8222293c3108a3b2b4a285c3178a510082281c11c8a2507062f4c51885b9073e1e143bd88f706de0a2c0f3830b11fa31b439d8a490d7a471a317c041140e569450b91a1144a0444527862f0f8a33bc041462f90220ac47574621878204445278041140e15861cb869a82230444528855f80824e9450341dba9aa294209fc02703b61fba088c111002204fc51d83870082281c46f91a1144a051c25884b3148619a4158938122062fdc30c880f0cee22c497887710c761b7c410887f2442) (ReplayFast.packedGroup 6 0x2ee05d91728e070e3460846f78b0248ca0e1ca4d146a051452681c314691bd61c386048c17158c30546e3a42632ba359d351103e26b481945c9a7ee0d34b1585c88ccf05440f145d78146175a0f1c17302e2078a330c6610cce07ba345c55d0ab22e12328c145038518de2df837b095e528c23481b70baf02ac11a45778b06023227fc4e10ddd12068e0854888ff136c2b9850a87a3028c2404047878a011a17ed08b051e1c8c34c85d6851f09441158663175d09762d5852082eb158c26d84fe81770dec2c084e308a606cc055815e809f0f4ca1740478176013c1bd80f3096e05d457284db0b4244a42b1845303662b34047813904621bc428683d1008e01e4560404786c612dc15a8383254643ec4088575008d05d62ac80198032174a079c3870b5212dc1b1868a8177013c56b861b10ca41e441784b7032e02ec26d85a12252158c2298ac3011e0da43b186f10a1a0f4423f8465053e451205dc4b715a219442ac8ac3017615a425e8f6281773244567806d07a601f46c4404f809e05d431980bb01e652bc5b2855911e903ce0c7828f16ca2cbc951855911d102ee319837b0176063c05581af007a097205dc35d0a320e04302880f102e211c62a8b4713a20cdc00f82b5096e0b5c33d86770dea17442e985770aba201c5c280bb0cd212f41fa80f31eca18dc7ac4175809e18cc35994af05fa430c0ba46c9864a3d22359c04f05fa063c319828f02eb1acc0ba8b288d6716a4354c019117d163e1b1897e85fb0e1c30d8c4310dd013e319804f16f2254c2f78b56809f013c2d4863306f6186c43188b105fa02aca5781af16a200c401f838d0bee2d3c03694bc84bb089c161825c85fb013c319861b10c622c414786a916a10a3e2df88810abe0bf4147858e8d5316a42df838d0bee0f845a7806d07a6362403bc07722221a9e02881c8851f0d1ca598920831f16fc1cd907d21ea05c4147404f8c66186c43290790b7e0dec1b487650cea063c05581af198e00f4018803f04ca098402783470d9e1b440ee932720f9063e30d85a90b7e218c4328867116241e43e0884f071a17dc2738b6d00da1c0c0c78163027243d417e8345265117de2b485f68d1f1944561468b857a43ea328cad1109e214430d464f949a254c51a463386f616842b18453035206ca1eec0a307b917de25e84368bdf2204a5782fd052205cc0f1c2351242078a2c7c1e30469157e44086328a0f12f435943138b561eac18944f58e1e2f6a272c0150012057a022c0310089134e2ac8b8e893b13f43df8c4c8543464c150448386c2141a240c0ab00490fe61b0835d15050fbe8618ae8866305140c541d5916218645d087710dbe18ec335868f110a0a8c0ea831512750ca60fb8fe28207040c16c431ba1862b4a185c7c50fd10bb62bf93b28257534c6044095812e02fc0954047905e11fa008c5b1070a0d8c5fb95c7075619ec33b880f11624bc4992863b0dbe004200ec041002e025400e80470472193c86182ec80231a3c443801085db0d8c4d494c1156108f630c86fd112a08f204ac017003a011c16180410f164f8a023c01700820074023809518121f243e287e710220bb43c284c10d3a45b48b791e70bda0174328915f08050bb617689a915e90bb615a82771d5e2c82008c01110ad0b66008885a85470044410423d80222162081c0110f3d03ce0088718812b007400b804700821e2c04a915f118a03cc57a8b3d16860aec33f8099096a0f4c41b822281e70ad41b189a925462ac45898811102a02fc03690790f6a521a04ac4c10cfa0252023c04700821e2c24188c50f1613041f38b4b16860e1c0b583310cd22cf2061c383056a0e92023c0470f16010426088c50906457c06180f314f22d0c59e837b09ca1eb2079d2a30b1e03ca061ca5f1036030a079c2b50bee02fc5c4806d05b1030e57087ad15b5011e1c0878b00820d8c260867d14f20ad49518bf7102241e40358a79291a07dc7f18db108ea52147ed8e2b0076011a034c38507062af200bc0690206007400b823d058e1e4402082a3016616d426086a118ce1b6c36c807d0cc603cc34280c320b10a8e16383950f22089c26086a10db619749e1423d8082302404b87c320ea0a8ca6a82ed04790c262b7937c85db522c5a5838b184108f660487cd115e1f243f3879106de2af426088c515c205ac56d856f05da2ac4185823c85db19a416686dd061219d419187670df62b22151c7910b720e5c5e68d13250a02cc0ae82a31c11013e027849c854705040a18b60802f005c00e41a38df6550200bc0410982231454d801703460b1c35083bf18ce2a0c0ae8a9500fa051403684b51ae9068e0208a5f29aa2a8c53c939d0fa21f8c0d1827714dd068e53c94d51546010452f939d0fae22e43e89079072216c42608791059a0a8c34387730e1e0bb43348ba50dba1bc40d186752a822a0a176ca5f02ce05e453c8041017e2a5403684b51afe525c72642a398ce2a5425a862e802f2a6c3c88041072e2f3468980171506057453780b3152a051404c84b51c15040e0348103003909ee2638bc684ef0abc11ec221193d068e380870705dd05ae04b84b50ab6068a081c041151a040c5698c090f8641d40b58b35047252ec5be416b95a64e740b58b7c82072a3432b8b7d0082569458591a102062cd2111c06d2a8d040e60487c31162)))) (q (q (ReplayFast.packedGroup 6 0x13406180e881d7158c0748377003216fc061822707360b0c0c7907d233a48ac1ec8d468187158c8458137051e08aca3981e707ae01f4042896e809b0134278848101d20ddc16182a50e1a03ac1b084b717d2025c30d85d10ba61f24572857509da1472026c4f1090203ac1b080e9054a157c0618ac1070e01322afc4810a6f2044295c7c5289d0a96845836106ee1c843bf82a517ce1a5c1a2834706fe1a440f781e70e0e4fd4186808f027214da278d1a109e10a0ea26828289e3191c1c0804d890200641b0804d27a621ba026c361009a13c4408922889e31f1483c905f096e174c2789468809b186c02644818902147e9c6886e8903006424084b70c3617442d5934114c5120600c84b70c36174c2ac8647153d10de925826081d303a4364411582ba05fc74d40e9803203a4295808b80f2158c9a0811526a60fb45008a3f26b210d40458a3687db136c2dd83ed0c36218c43290f10f8a57aa1f6cad70d362ce208ac5632682045411683ed070e147c25e9359086e54544f443ed94160e141f6411580f24d04079811487cf16a4240411587ce04542abc38117a5045653e811514c50f9e1f38a868a5703a420c80792682006411243e787ce2cba112c2250a3e28ac51b89ef0aba12cc606451f87020fb428f855706c214aa2abc9ed06ba14ae2ae8d6e8a3f27c45ec8a2c87db27e45e98a34844b158c1f684b7097216a417c838d0ba2218c43388b10f821dbc387956302c6089225ccb7316ae2a442ae8c0c8833158c1fa84bd0cd207041ec845887db0fb42d48419097212062e8886f10320af4757441986c612dc2d485d112fe219415a87c514ee474c59343ed87020fb425b95c9102e0cb6423855d0ba50be60b28a88839f2b0c3288ad081d310640748569053e1d34399854b00324d042dd85c70b46120425886d10d8a1ae42e9886310ca41d483c851f039e0cb42a491d10b2202e429582f90aad14ae1e2832b16ae303454843c58a562b92196c1630789073e0e1832d039d0f161e286790aaf03cc34743c58abe0f14295c651159912062ab848102ba05fc2598e8e890312e479e441981d21d2439985690032171c14f85bb0b46120420c86d10d8a14ac87a81c90a920cec1a380dd01ae138c13185f904bd14ae0cc85bb0a5611a4245823520fa0cec1a38d2904c510662ab84b31eb23d9420c840b07c23d3220ccf591eca102c20c8f4d006a36322abc15d0ec21a02240c1990b7614cc2948481039103a62dd801901d20fd425e866928b2116401a81c10a6b14d4283d25321ae1a0c28345358d7601d49e380590951141e8f282611f2a14d20e0c4bd07ea16ec283823501ae4d82076c55915b103a600c855703820574748871f021e1b443658f2b1ee21db47ad83ff0922397407680e91a3638723b6c40b083220720e0c0190aae4d04273855d11a207040ae855d0ec3043c25b8e8e8e3f05747488f630972043a381c03523f51a064f88a412a2e28b2212c681084a102c5f144259eba10946c546819e963d4420c8d888c7f066ca0746378422366a2afcae520ba2de21f6cb7316820f9c54c404d953e2de41f38b46805b14641f583ed0c7e0134016455782ba34ac0bf8e908a6b486c253417f82fe27cc0a08a2e88870fd49d794570886118222bc6d10d9610fa226c28d0c3e367a21ec26304c200f449043dd8bae06ba17ac37b036500669a0801883c747dc2a4402d805a14d475c408d873e1a04341843d089a1abc95e40479242098a00cc047011a006451f8a4706c612cc2ae8d690ba5006600c808d008e078c1ee82f510ba05d42ae8a0285eb0d8c2d4943905ea17442598a41109e28b217ac38705e90f76319804703c6023419641e38b5200640468047146e12cc2e8886520f2073c0f181751401078e02380190b52023451b84b30ba2219483c8633039d0066046804712ca078c51f8a4d148e155c259801883c7011c0468965065a078c04689650dc6011c51c8a01146e0e4c2ab84b30f9e2fbc17ec16301720bf20f1c08d12ca011c0f1832d9a5621720f1c08d12ca1b8c0238a39146e0f4c2ab8f4f008e02344b286e3146e28e425985570e06172c3878687065a14cc2af81e302a218da196c8810b7e422c1bd828f05fa0ff406b829101ba15241dd80ab297d0236023808d065a28fc1b183dd045a282c1fdc38527310cb604689651a5e16842b4804706f61c7c8a081b308ae0fec2d4896509b616ec0ba8a0113fe0e1c196471f811a0f762b48086811b15a402383dd2c8e02ec0468e690e3e1c3c91683870b520d8c617471f870e0d8ca238d0a81771564526408d811a15a405d804707ba1c7cb23408d808e0f74b23855f011a1c7e1c385a906c61c3c38cd4470edd193e45d88190e350f76023864f045a173c431886510de41d483c881907ba199e2a88a0a87bb19a41ee8667039d0f762b487030e1e0f740b18679176628021eec5450dee0fec1ee84528c9f15a402387190e3e28fc327908b011a2ecc1c08723102e007c91188470de219d42e984b1051e51b48ab81e28e3f1c6402385a90e06173c387886510de41e440c808d039e1c6e1c395c88ccf0e1c7578363073a0aa4258813e839f28e44278a2a811b15a404685d706f6199cab681b6811b1c9c2df837b039e15149ae86f7068e0fec1e881b7011a0eea38cc0470abe070c2b487030e1e) (q (ReplayFast.packedGroup 6 0xa94045801b0ad2035ea2c84bd09e252542b4949128d5006e14f808b0b761404098934101ae4eac00d960329e2525c1d084210a8a16042c8859509b61bb443a837d06b20a5c14a84570949035e36a808b026216ec28080dd01ae12c436581c321ea182c2a2864f0abe08142a585f105360da48b541c38262035c245819926820a7c0e1954d0449070e0988171038a1b5404580d70d9612c406e8199053e14040e1854b0e9a193c86785fd0be217ec170934906b20d6c14dc3df0ba621bc40c851b101a1b820e1c6d5011604c406b86cb01ba16ec192864f182a433c2f882f881af04c406e86d50116070c14d80d70c16151430441c38daa022c2dd8501094a15cc0e187490ac61b5cb1b86088387022c2dd84a50ae6164482c85ed0daa1404aaa91ad0d4e38c40f7873108b64dc436b40d782621b5414d80d70e9a158c30440d78262140414b86d501161a4c14d8171038a037406b819926820a7c2dd955505c20d641be800f0af904c604586d50b76140438f9341026212c435c84af1ace11a42108163128645e4058888b0bba56fc505858f140104c60458e5926821c7c36a85bb095247dc343842102c6250c09881c30ac61c341a8870f140645d4523471f81161b5490281731cb251fc32744f18ad219a427894588dc32db43288b4e8a8b1cd43a685448ae71cd43a691ac811715cc248808a8c13140422d457d8afa34ac0e186e11e5609cc78b457d896e15f47b1457387ea42fc36a808b0d961c7c04583f50d964d0424786d50a021cd43a6870d096242fc30486e10afa5092045c3f5217e1b542809341064a116c2b9808a88b7116c38fc07d087d1c362c3808a8e170d8c63c457d89ce0e041b183a9102e211c2e885a90af9116e3a587492b2e01f49358ff1096e34ac22d41c39a561b845df81c281170894045400f826e003a36ac50105a515f64d481f28a030064280857d251d1a9e2dd851da17e1a9c28545018afa0064166947f0a3a01fa1aac541026e16ec2b184db032e1684697869b06921434288835523f621e430f85010c2a122436a451d8a821472382c55d148d0c2e83c830a8dfb422ca3f828f0cba39da320d3270c811bae34394448c9f193c02446e19446194450e40df8b7604dc06f43f787ee3c02364c03521ad197e03e804886174afc18546418cbe190206fd3e501bd1a9e85f91cc8d371d7c9d0468f851a351c12f468197ae39f21fbc3f70d0118c61cb86308d033f1c105900e8ccb014ca36464f9cf6444a320d47d0e5d18e68a083d08c6f014c02b92ba8c6316ec87a817105210c061808fa31f92082c80a461589b61b6c30a864d1c611866a7e82628c2b1b74025831106921d422fcd00d1ffe108c6dc445b88b63f421f6c59507d917268178dd104223f5a2c9c9130c6e3e022bec78d003105f60be8d8689271654249412f833604ba187c705061d157e85f913f0a89150e39c86dc8a8316ec2b48669097a0fd436d86dd2aaa1a6412845358d7e43b228ec07d0219141e29991de89d3006cb01815e8927164c376835888431524399854087db1384376942d03dd0f6e0f286eb28590be6a32875485431bb429f854307fe4332127c4bd122103ae21684211ba903a62ae87ce809b1a64177828f07b61b8a016c7c1228d006600c804d01d228042d5802d268228fc9ac8a37096617444318563086903a6075802c80330064016804d01d24d042b1807907d903a61508c3301d200b402680192116158c09b818f1ef60a3c33183d700fa3e0444d82f8815f093c057402d81d2124c01682a1009a591c7bd449381d200b4150804d1ef6139c25e849285f30be45b942a181d20a8409b857c890322fc85b8cee8543006407482a10ad219a42dd8085097a0fd428e8459006a14d2150c2a501d10a4e22c803508c102be161822708be467436a80af054101361498481009a13a407444ed8db61b6432e825089d3422c3d4824f058601e4016822b1ef6197436d84bd1a550a4e24080e900321ea4845824f0586089c2e385bb00f2021411585a328f600b439183fd053e46b4257863f052512060748481005b422c2b185690dc60a3c318865d07fa0a947ab8f811ec21854205865b230e00b20f3c1e70cca1c2a240c04d01d20b8c2768507191e157c27487091f224d04116848106220e047c486530c323c842e484050cd23e0431c922110fe224c37e83630dc20ea44078817107a211c23685d08b931204329908b00fa17e40c744818e12422c240455f8a0e3dec0268d2b0abe19a449387508abf1c3c39085c88a0f03a428387230abe15f68458085031e0a3c1eb807c8abf141c39a872301d2422c00c808504560a3ca3a91232841141e074850709b645cc152450789da03a400c82a50cd216ec1fa84bd235a257422c84a52c061aec28344ed81d2013428c84ed0e1e1c842af8f7b0b921c247c894731e42193c20286691f0218e4910887d222a19042be464f8e4651cc03e908b045617e60f3896e8b9302ec3278ba08abf03a404285bf0abe05cc35344ed809a03a427685c912d23dec1c086690ea21c2405d85a90c9e17da2e4c4ed01d219a428e455f86ee01d4a528e7b0062172228ec3f5010a13c625e91e1038113b6074908b009a0a947bd8d2b0e1212063a88663031d0a9603e80848187136c29f80612309013602680790185063e09b822a8187) (ReplayFast.packedGroup 6 0x91e1958cbd048d07f62b483f528b20244334828f03fa16a42fb88b91176211c40c88bf05c22aea0fecac114162b941e180730ab22ad486781fc857717dc30b88b9017256c2147c383070e0e14560424986be31e211bc383070e28a2118d29104c106961b181a51a11079e015881081af035c00c81e7096212cc5678b31071e4d045b9822520f200ac8808a89160e05d427386e10dc62fbc17e8246844b16ac45a87d110ca342c992867905f6173c387868702c602e427740d78032079c25b84b3146e035c5b990af096612dc51b80d1044a2a2404f80a50dc1089625984b7146e035c5b985a901a212c4ad2802b160e22d443282cf0ee222fc343813f16d907f6167830083cf006425b856901220fd4a2c8019096219a422c86c90be2183c92981e7019215a404883f528b219a411281fd0ab2591c5bc8073181e433c085911283fb15a41fa84050a3207f2112c56901224d4c55b8ad715a20e4445f90e90bed07f67ad95f11ee21e541f540c98b760fd42b495550e4218f49f491ad12ba138c9d7844300b21a8c3308293004a032403a41e78032078e25881c38ad20fd433494590122026c27884590526217c36486252a35051e0a084dc820716ec0f140a797de1fbc05c86ea813716fc1fa85690cd2129c32a946c8123136c2dd83f5097a19a48b9955508b20f5c0f282ef20b1006e8cd8b0e8033006c9a080190122026c1ce8ac0813716ac2e8886f1032589a048c0192682006c9a98cdd156d02166058cb50136024433b867b020500661128147044a4d0400d81fd07060f0c55a8019059e02140cb80a906f6029c1e28acd09b6158c2d08605066e06dc40b867502720534423826304c208c421e85d1068e1bc42d2850d018618b41ed40a792ca2b942ac824905c102161e18ab500320b3c1c18a6317a612b45668ae52116158c38481c30b4a131409b818f1ede09440f380a70109089600d934126a617444319075220a08941c885990e1e43b4343801b26824d4c2e88863116221943e285f7159e157411b81cf0b0e022a11bc01b26824d4c1e78aab00321314167908b09da08dc2c386e30df908de1bb8a591ec61d34185422580364d049a985d110c641d48828ad683fb16ac0e1c5d102a321bc40c82e081cf12fca22408b94b2474c561408782e205cc1f8404f941a0d44514401b8036021c280808b009e2ecc408881720f2211caab85d10b5219fc50d401b810e006c4b440878116021cac7838101ce57041ce8af881cf022c043958f01ce05445d98c3714f9054604582cf098a03441c08bf3054d039e06885bf06f602a40e181af176631246118235007a20441a3826520f208da043c08b010e563c26280e7013e0c9479e40e781a20d8c26283f302a212b40738c2d163a136c2b186a7065105461e18a7281cf12b46168b1d1766106440b832d162d035e1cf80d101ad021e045838301a216fcac78363098a0b3c1f9808709b6565409b85630d4e119420c813f0d261abc1a480a7010a0ea440b88470ba615745af8bd31531021e16783a9102e211c2e9854b0d16021c2a040858ac6021431b807a814f029c0738260827f158c09b84db2616479c23383490a1a4f3c92f926f0dad013626280d121160134254944507fa10ca026d08b059e131434c804d05de0a3c128866307c21b742b4808681cf0a340fe408b8116039c2808a1f15de08941e791010cfe15d493b40e781a2563c59c85a90b9617441e7868710ca2bbc3e2907901ce29d4aca809f1666194459240e7895a2ccc65c84c523cd035e34e84c506421802045c08b0a02039c06b85a9079e022c280804f1421022e068958f027e131415d809f1892308c0528e5b06fe05cc0a8808b21da09f478a42bb8576115c2d4839121da1744343886523ce1f1483c8cb908b5115e58795a515210aee22b85a90ba221943e282bb08b70f3c534413f81a2131416784f9059e1314ac780d1027e136c2b186a708ca106422d85a9072243b42e8868710ca479c34087c520f2157465c8a8888cb3a047f182712025116e2b181370b7e106425c908b010a0a3c31b880a827f0b3c262958f01a2115c1c890ed0b321a1c38784a9288a3a241fe90bf09ce14d434087490e7e04fc36b836906de09449ec8a7e88af2a442568b7888671b8c14740d781ae28fa1f9d18d12fe1a1c1398275095242fc735435ba336474c57d43518b520f3a17cc37706150b8615883ac85770dbc8cd94cd16110a962658bc6854708d487a429b819203341dd41c1842e23c2073c9692b1e006a052c5a10b7e039c0528bb4813f16fc44081c1014a027c48e823503910a5637d82d7028a15ea0e0c5bf110202f44928235123a070a0a8cb7912a62d5a05ec37902a206ba043c3f5098a03440e08e590525013e28095972682021c28080d70b520f3c9a085bb0a3225545778b0f071216a430d859921da218c43288690e1e18ec38886870d1222c441787b5105617dc583806d0aba088c3dc8097017202f4534858716120f4c027843307d20fcc257882508ca0a8c308847c810f4d04280808705760ad40798af8810f163c1c0943513524d042808a73075a270c40b8ab5108e174c2a5855d03e6021c58b422581322bba102c1311c65070e83e83470aee2ed2098d08b0e0e07ba06bcb3926562c3a045d0bf219e1a64254401b803615a41fa80d68037))) (q (ReplayFast.packedGroup 6 0x14220d2c11501ce1404059801910ca0bcc3e282a52b561e3410a411581ce00642d5825d0b9e22fc2e884b7022a0d4c0d2807913e50d4e00c80792c8d04561df878d00f204521a8c6a105430b2406982a08627131436d42f3a67e219443787c520f220641a888d922022952152caab2b4a2962073c0e70031006e00d8a9081cf0b2406986a1098a048408f80e7269a00bc03d40e781a6039a150c4c525ed09161b785048467474c8cd8b04844b059c1c5814683e7047c090802f0169070e1c481f72b11063e16881bc82cb131417786d881d3240c1a392ab012503761b6867f233602743e187c92482201c3f3824481770aacaaf40a7896603a2049c375015217fcac58de6809f12f40e140278722569c3f780b90d0e523c35f4019804e024c02784b7096612c400c80dd14424404a6a9079145208940e189fc804f024c119804f096612c400c82d10176009ca6a8b410f1a029a013c01905a2024c119804f096612c4623878d014e4a9401340bb80320b440498233009e12cc25880bb29aa311c3c680a715be03b688088a320ea24f205dc0190126013c25984b10722311c01340a787ea15a433482a500965672013c5a92b4a0db4880867f114641e401388b1044a1dbc2fb870f14b6161c0764093809e12dc25984b10032024c2808a0d1426535450d83910122070c50a89fb0ab2029a049c0dd009e12cc00c82d10126535457c8b410f1a1502049c01905a2037402784b3188e1e340498aa70a822ae2049c019009e0374168878d188e12cc258839301260dd448192ab068e523405d83af0cd22bc206ec04f00321e34258948d0d5502ee05485ff04c653dc09140938b520064168804f096612c404980bb01ba2954556802b116a17da06ec54b0b761e342a080ed0c2a198c0c7908b0e3a1bfc15084fe817712cc2588225005602ec5358559012229b205dc54b0b761e342a081670ab2510c8ba8a930d0e1c3c8c280c309da4334a7c40938b521e3416884b30b9e1fbc43188650d0e41d4015888f2916296a027c3d70a02006405d804f18f603741f5809315f1037600c83d70a0202ec027861b10ca41e488085bb0c36218c2d4878d01ba0c0c553818112023dbc5798aed097a0d543d2404fa9aa013a06ec16514c902ee1eb8501003231ec06e80bb05e60c4c048932b03e50c4e9958dfe85e70f5c00c8c7b01ba02ec189878d0a0216a41c8861b10c6219445887c50bee0bcc21983972a860d4c7b786cf06ae19042c94433a6565882179cc09265615745354215883238920eed14b035d02ee0ee8705012202ea0eec5010b520e442e88863116217dc1e795dc81bb00643c68c7b07ae14042e988650f8a10ec1cb85bf042a10cc179837529b6550c06e89011ede1b3c32094ad03b90bce99582f288670e5c2e988650f8a218c458878d0a0216a41c885f708660dd4aa189011ede0d5c367864103bb55fc0ee44338f1a4cac21985631ef510ce1cb850108660c8c320807d02ca29ac0368c048867302453687a514cd08562e9886520f2218c458878d18f614048f585a90722055c2fb870f08660dd4aa1835312023dec7b783570e9e55fc10a44338a0231ec2e9886520f247ac2d4933b0866110c19187092a71110e50a84ad13d510ee2e9886520f21f1443188b100321e3463d83d70a0210ec18983f30b520e440ab85f70e1e4cac5568c0914aa161c55787a507a62aa419186291ead10ee1eb8501003231ec2e9886520f2218c83a822d220a5712219c9eb181a283a20cc0992c490fce8808ab487d7440457c43db86e20c2e191830a87af00643c68bd0878b1a0c9cd43afaafe444a194c32911c239c41398e6a86ab15742ac8b3a86a32ad48cd8a62865b31044fc809d14350cae2a88ac0865340447f082711cfd003e0cb85a106420bf434d817308d2003a04dc4bd01350c862b1847e8337066caa440ef8b2203ba048c56301210c261bd863885fb065caa642bb8f160c22149c54f0d69035e1c680d6850b140400e42478876151a118c77f0d2d07f61b886f8820b014408241e3873e0a120bac361126904fe1c28c2e81df160c3ae40d782da3172064c59d173901362da8c948033006425b84b301ae032402680ef027e078c0fe8231157205d40d28a768463158c1188435101e0b82118c56309b612cc1e18aad059e091c52d85870b420d5405483110e5608c2123c02b10220b820fec56309660ebc66c870f10c621942c384350056296a0f1c01901ae0324026813f0b5212cc25b80ef03c61aa459d41e3896612c40f1855901da08941b183c3172a00aca42955716222a4c33a8475059e02a4130828d056238ba0f1c15119b104fe9a0828f09662b7c2d58363273101360648019096e12cc06b93a503fa03bc1c3804c81df140451083c3142501369d281fd096612c4068804d027e03bc05283c32b4a29da077c4b31766203c40888b100562e840778a6a827f03442d482cf027e0d8c343942a809b16a402681e32b822bc20f1c36318f215641e18b10809b03442d4804d1766203c40b88b1108e1dc445f868703c6479c8ac41fd896e12cc2588f2516820f0c0688b17059e2ecc408802b09f22a620f1cb5917a62a4a064c019096e035c25883f50ad2078c064828f0cd2024422c829321ae18b42f8862503fa16ac12382bb0ab212dc05d8b47078606940f984512795) (q (ReplayFast.packedGroup 6 0x77c158945c81b7036c2d385530702173c43788190c0a31e41b08a8681b70e0406d40f382a2173a06dcb6917a62a8a011c00701e6001c06d81150046001c00c804102aa0de41c385a91766203c408881720ea22c483c88470ee2174445f86870962440458c910502222ac20aac201070e16a440788b10ee21a1c40887c5031a0a840aa4201845e0d7c100422f8c9229ba0ead10115e906362d482e11022205c42385d100560f0c53741158046001c1c385a90032045409dc5530e1504561c385a90082045438d880f1022205c45888470ee2174445f8687027602a40fc82a1168504ee16783870b5222c43b8868720f20d8c9119469005607540148a78822b0b3c1c385a905c2203c4088817116241e4423877119b2174445f86870aba12c408a80a903f22e041b1825d0ec904562ae8387056212c40158bf704ba2a52011c00706c6001c011801901ca00742a98d6e8223034490291412831008e00380190046036e2a9885c804701041ce84b30962008c1c380db16b60d8c6b7855916c201ccae08b0080e71684054837b059e01ca06dc39d0966008c1c385a906ba1bd4a158c79101e2044343854b116241e45d081110e1e0d741d1876322021bc4589866901b504461c380a9059e0d742588337290a19d423a86d70db209843a592271c69008e1fc8023096612c41c385a9022a2f4c08882cf066e19fc537411587f2008c1c383c7150504461c38bd328562a54343825d066d008e1fc85a9125617448c6886510de18ec3e2907910321bd4541898d20be53340d38cb523e204ec23986770cf61b7c16c40078032008c088801d0aa64d8c003818d147d04460118007003200742a985a7031a044400c801d0aa6169c08a85ce82230064088822f003906360c685ce82230064088801d0aa620fc33341118032044425b8233065a09145518a730b4e0f3a122c01d09e62fea119c111050a08be2a984b70b4e17340c6c8670f8201ac0b6818c822300644fc804117f621943e2919b143627e45fd88650f8a474c51a85530cce0e5c08841cf8552090a0c1c7150a4d055e0fb8796800f008c003415595ea466c53c40078032001c00e41279b262b4a049c1c9173e0462013c6990db5008e00c8027004602149b180930aa6173c4318865116241e40aa85d90afe45640934155810a049c04285310cea1d941938c250a99024e04293630636021404982a51615024e164855102ce17742588156810b0b240aa4023804e006404993630046154c2e7886310ca22c483c8085024f338cb114085a6c6154c2e788670f820dec05481af027205b40c54023810a4d8c2e38b7d166a0e440c18b0b0046152c2ae83c916de132c88088a311621dc42e180d118461a1c9c8812680474d8c011418396fa2cd41c8837b015256548ac81af27462dd42bf85830fde19443438b530296131461193f9094902169b1830b0306154c04285cf10ca41e40e791011555073e26282cf01520decaca811f035e0a6c0e7418395a62cd40c18b0b044244041b683151145008e01185ce83071314167855102af02a41bd85c70aba0f245b785a100e734bc0db814d00e608bc49092dc80e70334039811c81270064168878d2a8605e475c816d0f1a0b4485e954306fe01fc049815706ad024e168878d255642f41a3809306ea550c2ae81851d7a366c3349379075d055e7bd87ef0e9e1a1c189402786a2009a044d10114d1019ead28b0a804f00640338027188e2a445468a750aa61c540ab4027804e2a44546808514b1009e04480270aa6173c43188b119c60c0a042c3931849009e3c682d114be2a8c53c84c5004e157454a888f0d0e059ca2140678032060c0c8824504a2169c5fd855310c6219443387fd0f8a41e43e08233167226bc0b6836f1816339c3b2813b08e620f40fb84d5031a0c7c0338717010908ce3c68bcd069e08ca128cb7d06a61e341a74245800e16a400c8183188e0e3459a84812b4a09145ba8b0b11620b3c3b787710b860344262870f0d0e12ac8f384a91d12119c85f832909662dbc33490e70ada1b5c12883490e7a144416f93d907b20562195c4d306ad0c2e56b8b3905e62df20c1c08903060c2c5fd855310ca0cac3e2907905e6474c1f98ad7159a0b3c1ed430b81120d5457441838306001e0038bfa835b0d1467c418383062b4ca5d824483070b443c683d70aba060c2e8830b157a2b6c1228389035a223a185c02b0c39060e43287c523a6466c18588650f8a218c83a81830cf10f5e16885cf10ca1f148e9919b07ae0c2e1858ab087af14842e7430b86e60c2c56443578aa22ba21aad10520ea09121a9d5a516410c0e53e8a6305e70e3c61242d985b213649b4425d8cea220a120c06b031908b60f083c0842b14f4299875081cf0b1c0de40198032430c0734137826e0d220d2c2b90481039e073933f0031045690a886481cf039c00c81a5022a085425b822d00f222fc5024115834a045407385010032219443490790f6a0974179910110ca41e41f984b707ce2aaa179c3bf0f1a12dc1f9924d071a2aa42cc865106d21c3c557876309b616842b186f10ea241ec28686690cc6054c1f1425d90ca41e4ae241a581ce140400c85ab04ba22fc2e884b701da0692152d1010606228a0d2c079142904560738501003204540d28215096e27a4ad289fa842b174c2e8855900f2) (ReplayFast.packedGroup 6 0x59c16d81bb04e209b498840b783321d6c1cf80b71876227c199918a82df0bcc7d0865923f249a421f416185ae07dca65816f254102b605682c905a20b3c0b082a9064a07c45818b0d15ee2c8c1b482e10706203c3db8b1b098a034457b87fd07060aa4a4681f705ae0a6c13c83191fae2c7c38781630d76158c29141f185920b44167832905520b3c16882c903e205841b292ff05c107ae33f8330815b07ac36186cd0d9e0cdc8189029015a11d433486632356408a0f5c1eb059e47e419b82c905a20584154832903e256441b183a7101e22c40ff8efa83d70cdc16482d1059e0584154832903e256441b183a7101e22c40ff81eb0da217249348fb083d70cdc1548161059e0b24168832903e256441b183a7101e22c40ff82a103d649b418f43499b8e372c20e8dc2863f45e422a41ff83c207fc5918d0b0e1e0d22150c2c91b3e42fc0728fb1063e1b1c6b581070542389a0f8cb0d03c207c4586432b81d60caa1a4d59115661edc5e98bcf163629c42c38b1e866f0b441924333852e55ba0b0d58f05a20582075c33301d6049a199c41b084e10a46ec4331a05a37341088fd4865b37acafa84151bbd0cae6568de883ff0784559416186561b340ff866302c245b2195c4c503fe1a743bf86d2863f0c7c78041f1966e08840f8432996062cb41e18b54864f2acc0f08aca83ff0c9416788c70d620b2436186c72626242c0ff817928be3b2c75d820b1dd50c7e7d688391f51075e75081d71d0a06146b9431b8c9607ba0acc00902b104ee609813a85830b5c160431585ae1dcc89d92b2811716b404540838b5a035c38a816d01050c4e0b38088804f1314013430b9a1622dc4008872860707dc5a642f39fea49ac7d042e1874e22941c38b4c85b316c4a8742c1a122033a152c1671b410a8e262825a85433c0423c8fae853b0334012429b870e420a08cc217023108a611492dc85132c3404e8a8e850b125c8db4267898604463c7811084c71e2c13142658f1619f2131c56725d509762f48c2301a230f48f38f9d23bd092633f824922010946a55910084931a5445542458f1a180a120c07d297107062628c2301a205c40b981c0847f05e477242338b7e0a8a117c171038105860b08266840716e49434201930a203c0ee41f98cc61a0c36e41dd870610e20a4c6fb0291075617784ec831b159c96b41879826439436e418387e206d20aac2b1282d00ae015948d051100a604f802882a30d847978f29075611e440887c52ca9052e26180d1023d04ee9298264824f40f482984231bd504568f4879d186904462b385ea81e705e44f340ed856253cc46a40e999c605b40c140dba706090205ec0bd0f85033e1ae83a4817b212c09e40a785ae00b2049c2ab29d9022e0b687150279022611082d706ca078401682ab047e1ffa041d0b5027901ce37d934480530dec05482cf017a06bc8ac814b0afe2474049401f82f23aca00cc2cd01d1001e00c8007003e00a49d2928b1766203c408881720ea41e44238bfb03aa0f0c6558ab080cf0dec054808a80530064003801f022a0074011c4c503a100861bd8072803f007c00384b70efe03947b79415097a01f45ef806d1b35007e00f8007003200840538021003e006404185a70aa6173c432907901110086014801f000e006403380210046029e05385a70aa6173c43290792b1e11ba053d58f0081022688085511555008e04485a70aa6173c43187fd003e019c01080070efe4a2ca0a916d00460dfc3878c5a8113007c03380210032020e56980ed161500860038835000e17041ba83990f06020c331957f00aa0082033c01f0032029c03385a70aa6173c43287c520f20d6c044406780ce2a32053d4d5000d022e8c5889f198a080c0d7402d8712177a00fc01f0052001c9d28007003205e4016816d0efe3ae2016c333024d00a60fe8006803f001c00c80cf003e0dec01485a70aa6173c43387c1005a28ac0b685510662280451c8073873e1714204402d805a4b8401180a90b4e154c2e7886520f20dec16783690eca1dfc33a8263068e5052014c01f008200b4569838b005100b6054837b2316565466281dc8053171c56981270aa2059c05384b1079201cc5b7401f81b6007c01685a70aa60b042e788650f8a1544045869f0051036e00e89ef121a28aa016c01f274a00b200fc01f0f8641d449e93a515a5033e4a08006805b169c2a985cf10ca1f14045802305e6474c53a402395860bcc592401f951a474c5a94007800e007c00c80ce803f007c0118007003200b408a8b2106be036c1c083a9101e41d465583ee805b03cc1c0802d02220072016c02d022b169c2a987bc805b02a40fc837b171e0cac2ac94af035e2ecc09c814b102600b449240f3870203cc088c5a7027503ce0208b692b2a0cbc5c740db87862d2a00fc0070032007c067c0e5096e007428f8c60803f008c0038019003e033c5518a730b4e154c1c08248819f0d840678d6917f5033e1c082591641007e00f85a70aa6173c431886f20ea1ff440c8bc101b603cc4fc8a6314fa089c1cd80cf05820e040b6829d101a07d498b40f386c20e0463c40db8b4e154c079401f81b60ddc0208aa307020d8440682a71022023c83c8765003e19d46638b4a803f0d8440688110f8a417c09c8817108e20543ef9079003e00ac3b286f10ba619d40c382cf2536))))) (q (q (q (ReplayFast.packedGroup 6 0x65e0cb8a73054206f445b424b8f1e2f320cbc18f032e29520dfc5b1072652640df418f8a0a1e2c0c7824b13d5063e0c78a690a0a0a545378bc120ea203c44c85b50b064be423e8a64852b0634282418f8a0a13240c7424b8a0a13043c5915f14d612d47b741978cae14120c7ca6d0a0a1e440c78a55179a457c5338a6b188e13044f584b500de057403e81451ae9063e5368197031e29920cbc1970a0a1e448af916f265a13042da85830ace29bc0b4824b273a06744f580b905a212ac25389230241092e3e981bd8f4e022a0cbd4d514e5063e536818f14de141411c8a73077e020c533418f831e1304282418f82221412099c2c7026506061b587f9048504ce1688133000a16642d482cd0b4e0dd40358043045255fc0f08d81025e482c0b38ea8826716a416685a7008608a40f084ef05524d543e487e726bd039e7468d87011351d4a71405f80be1e1c1ba80050a6a148c4a9857d0b42059c63d8179128214441f781e11d8d017e29189530afa132c29180050a6a0764185870f0b0e0072002c401072e00142df90f502c6017c41f818f0a2219fc07389010b520224291412d85ae1bec94e405f800a2bfc02f812f0c61017e09680050b7e06041cb840106ea04cc0de819700be0eda0f5c9530451017e16386cd0d8e169c02f81ea832f03941d887f30aea169c04c867f032e24041144197828a1052099c005072e16fc87a817129660dd42eb81af0266550c44b86c5087904ce09680050b7e060420082bf0aea254c2f78228825f00c40178de6825b0dd400280e504d216fc1cb94b328fe52b403581f71b0500166239567272204b412583750b8632dc00281ae825b0e5c1ba812d198a02ac1f190f4825b311c8618401025e017cab39391025a50042d4412d86ea04cc09680050bee0f8a099c1331bcd04be1cb90b106ea0e5c0cb80a3188e0074861840123c6111c02c813307a20c242d4812f0afa0e2410f854f052a0c8c291424b988e0e5c1ba8cc51f7a0bb487a4197836a065c2bf94b283b3148c24f84ca832f06bc0da90db03b100161cb94db000a43d2099c0a3072e02ac119921d11f615fca59817b025e092caa182db01ca1d2c86c9475009104be1cb8375032e04bca6d90f5026600141ac8585243904be1cb83750afe1634097921c8bef0e5ca5a83d08beb545c2bb45f185ae050417445df807e435a2eec1f709b1174e28d89b709a9113e26292e287cb113c01a83e4850b167414241898b5e05a40c445d1868e53fc2354007800e4fb22e7c0072a310c0e0038302815b001c0564289800e0a2224ac0070929173600388388b97001ca2f45c9800e56422e3c007298d170600394de8b57001c47245a9800e289a2d3c00715ed16660038abe8b2b001c51e44bb800e12ea2c9c0071719163e0038b828afb001c525457b800e2b8a2bbc00716ed15d60038b448ae7001c5c8455f800e2c7a2aec007170d15660038ae68aa7001c5504551800e2dea2a6c00715b9151e0038a608a87001c565453d800e2b5229ac007141114c60038b708a4f001c5814523800e28ca290c00716c5147e0038b668a37001c5aa4517800e2daa288c007143114360038ab28a13001c5864507800e2c6a282c00714e114060038a8e89fb001c55244fb800e2a5a27cc007150913ce0038a9c89e3001c4fb44ef800e29ea273c007169113660038b3689ab001c5bf44d3800e2baa265c00714a512fe0038b4c8973001c59144b7800e2e2a259c007148912b60038b5c894b001c59f4497800e2c5209bc13720f5122e1c382a6890316cc61180d10a0e17a223fc78b04b911f61b182b12a0111ce1b091c5299d11beac98c0888db001ca988a8488d70cec9124465856a4b6a22dcba71e75061679f8d87030a3ab222bc0070e2a2c7a195cfc50a2e3fba09bc69b026d072e0038b6b109e2e42093c00716061edc58d40eb865603ac0e58127083e41020e5c42b039503d66d98ff101ea38b2228c007161a07845aa443b8876001c9df4327800e0c9a221c0072ab110ee0038a3d14320ab45134439800e2dc452282b5167d004600380bf12e600445a64343800e1f5c45c92cd19c6294a021c007008509260038a3d049228620d1c6fb0686215441e8845114613ec23a81a286871bec236846b0686068a219c2b507064e548404415800e289c57b82b90fc910261ce801c87f30bf400e43f390321fec97d80ce87e301e400e43efa2c649b40db40db8c1a1f1a016c0db00590fae8b1926d03610f9e1a294f885d70d941754161871e05820a4c4d102910bae37d82ea87c715fc0da43db8efe07e414543d9871a0e2459c429d81420a7209dd255027503a62d680e885e70e2417940eb8a9603aa12dc4c304b500663c6801885b316ac16c4229800e2cb2050c0a104510a561b4829487af0b148cc43cfa68200721e4d439109d0f1e37d884f223613f21ddca8b0767466c58443afab4a2aba06ec221032203721cecce320d62eca1afcc2d14b908467e68dbf042240621adc1791d710d5e1b58e7311190a5e14b89d6822b47a408a879d11221a321aac74d11990d4e39a8542866f104c826433384323d02198c0332bdd0ca61dd81ae863f17d42f8872885e7088415590ac85c31fc40e14231a1161dfc390823112161a4409881ef0cc61d4216dc39707650a866718a7283ff1c544d141f18326) (ReplayFast.packedGroup 6 0x7ac0378215096a37a210ac0fd000a054c01881dd007e002c0f580eb01ca046401b81f301c2073c10a841b0bf2357c361821788f637b210ac153007e00c46c441f3864a38e471b841b0852370a0f5c5bf092241f20eec5bf03ba41f2062c325018907a626c8577013614220eec56902a600fc018814d027203f4002800b023216fc07090f50a6606a403684250e9e361a0d4c0e5095a14c42c7843907020d7437d82c082e712b4298858f18b212da0a9c119029a54f4119414d81fa158c2df8153029a0a442d081a9176903f607e8173010e077407e84f309b6002c07285bf04d24cac0c78563009e0b3428e824109f505ce86184ee81fb002c043839702e603f40a084eb2b4a19d40b991d305ae0da40a092d303be1f0c0c8808729aa013c092c4b7092e0e3409240fd812e474c3e487b5096a01b407e938f050d07764a9817283ab07ac2ba417382e6046427c800b2b4a149c8d082b3045105ce08c84f900160dbc0728be9012e1f243da804f04461252043c00b0232430c04384f90452146c08e836f070650ca043c08723a61f243da855702e6021c8e987c30ffa06441b490c3023216fc26c93a509aa0f6409882e505ae136c2b1826f04d609b413c851d1ca63c7418c870f0942590a0b9c00b012e4e5c111804f0a61021e8618119010d047611482b50a3503760a185208143025c04c818e810f13bc192947f2801002e06e8c4700160d8c0688119015a13141c0808702e613e440695c1054e018c4088527011e19d423680a1023a11ac019872e82e70374623800b01a204641c08bd3015a131404390c31846047c277817102e6085c1e180b6810f03446118087023d037606e85950232148c9d284cb12a60a7c5ec857d001e13c206ec00509e204642918c7b09960e3486185a901ba09142884125900e0dcc166941282334e94092811903aa049462380e500160e0404f835109de09642d341d5824a311c072800b06c603441c081dd101e1ff43f5826928fe07dc15885bf1892308c1a2833b02c6422c2628319066a0a0434384ab05ee11a43318707046a0cc40f48c6e824b240486180430b2a16a4265823703e6085427881d5028615f42b187090a26018c1e188d90cea1444408804f06ee455c4c18124842b07cc2d483790bde06bc047824883e704e42ca81d503e613c2081c3ff020507ce09c89650afa2ecc40987c1009e246c25941d58b2a2f7426541cf8b8e165415885a88263146c2fa8500814b07dc114409b813219fc2428276802707e40ea400b8b2a0344005809f014a0d52005c59501a213149d284d50b7e14041b7809b218614c426c822f0d0e1a4c34c81f30a12088400990cf0392002c15480ad0d761adc44e81310fb608540fb8071043a3f7473685cd1fc5002e06884c5039e002c86184d903e6004c04d807b0545073e06890c309b207cc26281ce8027004c0e741f3845e1a4c26280d10b7e0b3c0f983ff02e6040c8fb842103f207920f9c0d1098a07ca117c0d121861364262930b269a11a40e781f38b7e08bc0e441cf8a020dbc28482890442440433f88ab03e61f9c0e743558a36254c2bb425184a2135208cc0a101a20b3c6248c23068e05c40b9823528f6046201ec03d05cd0cde5b68b3115122b3c0a1838f02d72dbc54485af02d50cb618784111be50c3e185830d084e103c6f1430d885610a419b430b865a57d4216841720910bb617686b3103e23fa184d253061a18942ef42ed8d660bb420f84071bc50bb66ec8413206d0b8e1c084d9071e14f216dc5831f31032638480c8857f1e042db928485430e0491441258f8a41e467c905f23e2575c0924295870e1c620afc4db09c6057a12ec38109de06f65e98228807b00f422441a38a4e12e424f855e832f065c4118dba832f237421184171ff90526609843681d3130c24085ea81b7134407440b7816e036c0c781970346152c2b3856b1562052455741a3a2be065c556878b031e050417192d713f602cc20c8e091c3a05742aa92831561065e8af878b05c6065c2b5859d250a4a0c96b8589003a05a40d183cb17d6458418741a38166063c7598e0d0aaa025c5f04197a2be063c0a082e302ba545c58881671d0605e40c681bc82d705a426e40db816e063c286814119ce1f0c83a958709724d04a65855e816f063c06d816b032e068c62380b68347063c288825d092e068c8e9425d831e065c0a0855500da157c2df80b724fa0e5c37941a3a74a12e43e187fd01ae013c2af416b81b6152c96b85b91152097406d816b003a318c8af82e302ba063c0a080b30346156c1768b0884bb16e406d818f02820b8c644928702c60574059915f0346156c0deca1500da49f20d1ca13012e38220b5c54f0aaa457c58840db831e06f415082950ace15bc2b5830904ba311c00e84c1274a01f40d1816b01b628520d1c0db142505ae2688141032205ac50d85ad00e2068c6ba425d8b720afc3c582db04ba2842184c56b02823a341aa87471d2e1bec176cbd916390b6e2668a10857f2c1c0b58b08852b0a540c742a1837a0b8c0c7815d0ad60a5614a80db188e144206dc14101b6339a14ac18f032e02de28482e3031e0df45ec80b7097106f60c7814105c63a440ae81bd0b7222a20dec18f1ef6065e3bf878d09722f64284418f8a0a1e2c282818f14aa16e49428a6d032e29bc2b392eb0a09)) (q (ReplayFast.packedGroup 6 0x2a540e58a9919c622d483c884f04062a4a0e5c1c5151213ec0798a5b221e071c54a90f305260a1454940f3838a2a2427d81b9038e2a54a018a990f1203ca0e4c24b150107160e281c784c613ea0e2ca95038a2a640e3940314b5071e0e481c515322a540e389f1234229dc15a81fe8393071c4f889a9031d071e0e381c586c6072452d84fb047229dc0e282b11335072627d823914ee16dc1c08363073e23dc87a870f02c603b20e3c4fb06c62a64406880f1162338c0c68a94838b4d0454a41b7952a4b0c58941b1833e043c67341ab80ea01f402b845880bf017c0c241a9a9ea13e20cdc043030904ae0958542830b066c0c2824509e20dbc0c285ab0b2a4e941c084cb01fe05d65ec817511fa50ac14a80630dbe19ac389823c83371444ad284f083330274110867f06ad065e2d4813321a906162788535030a06640cb87d10f8a466c8e985112156148a0ccc59506de4d04a6084ca832f31eca4584ca830b06141c58534830b14d40208c850fa21f140c2919b0b520d0c28841858a6a01046429075101e474c291816908fa1654191817d82f23ab208dc5b1023505ce1b78c69074d054e0fb84ee813f0de40a68029013e06640a9875b2316227c1cf805917ea33149c8829682a70534014815302e30d8c1b6850882a7053404f802902a6057c128850882bf0e0496d829b0cfe12e20a9c5510abe0d8c1c09300829b010c2ca8363029a14d44cd9501003a203c83a948b2682132a0a6c043029a4e94265414d8b2a0d8c14d813680b3462c02c889e827704ec28d836109f104ee1ae83670a0103fe2d680fe826f002c00e41318166028470a411984d20ac486c93e0819716fc065937a822b0e5c5e540ff8016010207ec50d000a063a07ac543000a13e2070c0b70a4d034e1c58193100e087c4ba40899b0a022474540b180161542043c0870aa202c4280836f0b2a2fa43e190751162034ca65853c81a74e94062cce309a9021e05885950a020dbc2bf8581018a158c9a084d517d21f0c87880870a7903160218130816316842ca804306a9026e3c7809a81470c2c187830d065a378204dc395058a0ee419f8395058a034c261946707ad000e0018c9b041a2ea2027c3cb00f500ee29395a509f100de0a2854f0c0d00c604c809d09e1009626085ed22dd002e86193a5009e03f4002800b023216fc01d80250b4205cc01b809b0942072402780250232002c07e8005274a16840b9803706f600c41ee409b81fa0dec005806d0b02013c01885bf07ba045428585490e76194c072807d087e1af41e6402580764e94027803101fa001400580e5023216fc0cc813702e600dc1bd80f5036e0f842eb80a3013602c431f859b004a13841ff82ef0cc60312058c5910932122408a807d05d9026e07e803106f606dc1a58597016100ee04d829f007502c601880fd0b7e03d42eb819b0531026e08c800b01fa00149d285a1009e05cc03685830b7e026c05885210a2e04741b183d30ab612d4757814d102a040441580b9261a10ba058c0fd0b4204640058005274a013c0b9809b06ba01b42c1806f0b7e12d405885750ae60ad42329381220639e40a686f1101e205405c8223105612bc23d83e905ae10bc21882790a96196407f40b1828a0f4c2ad86fb0939026e08c80fd000a4e9402781730a3615dc0a283d30ab60f1a037c06f09b20e4426a403783d200dc037c387070612fa01dc03101fa038409d803b036100de01b82290a42026c293403783d2039421d80cf102201bc3f18145006d00ee0cc85bf0b3611a4058803b009e002c072921701fa00c43b593a5000a046483e91c102a6143c29f817d02e61ce4212415381ca10ec2b18173084a1d3c83340b1806203f400580e5016208d40db833d06764ca414c413b80620bd407e40c580fa0312070c03101fa164427180e102760dec07a81b705224d0c1e8413b8962002c08c80fd000a4e9402784db02e601b4072843b03d2054c08080b91ace14a429c813a82a7110c0a6c7b5102a1ecc83c83ab070e072a09dc00b01fa001402780e5087600c41ff8491038e0cec0db8d1b05a6075a070c00b01fa001402784e30b2200c474493ad052214a429c80e101eb0deca9d40e181ca10ec169807d03ad00c607e800502320c94018406f83d2110c1d2881110261f8c3e08c4d006f15d413b8506806300dc018839b00de42fc00580e502320534272804f21760d1c19d813901fa001421f80e505a604ec0d4806d06921b446e84037806203f4002839b001603940e78119064a198c0a6804f00de00dc1fe84e521760d2c1a285bf03320724248849b01c214b43a187370a5206ac37780f504560b4a070c04f01fa001408c8325001603940a684e52176061201bc0e509ca42ec1cd953d027200140b882350a66071486f8037035201b40f98325039e1b3c6d9406f80de0464018833b01fa16fc07081c5022a16040af80370369045628587370a91038600580fd0062039408c814d09ca013c85d806f000a0c941cd81cf067654f49028235006e06d473786b7294501be0058119029a013c018839b01fa001407284e5217604e43cc8425035100c602780310232053407e8005095a14c4197858e806307740a9803f006203f4002800b01ca16fc0379555022a197433181ef05de119c257905901c21b3c0e7819680df002c0a9803103ba) (q (ReplayFast.packedGroup 6 0x3940408b73010a14c2057c0bd2999020600780b70a6202042b5800f016e14c408b8081816e003c0408b6f007a03cc5b68cef0f86212c0454081816e003c0578b07007a0202057c03d01e602dc0078b6d0192043c0a1951709d62d3c33a800f016e14c401e878b015d043e00780b7166214c42b380c9146e1e2c03e947317a9032605b800f024a2b3c0878b6f071a0322092c0b7001e14c426685b908fe043e00780b701a7063429840c98a3200f4079800f016e14c4266878b02d6128c0c48139169e07145b640b781a6032405b803d01e6092c10181b08193032405b80d3007a03cc3c7810f036215ac60480c901a64abc516410f816e00f48e980f2819303240878167064604fc0be410f821e02dc01e80f319de3024520410f81a61e3c0fe80d32506034c2ce83710e120c8c2b587590ea6191439482dd0dd2582418340c9816e034c01e80f323a6339c6778ac502722b643c780c8816f034c3c780b70f8641d401e81252996043c092832301a6092c28c816d02f9049605b80d302ea062c5ad824b0249062e0c580d30f1e02dc01e810f958a080c08781148317034c2b3878f0f921f9c125908b077e4c7c55c8a0304ee2ab416684c1002505d605b87c320ea06e40928c7b027e522c1c58167148e2d7c0dd80bf077e2d0209fc26701a504965ad83231d7a05f208ac15d1d3502de01e80f305ae4c0ca6a80d30f8641d401e80f3022a2e14a458ad90ac2229c05b4115918a034e3c6803d01a61f440928371033604542a6948b027d0496256803d01e6474c3e1814109d619d43e387f7114e00f407983670322125c166837305ae17c40ef812504be4b3410f82e50949036ea91952c81a700f407987c501a6474c25640d38f1a00f4079837103360b4419181ad09ad00f6983803c810b003c5ef88ea807b003c298803d094a02140078531007a12941ca8133000a15341ba84b3092a010c0698497044e250434784b705ae059ca81806b0aba55840df84930272075c2a5957881a712541b484b3001e14c41ca80990cfe0b5c0d280d30fc100f601e80da827f535425b40db801e14c4002854d096602fc24a838f02ce06ec046c7d31002029a01ec00f0a6200640078531000a153424b867f007a0c4c256403d801e21ac298400f801e04fc01e8381011a03cc1b080db0ad6159c00e886d1482547459d40db807a036c9a08828801f003c01e8175036e062c2d984cd05fd06de01e82bf02eb05d40db803d07021e0426f80f306c64d0409f8473074a2cec5c0880f13361fac3fe81e315b106de0ba813f001e00f40c58b41170a16cc2b38383099a179423980f282eb04fc007817505622d020bac03d0f1605d409f85b709be313c079836303922ceca8b886d164e06dc59e41c9807a137c1b180f30f1605d42db8c4f055a0744588951710da2bf458981b78ace08c20bac4c3007904fe06d82390079036e01e800f04c6062a057c7a9211602ba007c00f01e60236983803c810356940794067864a361a007c00f06c60a8429b800f80ce00f41b1829f011a2f6419780f314820204501839d001e0072040c3870c0a203c45885b1179e342c040813e811b00f41318067145a00f400e85ad0f160234501817501e6272c894854b01b629020bac06711a605d2046c067003a0e1c3b4803d190a072c0db80f280cf019c0c6803c80cf00f496b803d0ad61e2c266852500ce16b401e84cd007a1e2c1c3836328563d24343874f0db61b4c154867517ed019e1c3803d15b62e0433e81c8807b00f403381e9096d00f601e84b300221532033c77f074600f42598495002215343238ca31876007421c862a807b077425b8381007a03cc5e984ad054e023c03395a5092e0b3c1e2828a80cf00f40798381054e023c324880f20ea15340b381bb0172569426288f1092d00f60ee84b706c600f42a68b972682157201ec5c50bb212941e18497059e02a4033808d007a09820eec1dd03d3002c0f44175870e0d8c0ba41e986c615742d6871505290776292854c83af12b40a2858e8103058c38780810039072647e80f2821f04e4946810e836f062c1b1819f07262e5c00e95c1036d062e0e480f30316075c8948b5e83af12dc0e480f3031615ac0eb864315bd075e5c481d7179e2dca0ebcb8902d216bc25b81c901e60da42cf921d02720e2c16b94cb24ca1f443e987f510020ba4104831883172e245c2818b05262d7a0c5cb89039203cc5c281d716e60de41b1854f096e167c0b681b30272062c3e088131019075e5c481c901e6153c25b859f000a487456f81391d7a16bc1c58bc483932e2425b81c916e6075c5af832304962b7c0b4817c83af12dc8e987c7108a01cc4628b848393072452381d710224e2a0ebc52b148d072e83a880f0c9107261b78b892b4a2c5c0e48b9715bd072616784b70b7213343c581f905fe3dbc1ef852e838b16742b581c5197d071e2378ace838b160435240dd8982357a067c5cf01ba13e2008c0112516010c06785250a2d033e00883a300860af406782c32af5033e00880e506ba0af44cd801d00f20e1402189a9024d00461d185c7038a0d740728385019e266c407801d20ea4d0415284bf00220bea0e2c3a3008604741148363017e010c1c280e508660e9400e880f268241d417d851681e7071454484fb01e6296c0e481c5151213ec0798a5b038e) (ReplayFast.packedGroup 6 0x2cc163819b009b3844934926b23f23652022c2cd007a028416880b3008a01ac04c82d1058e0b3401e80b3014201143c8806b01ba131c02680fb292a043c22085ea821f131c3c8810985b6448207dc5b51ac6082c6ac82db217e0422026c4c70f220b1c168804d1ac6082c6ac90bf00490136a4a84a90882013206ec06b0f220b3401e80a105a202cc36786c301ba056c6af8d6508ea357422585ea81bb01f40be8d5e813301f40be80dc808b0b3401e82a90266010c193838f017e01141048099031e149c4b087c329aa41d49ce84b8813308840f0827f09f257dc3f64045859a010c193803d026602fc05082a901f61ec483a939d29aa13f4a7084b8807b0b4495480bd02660b1c154803d017e0264035800501f6040404784b11bce1ddc02284e92bc5026609980bf071e309c3d8403d85a24aa405e8133000a067c16682a901fa026407a832700d60d940fb803c81d703240388978815b02b408880ad0d0e026c56883630af650ac2d6826315c102b62bd878b01362b4402a8a050af602b40758ae5070e0af45fb867500d6167c08784c1255a1b4c6f8817d08ea112c6ee40eb80aa026c2bd8ad106c616dc3c282390eea2aec38780eb02da0f3a056c09b15a20d8c02a8a05057a15ec52e80ad289e2b943e285b70f0a1dec408823a821f057c08780550af6319c03e415f81362b441b18055140a15ec343815f00fa131c34e8ae5285626a42d68aaf15c21a841bd8565292a1994a56410f81362b441b180550af6043c34386bb0d7a057c2cf807d0d3a2b94a1585a50b5a178c2b28ae082bf0154502809b15a20af452e80ad02231a74572410f821e2b942bd87850b6e1dd438782391576026c568836300aa01f4a4a80eb098e05b4a22801c821f0154502809b15a20af42bd80ad14ba01f44d484c7155e0dec16194ad292a015c254409b81360c8c2bd878f077e130455d948d03ee3f5a04dc57b22be0154502806d158e15ec3c792a914ba057403e81411aed01562bd805515ca05cc55792c3059e29740af8ad1255605cc557805515ca15ec9618a5d02be2b4426687910bd6026c55d82cf23062b1c0fd81110e76043c570815d037607dc38a81411d39015602a8aaf036a535456840558af60b2c568823915760ac416787850b6e4d040bc805515c207dc0b68ec8836b15ec11c8abb09be0d7a0b9c57b0f164c6cad28a5c82bf0e1c0af8bd3158d057e05685f3115e32d433a848b011e117c1588aba815b0e1c0569435140902b61d782cf0af613341c3848317ee11e423d817324a63ffa003c0ad059e0aa4168800702e2057c284853d0cfe440486188ab09b21f9c1108243013e0a220afc2cf05a2001c0b882a905920e045fb81550cfe4e940af800b0abd055628683c30b31046e3268be4800f046c003822104d20b4405682cf05520db41e1867f2202228c45587eb0fce0bcc0e181b7048602e43438379011e13148f381b4800f046c0dc82d105520b2426c80071835046e167811b0592169a08dc2cf05a21424154826902aa4d0408d84b882ab14241b181b902a906ee85f927f26f2017a0dbc4d905124ce20d8c0810a06017a0aac2e30a12169c2af81550a1906b60a18180835330ac93f9166834b1b9418d419786020fdc08e80d51fb2400c1038fb48317101432d4185880a12ea007c423001d05f625a800e82eb107c007416b883a003a0acc429001d055e2aa800e829b105c00741498822003a09fc40f001d04f6206800e8263102c007412b880e003a092c42b001d0476213800e822f0d741f9410fa4aa052207fc379065103a6074800a81e7187c1f240ed871207c2075c38901d9005600a815881ab106c00740d3856e0ac42d340c98ab6003a05ec043004101b6036800e809f014c027400d801a005403d40b781d6118c00740a382f2172c76e403b8086028c28b803b045202dc2a1800b0a3e30243e187fd02ad028ea6a80a2807700ec02180b72342150a01dc043033e00ea05bc0a30086067c07294d50a2e02dc11481330352149c15c8130816f06e4021812a8147010c05185430086004428d40a38086146c9d28517070e2fc429380a323420472051c043128a146a049c6a118cd01c6038800e810b0c7ca04408188c2028c007405f88ba0bb4007404187a6003a010c02100be01040fe85948083024c020808110a61f6402f8bc10109024e9a0805e8103017c040870f012616541b18b97120e14d2049c87100bd02060b6805f010215f409e85af010b4e9429a4081830a44a4010405f80be0084191808104d2061400285350f1a059c0fb8eed262a3f5a040c1970041017e02f80210a22165415b814c80bf132c2ca836300be00840c2814d07f614d406a81ce80bf16c404240218a46017c2ca8021065e15f2010c05f0b2a148c1ae80210a6a2f3c684801d101e158c9a08435099500860108081030a0764319801c80430614010808180be165404084cb070e570428840818102017c2ca852306ba024c29a8bcf1a12007440787fd0b7a148c310853a8127430c040c0810a21021607f85348103017c2ca83c30b5100f610d80930fc61f72007c0b7001e021451b803d01a62dba01ec519016e003c298808116e616dc01e80f30f0202f456781c7299628dc3e887c523362c1c26192e1189e0cda05ec00f016e02045b980852b1e28da042c0b7001e)))) (q (q (ReplayFast.packedGroup 6 0x49a42d082110df615da014c02921860b9caca8007000a139419283550232075201dc03b0059006e0368d84801b052c003c0070b6a130c17f8007118602bc00d804d0116152c00382c90ade00340348a7900e211f440987c128ed003604580070ade02bc1b1804d003600340748a5e80d302bc006804d00360b2403482a9059e49d404e40af803601341688a8d00360b3c02682d116160aa416481991669027658c8473031d0136026808ba5ae001a02ace8f1d2604946b8404d8ace001a00dc01b05920034167800705520424462878b01da0154026847306fe5054147404d81da063c1e18a568037001c96b808b0a96027402682c905a20b3c00388c302d216bc057838f2b1a1f443e2801b0f0a45b438783bd077502be53a8aef16722ccc1b580af0f0a5142045c109009a05a433c87d30f4e0274168810701162a2a083c04d02d219e43e887c50726027416882cf03120eca04ed2e9000d01360068007009a4ba402a404d801a0b440268ad70b5a0b3c55582c9156e0884154854f09a2042452c819106d6050c04e8181020e0682084c8c3000d041e3e187c7107a211423884f6809b003416882cf15560b2455b8221000e13343c284df14b2001c2db800d05a20b3c55582a90bd2167402a867f009903b65e0836320ea203ca8040e981d6015205acd9b1eae04f47b04085a3f2498c0429260801b00343c58006801b001c0068107241e133433e82cf01d24e4466280b4801b003400384cd1901003600380ed0216483c006818d290103b68af8006801300243c580ce801303b447c800902fe01b40be8df08013304c47c83df01da061c01290e50da60f8400482c911660c9422640ed8982033a071cf571ede04ac7b040b7816e49e40cb40dd9dba3b6408e8eda801f003c800900d02ea36ea059c10901663d440958f5c816705ac0a48f4a8127034c26c82ab0a1100ee0a0803a805b00b42808363101a024c407800b1162154c67193a509f9024e2a3802d0a020d8ca608b9701ba13f2018c02d0062008427e8043027613e4280839d1766154c407800b20ea151c9ce80b300f213ba018c021008613e401685010062063c04984ef2682154c5e793d10a8d024e01685010042010c27c8bb3101e1fac15a80ed0126038a076c021017e4e942a340e38a8e038c06ed3410aa5024e016850100420ad41348043027608040a98282806300b42808381005a5704280402d805a0084018835109dd02366238020806300b40108031031e001c3c682ab1e6d00c6855824509f200c4277809309fa151c088808d2915024e01884ef09f200b4010878326820d3c2a981610a8d00c601892cd09f900c601680212186151c1c58111072a13e416b800729161f4c400831903ea301a016c02d0dce00b4134813300861e340c784f901ba01ac116402d81da151c018802d0f0e180a016c04309f20094076854709de0b5c07284fd0f1a04dc0b6913d005a1a1c1278156806303b42a380e5031e024c01840ed808613e4012836909de02fc0dc804309f20b5c072811101da3aaca788e5480630094018950a8223059c2a3410f807613e2084cf591e9a04c47b2400380061ebc3c940f9857203f2078c2b30b31024e00281b909de0abc07e4073826a2f2201bc0370f7e01ca025c04b097a0422025c2a90096043c79e80f101f1012e02581090552024a025c10901ca0aa42e395970ade1e2c334804b118a09ec00983250e020ddc16e8309016e0cc40d5410f81ca0442025c66918ce1e2c15d875703f2012c0d240f1aa5603c40828e56821305f4084810f00da3632088c0bd0649043e260806d0212039405e806681f33cf407c8d868213039403e40fb8e96179a07ac2b30572169a06ec2b9031d02ce1e484f28143344c1b983470c31026675880f11c8d01761c0857909f9015e02e80570922123c04c874b098a32640368020801f003c0ac80d51b69003e6dc800f1ffd015e3a5805680bb01740a680998e96370202ec74b2015015e6e081592025013604e81ac808b07dc0388d7a80830104022827504e23b4a022ce4904e6393a020cec91dbe09f4725402585a200f401084c10f2217ac168803d004215bc168803d0042130495482cd01660094361804500e201f4020804d1baa11e46ed404d88ee085a020c07100fa01046af84751ab9011601282d1007a008446290e4808301f40388d64804b0b4401e80210f22130402086d3059a231c8b785eb004a479c02e856708050106168807d059a0b4401e80212552013435880b30982010402b80711bd611e46b14041859a0b4401e80212552063c05984c1118a011450a80c90082050c038809908f235d43cc8dd4813335846ae92471aa50136358867f009a0264022c6b10d0e0b4401e802109822314022811d029205ac0928df51bb637942b3879a813319fc02bc0711bf10136168807c808b0b4403e80711bde1ac46f6403d808a240416382cd007a0b44059804500ae03840dc804d007603d2026c0a103c2013202bc2cd007a0b440598057098202648af806c813302846af915f02f9015e168915f00f90116166803d01420b44059806b1aaa011404c80fb0f220b4403e8e7b098e015c084404580d60114166803d01420b440598d5701ba03ee16382d12929037602282cd007a0b4405980991f7213047804099808a0b3401e80a105a2) (q (ReplayFast.packedGroup 6 0x144c144837722ae011a00ac01d274a000c01090c30022005c03784c5000e0034016836f005204a421f800b002a021417c88b510220ea40624029a17e4de4040401d8052007479f4029800600842628f3c803b19a409f815901aa361c0018021002219a400b801d08b648ac900901e803b196400180212186001c079804d1fda48240e08092802f001c83740158006008486180070aa2076c27340118022091400180212186131400383db00de0054006802d06de064400e84d90a3613543e582d704de49449818551002e037c2bb401d856206f200bc011048a0c9400a800d21863c442ee82b104b9005600180210022003401684c52186001c12283251fe20f6c037801702821c9474f85dd002a531200bc51b03ce0eb2008c0030042430c0088093098a001c1928ff102de005c19594530b9a501a00bd0c301260034016845107021c94052401180060232002d0bf00b612a2001c01100060914014400380860014008803d01ca00ec01483730f1a1fcc00180f10039000e002802d002200a407283a3007a0dcc021878d07720dfc08791d30f8641d4642801700061504036806680530014021802905720382014c0050076010c008803d01ca00760358088800b0044072801d000a00c409780288063001400e80110f1a0f5401e806b1b0a03d42a08066805301f403a805100a615a4a36400580221e341ea80e5007a001400e947f0086067c25e80950062197a00ec01101ca00f4002806b0b9605e46bc8eab025e01f403a8051097a0262008c011003a14f4021800d01ca01ac01d832501cd007602e87d31002004403580e50086000c01484d50a3600dc033809101ae0072033c0e500fa05f46c6405d802200a426a80e5006e4e744c883f109b100a600880e50086146c3bf9341003a058418e84f509b1004600880670052134c006805c80530394204804301ca00dc19280910051019e9d2804300cd025600184bd064e03e403683c080f31894364404da04a03cc80f40318d82028200dc2d70451000e26284c1004200c4001801b007a0b4a00dc4c509820084018800301ea12f403e801a800712f4262807d0062130401080bd00da013403c84bf015608a42d8803d06e6059c11289b72ac206fc016801d027205142a5947f0aea03bc00183f880f313142608021017e06e402685c1097a01f403684b100f20acc08087b5102a025486e82cd09a9025600d802080f313042628021096216c43174031898a13040108079007602f401884bd00da01f46b880db012e355203cc515098a130401080bd009a00dc03c80110ba60072026d28b098202b402683a3098a008404a80bf0155025625e84c5004212c4054404d898a008425e84b1012a013426c80bf015301b408087b120ea02a204ad4d5098a00c401084b1012a1362056c4c5004253542e340ab80221362054d203079d027e07e850d033e2404070409d915e20644519075101a1354a45853c811708a425f82452b0e1662043c59905624e22041c38b0b9214f2034c5cb06b5015ea4984be806f015c01080bd006e00340874037806e015c05e8069218600845d981d5101e0ad484488b10ae6338c09b406980ae00dc2bb84d5010604da02bc0bd00ae146c2bb86fb06d200dc0a284d50a7a522c16b953e80af008402b80110a85015e01b8057015a316426940578022008201bc0690552022c9a08057003a008405e8087006d01a69d4806881170e64012878709ae46d41ba80cf022901a6034805700424d042b8806d00fa363a00fc5cb003d021e9d28057017a4d0400e8021002202b42a186fb268a051408b884880d34d0402cc0c902ae164a02bc0570046001c3bf916d282a0164227834506761ce4396915a80af015c42093a500cf4d040bc85cb064a3ab202bd341274a172c0bc805680b3001c26281d280af05740678e82809b1e1c01280c0809715dc4368550806f00dc28d40399b3a36cc3a780571b7500a6010807d00da361a006c00d01b202f41bc8029009a016404390c321b200e4025889f00d1012e063810501fd00e60038f0f1b0a01c41048049097a3be49de8122806f00dc2bb400d800a00e402580e5001a0c94791806b1b0e01f48b4802f22a6094c334941a8073001401c8067000e55ea033d307004100e60068067011600842cf85b9011e001403882130432027c05580391c2e0274782409f84260c9419994fb1df5022e033806505520034054825b010f430c0454067801a019c05490c3010e022e069804c810f02a48b190c3000a167c05783250351019e00280210116019a006c005001a021c834809f010e003406584b104c9032e06584c11e51032e8348005274d021e002800d0042012c065837b08a606bc04381392186002c00e93a500de437440987c102da518a065c005001a4e9c002800d0042012cabd400d800a001c861800d00520134069957a815f041408981cd241e23bc0d9409fa186565a04ec56f01f5022e0458053192e52948ae408b8b72483c87a8051067652b2034c005000e430c02c808b00d2034c002809e80d301bc069957f1df201a4093408b8b4245040c1406983c20f0c1144059a186034c0038059019600140b8809f2afe0c9403484b90f42145a034c29b03461e8428f404d800a142400390c309b20aac04f850909b20aac28d84511df249ac1f5925b23f2) (ReplayFast.packedGroup 6 0x2006c59f0001002e2b78000800b1304000400389860006002800100060084011800c800b00040068001002e024c00180210016001c3bf934100390006a6a80030042001c955878d000600840038001111e131436c800f00e2004433a80170016001400c84ed062200b41b7808b0026150c0a0812d002a0f9c6894013850e145c2d881f7032a561400a82d529f100160018021098a1e3400380010db21b6c00780110cc60a7c00b8013000a12fc2d38229072616c40f08147005a1a1400d866f05d60bf42ba400580060084262878d000e000436d866303da003c44780710022005c005801f055600149a6803900f645e4755401f80060084262878d000e000436d800b0b82004c0c9888f00e2004432c84b90a4e0da40fb82d7014e1ffc401880506721f7c3eb821d04da0672008c003004213143c6800700021b6c00b800f02c649fc36c8675111e002c0b3859903ee00442a18369002600642768311005a13840a0812d002a158c37f86f724e1004e0058543002e16640018021098a1e3400380010db6198c0f680bb013d004600b800b0b32000c010800721560c8c008809e801f1e340018021000e0004447800f02ae131436d80170016172c0bc8013097e1c5403f87390e9e3bc2009c003004213143c6800700021b6c00b927f001605e42e5888f001e055c0fb8ecb0e9e3b42007c003004213143c680070db6223c00b800b09ce172c0bc927f008a01040fb920900a23b3c7658ecd236249e495587450e9e04fc465851e8003000c010801700161a1c00085cb00260c8c0078019005a022c2e08029003e1564ac3851e803f07dc00f40298016134c28b82d9028d007ea4f9564801f005c967800300421e342628007001e004c1918017259e002c0018021000205e42e5878d000e1ab49358ed51dca007c33f82071d85007e00180210f1a1a1c0098323000200ac481837f002e002c0bc85cb259e3b54181809f0b4e115c29382d90629004e001930f0041000600f866d0f1a000c0108007000242ac19184d70d0a231c31382048003000c010801f0d5a19b400b92cf0d0e1e34262800700024c4c34280130c4a188c018800700fe15a439d803300be04bc0144033800e0ffc2508121025e01ea018d365032d00a63a8856922fe01ec06681028003000c010801f0d5a005c9678007000204a4a7b843e8003000c0108019005a0dbc00f83110d5a1e3400087510ac615a407580148003000c0108019005a0dbc00f831106e61a0c003867500021ab43c684c50de21d1c3b388ad20ca069c04780292ad611140d885d11a2500a637f858b0b76168ca9b401f8d0e1e340018021098a001c36e86630cba007c014802b06e618641a683470ce20fb41da81e517fe07ba015d26b002500a63c680030042131400386dd0cc6240c1a2807f06a61d1427f8164803f000c4358020802700b400b8013013e12e4ac38526802700b400f822905c2004a00fc00b0006008400380bb03c2015c2cc401780060d440104015801a002c04d85732b0e1482009c00b0a2e522c2a1401185563f12007c6dd00925854889400d801a002c0018021000e004c0b884c506a20054a46800f005a3c8c78783030bba122c1d3808f021a203c08f806520ea02e417d8086801f000c0108351098a52340098015000e005c00f8029001e19a41fa85690a8a11648868128801f000c01084c50026005400b801f00520c841a8948d000e00ac008874b0a8a0ffc00788f9016d00460018021000e004461f83168057000c0108351098a52340098015000e1d343a48ff11fea04a40b5910d1fd900a60018021098a005400f8351291a002c0039179005245fc00780710e9a36ca014c00300420d44262948d0016001c33483f50ad20244a8f845900e6443403c8c74803f002c0018021000e172c0bc8ed71db21d2c3a687410e6a028c06e8ee11dc6184c31a81851076062a00bc00300420d44262948d0026005400580071f9e177400b81548027000c01084c506a2523400380131e463c4418185dd041a002c0018021000e149404340138016000c01084c506a252341d08007064a00a401586690e721d2c3a780132116133c02c801e8057444c687824c80530c940018021098a0d44a4680070682047c09183c500521d2c3a08735222600cc650829d0dae0b7c17740298006008400583250026422c034401d8b9608fa00bc1710016530404e80168027001c2628012802f440425c4015800600841a8809280233fc47f9811d1fe9003e007828d0072053c0ac82f0801b020c005c00b002a1d2445e400b802a00343a6800b0ada000c01084c52186001c7918f3d1e82083c0a48f11217e3cea006c015001615b40018021098a001c36e8f811ede04940b58d9b0e063d5a005c00d002a002c2b8400d800600840038011255600542628569001a00b400b80d117e5005e1b793a5218601bc153804a802b000c0108c4700060084006802d274a430c03784c5000e005400b80630cea007425f82b102a100769d290c300de005400b800300420034016836f0752204426290c3000e338c00584e7056200aa00bc4d519c602c200ac00300420054006802d06de4e94861806f0022131400388b5116e22ec3e29079100220646738c0b23e232d41d48139011e1bc433a85dd09aa0d4c3cb81430aa215dc2df87270186))) (q (ReplayFast.packedGroup 3 0x1da003c00b00360084005801b21ca002c00d8017006a00fc00340178016006c1f04009853e05dc00b40078c52002402a40018032000400d8cc507c1000601180070002017c2998be5004a1d340134025800e235a000c023000e45fc0178001009e14cc0594023a1de017c299811b111201845f280150db61b4c01288c704aa095c6cf91a321b60c141924017801e01840118017090e2132015c00300f900a679e8f4102d63ce2011c135091a05ea009c015002500060a58000804303dc000401fa2de000200ec5d50001006e2b580008033159c00040178b6a000200ac78b0001004e2f5800080231784000400f8bb6) (q (ReplayFast.packedGroup 2 0x1c007800d0051001e00a801e8003002c003800922f60002006c00b0032001c43d9209003600343398454800f000c0058007002e004405a4017801600aa003c003001602cc3a480e28007002c00c801b248e000c00388f908a9001e1e583e08007002c0038003003a00849238019002e331422a4021806a) (ReplayFast.packedGroup 1 0x28013000a00043a6874f0016006400d80031ede3e040b581251eae091c6cd4003800a00043a6874f00163dbc7c081491ec10006001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37618 : (runProg 6 (evenMask 217) (s37618,get4 s37618 0) p37618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h27 h38 h56 h62 h64 h76 h80 h84 h91 h102 h103 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u27 (R u20 (R u12 Z1421 12) 20) 27)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7645,(R u1 Z4 1)⟩,⟨(R Z985 u84 84),Z4773,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1810 103),Z6090,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2514 113),(R Z6873 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,Z5117,Z1170,Z1170⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z6330 u16 16) u80 80),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 Z2764 120),(R Z7151 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4146,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1349,Z5437,Z1349,Z1349⟩,⟨Z2171,(R Z6524 u28 28),Z2171,Z2171⟩,⟨(R u124 Z2976 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4427,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5768,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2314 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3296 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z4816,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6186,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨Z1197,Z5178,Z1197,Z1197⟩,⟨(R u103 Z2022 103),Z6374,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7231,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4188,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u27 Z1385 27) u28 28),Z5498,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨Z2209,Z6569,Z2209,Z2209⟩,⟨(R u124 Z3031 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4529,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1604 u91 91),Z5968,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u109 Z2362 109),Z6799,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3326,(R Z7501 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7748,(R u65 Z71 65)⟩,⟨Z1118,Z4861,Z1118,Z1118⟩,⟨Z1853,Z6256,Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R Z7015 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3979,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1230,Z5234,Z1230,Z1230⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6428,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2878 120),Z7314,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4232,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),Z5550,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,Z6664,Z2237,Z2237⟩,⟨(R u124 Z3091 124),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4571,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6002,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6828 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3434,(R Z7556 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1144,Z5068,Z1144,Z1144⟩,⟨Z1869,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1869,Z1869⟩,⟨(R u124 Z2662 124),(R (R Z7077 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4026,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1304 u91 91),Z5292,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2121 109),Z6468,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z7340,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z511 u76 76),Z4342,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1503 29),Z5632,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,Z6724,Z2270,Z2270⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4692,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1760 u102 102),Z6050,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2478,Z6849,Z2478,Z2478⟩,⟨Z3527,Z7608,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7653,(R u65 Z19 65)⟩,⟨(R u20 Z992 20),Z4779,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,Z6118,Z1820,Z1820⟩,⟨(R u113 Z2518 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,Z5138,Z1175,Z1175⟩,⟨(R u103 Z2006 103),(R (R Z6340 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2802,(R (R Z7188 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z383,Z4151,Z383,Z383⟩,⟨Z1356,Z5457,Z1356,Z1356⟩,⟨Z2180,Z6538,Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4432,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5778,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u109 Z2318 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3300,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7711 u28 28) u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4825,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z6208,Z1836,Z1836⟩,⟨(R u113 Z2556 113),(R Z6958 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,⟨Z1201,Z5209,Z1201,Z1201⟩,⟨(R u103 Z2026 103),(R Z6397 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2832 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z415 1),Z4203,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1469 29),Z5514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨(R Z3051 u91 91),(R (R Z7426 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z714,Z4534,Z714,Z714⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5976,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2385 45),Z6808,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,(R Z7513 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,Z7770,(R u1 Z100 1)⟩,⟨Z1122,Z4883,Z1122,Z1122⟩,⟨Z1857,Z6282,Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z7055,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3996,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u120 Z1237 120),Z5241,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2074,Z6440,Z2074,Z2074⟩,⟨(R u120 Z2882 120),Z7320,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨(R u93 Z1491 93),Z5572,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨(R u124 Z3095 124),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4651,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6010,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2440,(R Z6832 u28 28),Z2440,Z2440⟩,⟨Z3455,Z7571,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3761,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7084 u28 28),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z356,Z4032,Z356,Z356⟩,⟨(R Z1328 u28 28),Z5302,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2136,Z6476,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z7345 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4352,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5642,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2276 124),Z6736,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,(R (R Z7464 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z929,Z4751,Z929,Z929⟩,⟨Z1765,(R Z6058 u28 28),Z1765,Z1765⟩,⟨(R Z2485 u80 80),Z6856,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3533,(R Z7622 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7663,(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z4802,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,Z6154,Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3842,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2815 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z391,Z4164,Z391,Z391⟩,⟨(R u27 Z1374 27),Z5466,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2185,Z6548,Z2185,Z2185⟩,⟨(R u27 Z3012 27),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z5846,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3310 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R (R Z7726 u28 28) u64 64),(R u65 Z63 65)⟩,⟨Z1091,Z4832,Z1091,Z1091⟩,⟨Z1841,(R Z6232 u64 64),Z1841,Z1841⟩,⟨Z2575,Z6974,Z2575,Z2575⟩⟩,⟨⟨(R Z296 u102 102),Z3880,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u20 Z1206 20),Z5216,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2030,(R Z6406 u28 28),Z2030,Z2030⟩,⟨(R u120 Z2870 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4215,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5532,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,Z6632,Z2223,Z2223⟩,⟨(R u124 Z3083 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4550,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1650,Z5984,Z1650,Z1650⟩,⟨(R u45 Z2398 45),(R Z6817 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3392,(R (R Z7521 u28 28) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7786 u64 64),(R u65 Z115 65)⟩,⟨Z1132,Z4893,Z1132,Z1132⟩,⟨Z1861,(R (R Z6293 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2615 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4008,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u120 Z1247 120),Z5261,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u45 Z2084 45),(R Z6450 u28 28),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2886 120),Z7325,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨(R u93 Z1495 93),Z5601,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2247,Z6713,Z2247,Z2247⟩,⟨(R u124 Z3099 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4669,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6838 u28 28) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3462,(R Z7581 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3765,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1154,Z5097,Z1154,Z1154⟩,⟨(R u38 Z1930 38),(R (R Z6317 u16 16) u80 80),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2720 113),Z7110,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z4122,Z363,Z363⟩,⟨Z1336,Z5421,Z1336,Z1336⟩,⟨Z2152,(R Z6492 u64 64),Z2152,Z2152⟩,⟨Z2946,Z7381,Z2946,Z2946⟩⟩,⟨⟨Z551,Z4384,Z551,Z551⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2290 u76 76),(R (R Z6749 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7468 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4758,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u113 Z2506 113),(R Z6862 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3542,(R Z7635 u28 28),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7675,(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),Z4808,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,(R (R Z6173 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2527 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3852,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1191,Z5156,Z1191,Z1191⟩,⟨(R u103 Z2015 103),Z6354,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4171,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u27 Z1381 27) u28 28),Z5488,(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨Z2189,Z6560,Z2189,Z2189⟩,⟨(R Z3020 u60 60),(R (R Z7417 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4516,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z5960,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7491,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R Z7740 u64 64),(R u65 Z67 65)⟩,⟨Z1111,Z4852,Z1111,Z1111⟩,⟨Z1847,Z6244,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z6985 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R u20 Z1213 20),Z5225,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2048,Z6418,Z2048,Z2048⟩,⟨(R u120 Z2874 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨(R (R u29 Z1483 29) u61 61),Z5541,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2230,(R Z6652 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3087 124),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z724,Z4563,Z724,Z724⟩,⟨(R Z1656 u80 80),Z5992,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2412 109),Z6821,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3399,Z7533,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z5062,Z1139,Z1139⟩,⟨Z1865,(R (R Z6300 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2628,(R (R Z7072 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z342 103),Z4012,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5270,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2107,Z6458,Z2107,Z2107⟩,⟨(R u120 Z2890 120),Z7335,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z506 u76 76),Z4327,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1499 93),Z5610,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2255 12),Z6718,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3104 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4675,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z6034,Z1753,Z1753⟩,⟨Z2469,Z6842,Z2469,Z2469⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3773,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1161,Z5109,Z1161,Z1161⟩,⟨(R u38 Z1940 38),(R (R Z6322 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u62 Z2743 62),(R Z7121 u28 28),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z372,Z4132,Z372,Z372⟩,⟨Z1345,Z5430,Z1345,Z1345⟩,⟨(R Z2159 u46 46),(R Z6510 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z2964 62),(R (R Z7399 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4404,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R u93 Z1532 93),Z5737,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2306 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,(R (R Z7472 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u27 (R u20 Z945 20) 27),Z4767,(R u27 (R u20 Z945 20) 27),(R u27 (R u20 Z945 20) 27)⟩,⟨(R u103 Z1798 103),Z6080,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,(R Z7639 u28 28),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,Z7646,(R u1 Z6 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4774,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1815,(R Z6098 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2515 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z5121,Z1171,Z1171⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z6332 u16 16) u80 80),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2773 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4147,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨Z2176,(R Z6528 u28 28),Z2176,Z2176⟩,⟨Z2982,(R (R Z7404 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z569 12),Z4428,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),Z5769,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3297 124),(R (R Z7479 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7696 u28 28) u64 64),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),Z4819,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1833,(R Z6192 u28 28),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨Z1198,Z5182,Z1198,Z1198⟩,⟨(R u103 Z2023 103),Z6378,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2827 103),(R Z7256 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z405 u80 80),Z4196,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u124 Z1452 124),Z5502,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,⟨(R u124 Z3033 124),(R (R (R Z7423 u16 16) u28 28) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4530,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1606,(R (R Z5970 u16 16) u80 80),Z1606,Z1606⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6805 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3327,Z7505,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7753 u64 64),Z88⟩,⟨Z1119,Z4862,Z1119,Z1119⟩,⟨Z1854,Z6266,Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R Z7021 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3982,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u120 Z1231 120),Z5236,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2065 103),Z6430,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2879 120),Z7315,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u12 Z472 12),Z4233,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1488 93),Z5566,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2238,Z6668,Z2238,Z2238⟩,⟨(R u124 Z3092 124),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z750,Z4572,Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6004,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6829 u28 28),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3451,(R Z7560 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,Z5072,Z1145,Z1145⟩,⟨Z1870,(R (R (R Z6308 u16 16) u28 28) u80 80),Z1870,Z1870⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z347,Z4027,Z347,Z347⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6470,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z7341,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z512,Z4347,Z512,Z512⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5633,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2271 124),Z6725,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7461 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u20 Z897 20),Z4706,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1761 u102 102),Z6052,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2482,Z6850,Z2482,Z2482⟩,⟨Z3528,(R Z7611 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7659 u64 64),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z4783,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,Z6122,Z1821,Z1821⟩,⟨(R u113 Z2519 113),Z6909,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z5141,Z1177,Z1177⟩,⟨(R u103 Z2007 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2805,(R (R Z7190 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z385,Z4152,Z385,Z385⟩,⟨Z1357,Z5458,Z1357,Z1357⟩,⟨Z2182,Z6542,Z2182,Z2182⟩,⟨Z2992,(R (R Z7409 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4442,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5782,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u109 Z2319 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7484 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7712 u28 28),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6210,Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6970 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u20 Z1202 20),Z5211,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2027 103),(R Z6398 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2833 103),(R (R Z7295 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z429,Z4210,Z429,Z429⟩,⟨(R u29 Z1470 29),Z5515,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2219,Z6610,Z2219,Z2219⟩,⟨(R u124 Z3079 124),(R (R Z7427 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z715,Z4535,Z715,Z715⟩,⟨(R (R Z1630 u16 16) u64 64),Z5978,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),Z6810,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R Z7515 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7771,(R u1 Z101 1)⟩,⟨Z1124,Z4884,Z1124,Z1124⟩,⟨Z1858,Z6284,Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z7056,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3998,Z331,Z331⟩,⟨Z1241,Z5242,Z1241,Z1241⟩,⟨(R u120 Z2075 120),Z6444,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2883 120),(R Z7321 u28 28),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z491,Z4251,Z491,Z491⟩,⟨(R u93 Z1492 93),Z5576,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2242,(R Z6688 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3096 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4652,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6833 u28 28),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3456,Z7572,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3762,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1149,Z5092,Z1149,Z1149⟩,⟨(R u38 Z1925 38),(R (R Z6313 u16 16) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2682 49),Z7099,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4046,Z357,Z357⟩,⟨(R Z1329 u28 28),Z5306,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2146,Z6484,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R Z7347 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4367,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u29 Z1508 29),Z5646,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2280 124),(R Z6737 u28 28),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7465 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4753,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1786 u39 39),(R Z6060 u28 28),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2486 u80 80),Z6857,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3536,(R Z7626 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7666 u64 64),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),Z4803,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,Z6156,Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3843,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1182,Z5150,Z1182,Z1182⟩,⟨(R u103 Z2011 103),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z392,Z4166,Z392,Z392⟩,⟨(R u27 Z1375 27),Z5467,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2186,Z6550,Z2186,Z2186⟩,⟨(R u27 Z3017 27),(R (R Z7413 u16 16) u80 80),(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4467,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5856,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2323 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7733,(R u65 Z64 65)⟩,⟨Z1095,Z4833,Z1095,Z1095⟩,⟨Z1844,(R (R Z6234 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u49 Z2576 49),Z6975,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3881,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1207 20),Z5217,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u38 Z2041 38),(R Z6408 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 Z2871 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4216,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),Z5535,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2224,Z6636,Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4551,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1653 u80 80),(R Z5986 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2409 109),(R Z6818 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,Z7522,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7797,(R u65 Z116 65)⟩,⟨Z1133,Z4897,Z1133,Z1133⟩,⟨Z1862,(R (R Z6294 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4009,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1248 u84 84),Z5262,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u45 Z2090 45),(R Z6452 u28 28),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2887 120),Z7328,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z503,Z4318,Z503,Z503⟩,⟨(R u93 Z1496 93),Z5602,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2249 12),Z6714,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3101 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4670,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1723 38),(R Z6026 u64 64),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6839,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3463,(R Z7582 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z174,Z3767,Z174,Z174⟩,⟨Z1155,Z5101,Z1155,Z1155⟩,⟨(R u38 Z1934 38),(R (R Z6318 u16 16) u80 80),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2731,Z7111,Z2731,Z2731⟩⟩,⟨⟨Z365,Z4123,Z365,Z365⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨Z2156,(R Z6494 u28 28),Z2156,Z2156⟩,⟨(R u62 Z2952 62),(R Z7382 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z556,Z4401,Z556,Z556⟩,⟨(R u93 Z1528 93),Z5716,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),Z6752,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3237 u61 61),(R (R Z7469 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z934,Z4761,Z934,Z934⟩,⟨(R Z1791 u39 39),Z6074,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3563,(R Z7636 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7681 u64 64),(R u65 Z28 65)⟩,⟨(R (R u20 Z1010 20) u28 28),Z4812,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1829,Z6178,Z1829,Z1829⟩,⟨(R u49 Z2530 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3854,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1193,Z5172,Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z6356,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2820 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4172,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u27 Z1382 27) u28 28),Z5489,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨Z2197,Z6562,Z2197,Z2197⟩,⟨(R u124 Z3026 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4526,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,Z7741,(R u65 Z68 65)⟩,⟨Z1114,Z4853,Z1114,Z1114⟩,⟨Z1848,Z6246,Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R (R Z6991 u28 28) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z3886,Z303,Z303⟩,⟨Z1215,Z5228,Z1215,Z1215⟩,⟨(R (R Z2055 u39 39) u56 56),Z6422,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2875 120),(R Z7309 u28 28),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4229,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1484 93),Z5544,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,Z6654,Z2232,Z2232⟩,⟨(R u124 Z3088 124),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4564,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1657 u80 80),Z5996,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6822,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3403,Z7546,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5063,Z1140,Z1140⟩,⟨Z1866,(R (R Z6302 u16 16) u80 80),Z1866,Z1866⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7074 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z343,Z4022,Z343,Z343⟩,⟨(R u93 Z1286 93),Z5271,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6460,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2891 120),Z7336,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z507 u76 76),Z4328,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,Z5611,Z1500,Z1500⟩,⟨(R u12 Z2257 12),Z6719,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R (R Z6042 u16 16) u80 80),Z1754,Z1754⟩,⟨Z2472,Z6843,Z2472,Z2472⟩,⟨Z3508,(R Z7596 u64 64),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3774,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1164,Z5110,Z1164,Z1164⟩,⟨(R u38 Z1943 38),(R (R Z6324 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u38 Z2751 38) 62),(R Z7122 u28 28),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4134,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1346,Z5432,Z1346,Z1346⟩,⟨(R Z2161 u46 46),(R Z6512 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z2965 62),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4419,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u93 Z1534 93),Z5738,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2308 45),Z6766,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3261,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u20 Z946 20),Z4769,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1800,Z6082,Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z6870,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,(R Z7641 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3578,(R Z7651 u64 64),(R u1 Z13 1)⟩,⟨(R Z988 u91 91),Z4777,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1818,(R (R Z6110 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6889,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1172,Z5122,Z1172,Z1172⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z6334 u16 16) u80 80),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7176,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z380,Z4148,Z380,Z380⟩,⟨Z1354,Z5442,Z1354,Z1354⟩,⟨Z2177,(R (R Z6532 u28 28) u64 64),Z2177,Z2177⟩,⟨(R u124 Z2986 124),(R (R Z7405 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4430,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1556 29),Z5773,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3298 120),(R (R Z7480 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7699 u28 28),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),Z4820,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z6196,Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨Z1199,Z5186,Z1199,Z1199⟩,⟨(R u103 Z2024 103),Z6382,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2829 103),(R Z7271 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z406,Z4198,Z406,Z406⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5510,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨Z3037,(R (R Z7424 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4531,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5972 u16 16) u80 80),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2382,Z6806,Z2382,Z2382⟩,⟨Z3331,Z7506,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7758 u64 64),(R u1 Z92 1)⟩,⟨Z1120,Z4863,Z1120,Z1120⟩,⟨Z1855,Z6268,Z1855,Z1855⟩,⟨(R u113 Z2603 113),(R Z7026 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3990,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1235,Z5237,Z1235,Z1235⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6432,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2880 120),Z7318,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4234,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5567,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2239,(R Z6672 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3093 124),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z767,Z4587,Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),(R Z6830 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,(R Z7567 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1146,Z5088,Z1146,Z1146⟩,⟨Z1871,(R (R Z6309 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u120 Z2666 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,⟨Z1316,Z5297,Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z6472,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R Z7342 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4350,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u29 Z1505 29),Z5637,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z6726,Z2273,Z2273⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z926,Z4707,Z926,Z926⟩,⟨Z1762,Z6054,Z1762,Z1762⟩,⟨(R Z2483 u80 80),Z6851,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3530,Z7612,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7660,(R u65 Z21 65)⟩,⟨(R u20 Z995 20),Z4799,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨(R u113 Z2521 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3825,Z244,Z244⟩,⟨Z1179,Z5142,Z1179,Z1179⟩,⟨(R u103 Z2008 103),(R (R Z6344 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R (R Z7191 u16 16) u28 28) u80 80),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2183,Z6544,Z2183,Z2183⟩,⟨(R Z2997 u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4445,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5838,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u109 Z2320 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7718 u28 28),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4828,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z6212,Z1838,Z1838⟩,⟨(R u113 Z2558 113),(R Z6971 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z294,Z3878,Z294,Z294⟩,⟨Z1203,Z5212,Z1203,Z1203⟩,⟨(R u103 Z2028 103),Z6402,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2867 120),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4211,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),Z5516,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2220,Z6614,Z2220,Z2220⟩,⟨(R u124 Z3080 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z716,Z4536,Z716,Z716⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5980,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2394 45),Z6811,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,(R Z7516 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7776,(R u1 Z103 1)⟩,⟨Z1127,Z4888,Z1127,Z1127⟩,⟨Z1859,Z6286,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z7060,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4006,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u120 Z1242 120),Z5246,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2076 120),(R Z6446 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2884 120),Z7323,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z492,Z4252,Z492,Z492⟩,⟨(R u93 Z1493 93),Z5580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2243,Z6692,Z2243,Z2243⟩,⟨(R u124 Z3097 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4655,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6016,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6834 u28 28),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3458,Z7575,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1151,Z5095,Z1151,Z1151⟩,⟨(R u38 Z1927 38),(R (R Z6314 u16 16) u80 80),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2708 113),(R Z7106 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z4047,Z359,Z359⟩,⟨(R Z1330 u28 28),Z5418,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2150,Z6488,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4368,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5710,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2282 124),Z6740,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7466 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4755,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1787 u39 39),Z6062,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2487 u80 80),Z6858,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3538,(R Z7633 u28 28),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7667,(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),Z4806,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1826,Z6170,Z1826,Z1826⟩,⟨(R u49 Z2525 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1186,Z5151,Z1186,Z1186⟩,⟨(R u103 Z2012 103),Z6350,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2817 120),(R (R Z7197 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z395,Z4167,Z395,Z395⟩,⟨(R u27 Z1376 27),Z5468,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2187,Z6552,Z2187,Z2187⟩,⟨(R u27 Z3018 27),(R (R Z7415 u16 16) u80 80),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4468,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1581 93),Z5954,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z7489,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z7734,(R u65 Z65 65)⟩,⟨Z1107,Z4837,Z1107,Z1107⟩,⟨Z1845,(R (R Z6236 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2577 49),(R Z6982 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1209,Z5221,Z1209,Z1209⟩,⟨(R u38 Z2043 38),Z6410,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u120 Z2872 120),(R (R Z7302 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4226,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2225,Z6644,Z2225,Z2225⟩,⟨(R u124 Z3085 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4552,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1654,(R Z5988 u28 28),Z1654,Z1654⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6819,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3395,Z7525,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7807 u64 64),(R u65 Z117 65)⟩,⟨Z1134,Z5058,Z1134,Z1134⟩,⟨Z1863,(R (R Z6296 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z4010,Z340,Z340⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6454,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2888 120),(R Z7331 u64 64),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z504,Z4325,Z504,Z504⟩,⟨(R u93 Z1497 93),Z5603,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2251 12),(R (R Z6716 u16 16) u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3102 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4671,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R Z6028 u64 64),Z1736,Z1736⟩,⟨Z2466,Z6840,Z2466,Z2466⟩,⟨Z3464,(R Z7583 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3769,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1158,Z5104,Z1158,Z1158⟩,⟨(R u38 Z1936 38),(R (R Z6320 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2734,(R Z7117 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z366,Z4124,Z366,Z366⟩,⟨Z1342,Z5425,Z1342,Z1342⟩,⟨(R Z2157 u46 46),(R Z6496 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z2953 62),(R Z7387 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4402,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1529 93),Z5732,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z6756,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,(R (R Z7470 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z936,Z4762,Z936,Z936⟩,⟨(R u103 Z1796 103),Z6076,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2508 113),Z6864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R Z7637 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7684 u64 64),(R u65 Z29 65)⟩,⟨(R (R u20 Z1014 20) u28 28),Z4813,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1830,Z6182,Z1830,Z1830⟩,⟨(R u113 Z2549 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3861,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1195,Z5173,Z1195,Z1195⟩,⟨(R u103 Z2019 103),(R Z6358 u28 28),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7225,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z402,Z4186,Z402,Z402⟩,⟨(R (R u27 Z1383 27) u28 28),Z5493,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨(R u124 Z3028 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5964,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),Z6794,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,Z7742,(R u65 Z69 65)⟩,⟨Z1116,Z4854,Z1116,Z1116⟩,⟨Z1851,Z6248,Z1851,Z1851⟩,⟨(R u49 Z2587 49),(R Z7000 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z306,Z3934,Z306,Z306⟩,⟨(R u20 Z1218 20),Z5229,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6424,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2876 120),Z7310,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u12 Z463 12),Z4230,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1485 93),Z5545,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,⟨(R u124 Z3089 124),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4567,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1658 u80 80),Z5998,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2420 109),Z6823,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3432,Z7550,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨Z1867,(R (R Z6304 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7075 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4024,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z5272,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6462,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2892 120),Z7337,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z508 u76 76),Z4330,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1501 29),Z5612,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2260 12),Z6721,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4689,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1758,(R (R Z6044 u16 16) u80 80),Z1758,Z1758⟩,⟨Z2473,(R Z6847 u64 64),Z2473,Z2473⟩,⟨Z3509,(R Z7604 u64 64),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3793,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1167,Z5114,Z1167,Z1167⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z6326 u16 16) u80 80),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u62 Z2752 62),Z7145,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4138,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1347,Z5433,Z1347,Z1347⟩,⟨(R Z2162 u46 46),(R Z6516 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2970 u60 60),(R (R Z7401 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4420,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R Z1552 u126 126),Z5742,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6767,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3263,(R (R Z7474 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4770,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u103 Z1808 103),Z6084,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z6871,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,Z7643,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7652,(R u1 Z18 1)⟩,⟨(R u20 Z990 20),Z4778,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1819,(R (R Z6112 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z6893,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1173,Z5126,Z1173,Z1173⟩,⟨(R u103 Z2004 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2787,Z7181,Z2787,Z2787⟩⟩,⟨⟨Z382,Z4150,Z382,Z382⟩,⟨Z1355,Z5454,Z1355,Z1355⟩,⟨Z2179,Z6536,Z2179,Z2179⟩,⟨(R u124 Z2987 124),(R (R Z7406 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4431,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1557 29),Z5774,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3299 120),(R (R Z7481 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7704 u28 28) u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4821,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z6206,Z1835,Z1835⟩,⟨(R u113 Z2555 113),(R Z6948 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨(R u103 Z2025 103),Z6384,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2830 103),(R Z7291 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4200,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z5511,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2212,(R Z6600 u64 64),Z2212,Z2212⟩,⟨Z3042,(R (R Z7425 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4532,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5974,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6807 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z7511 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,Z7769,(R u1 Z99 1)⟩,⟨Z1121,Z4867,Z1121,Z1121⟩,⟨Z1856,Z6270,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z3992,Z328,Z328⟩,⟨(R u120 Z1236 120),Z5240,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2073 120),Z6434,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2881 120),(R Z7319 u64 64),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z476,Z4235,Z476,Z476⟩,⟨(R u93 Z1490 93),Z5571,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2240,Z6674,Z2240,Z2240⟩,⟨(R u124 Z3094 124),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4588,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R Z6831 u28 28),Z2435,Z2435⟩,⟨Z3454,Z7570,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3760,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1147,Z5089,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2668 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z4031,Z354,Z354⟩,⟨Z1327,Z5298,Z1327,Z1327⟩,⟨Z2133,Z6474,Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R Z7343 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4351,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,⟨(R u29 Z1506 29),Z5638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2274 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7463 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z927,Z4708,Z927,Z927⟩,⟨(R Z1763 u102 102),Z6056,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2484 u80 80),(R Z6855 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3531,Z7614,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7661,(R u65 Z22 65)⟩,⟨(R u20 Z996 20),Z4800,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1823,Z6152,Z1823,Z1823⟩,⟨Z2522,(R Z6921 u28 28),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1180,Z5143,Z1180,Z1180⟩,⟨(R u103 Z2009 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7194 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z389,Z4163,Z389,Z389⟩,⟨Z1359,Z5463,Z1359,Z1359⟩,⟨Z2184,Z6546,Z2184,Z2184⟩,⟨Z2999,(R (R Z7411 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4451,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1567 29),Z5842,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3309 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R (R Z7722 u28 28) u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4831,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,Z6224,Z1840,Z1840⟩,⟨Z2574,Z6972,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u102 102),Z3879,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1204,Z5215,Z1204,Z1204⟩,⟨(R u103 Z2029 103),Z6404,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2868 120),(R (R Z7297 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4212,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5520,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2222,Z6630,Z2222,Z2222⟩,⟨(R u124 Z3082 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4549,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1637,Z5982,Z1637,Z1637⟩,⟨(R u45 Z2395 45),Z6812,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3390,(R Z7517 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7781 u64 64),(R u1 Z104 1)⟩,⟨Z1128,Z4889,Z1128,Z1128⟩,⟨Z1860,Z6288,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7064,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,⟨(R u120 Z1243 120),Z5258,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2083,(R Z6448 u64 64),Z2083,Z2083⟩,⟨(R u120 Z2885 120),Z7324,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z495,Z4314,Z495,Z495⟩,⟨(R u93 Z1494 93),Z5598,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2246 12),(R Z6708 u64 64),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3098 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6020,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6836 u28 28),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3460,(R Z7577 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3764,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1152,Z5096,Z1152,Z1152⟩,⟨(R u38 Z1928 38),(R (R Z6316 u16 16) u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2713 113),(R Z7107 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z4048,Z360,Z360⟩,⟨Z1335,Z5420,Z1335,Z1335⟩,⟨Z2151,(R Z6490 u64 64),Z2151,Z2151⟩,⟨Z2942,Z7380,Z2942,Z2942⟩⟩,⟨⟨(R u27 Z531 27),Z4380,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5711,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u124 Z2285 124),Z6742,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4757,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),Z6066,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2505 49),Z6859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3540,(R Z7634 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7669,(R u65 Z26 65)⟩,⟨(R u20 Z1005 20),Z4807,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1827,Z6172,Z1827,Z1827⟩,⟨(R u49 Z2526 49),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3848,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1190,Z5152,Z1190,Z1190⟩,⟨(R u103 Z2013 103),Z6352,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2818 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z398,Z4170,Z398,Z398⟩,⟨(R u27 Z1380 27),Z5472,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2188,Z6556,Z2188,Z2188⟩,⟨(R u27 Z3019 27),(R (R Z7416 u16 16) u80 80),(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4515,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z5956,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7490 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,Z7735,(R u65 Z66 65)⟩,⟨Z1108,Z4849,Z1108,Z1108⟩,⟨Z1846,Z6238,Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R Z6984 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3883,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1212 20),Z5224,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u38 Z2045 38),Z6412,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u120 Z2873 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z455,Z4227,Z455,Z455⟩,⟨(R u29 Z1478 29),Z5537,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2229,Z6648,Z2229,Z2229⟩,⟨(R u124 Z3086 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z722,Z4562,Z722,Z722⟩,⟨(R Z1655 u80 80),Z5990,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2411 109),Z6820,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3397,Z7529,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7836 u64 64),(R u65 Z118 65)⟩,⟨Z1136,Z5059,Z1136,Z1136⟩,⟨Z1864,(R (R Z6298 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2626,(R (R (R Z7071 u16 16) u28 28) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z341 103),Z4011,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5267,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2096 45),Z6456,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2889 120),(R Z7332 u28 28),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z505,Z4326,Z505,Z505⟩,⟨(R u93 Z1498 93),Z5607,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨(R u124 Z3103 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4672,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z6030,Z1752,Z1752⟩,⟨Z2467,Z6841,Z2467,Z2467⟩,⟨Z3465,(R (R Z7587 u28 28) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3771,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1160,Z5105,Z1160,Z1160⟩,⟨(R u38 Z1937 38),(R (R Z6321 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u38 Z2742 38) 62),(R Z7120 u28 28),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨Z369,Z4130,Z369,Z369⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨(R Z2158 u46 46),(R Z6500 u28 28),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u62 Z2963 62),(R (R Z7398 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z560 u76 76),Z4403,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),Z5733,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),(R Z6763 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3259,(R (R Z7471 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z4763,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R u103 Z1797 103),Z6078,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2509 113),(R Z6868 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,(R Z7638 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7688 u28 28),(R u65 Z30 65)⟩,⟨Z1042,Z4815,Z1042,Z1042⟩,⟨Z1831,Z6184,Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨Z1196,Z5177,Z1196,Z1196⟩,⟨(R u103 Z2021 103),Z6362,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2822 120),(R Z7227 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4187,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R u27 Z1384 27) u28 28),Z5494,(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨Z2199,(R Z6568 u64 64),Z2199,Z2199⟩,⟨(R u124 Z3030 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z671,Z4528,Z671,Z671⟩,⟨(R u93 Z1595 93),Z5966,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),(R Z6795 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,(R Z7500 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z7743,(R u65 Z70 65)⟩,⟨Z1117,Z4858,Z1117,Z1117⟩,⟨Z1852,Z6254,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z7011,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3978,Z308,Z308⟩,⟨Z1229,Z5230,Z1229,Z1229⟩,⟨(R u103 Z2063 103),Z6426,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2877 120),Z7313,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z465,Z4231,Z465,Z465⟩,⟨(R u93 Z1486 93),Z5546,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,⟨(R u124 Z3090 124),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨(R u109 Z2421 109),Z6826,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3433,Z7555,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,Z5067,Z1143,Z1143⟩,⟨Z1868,(R (R (R Z6305 u16 16) u28 28) u80 80),Z1868,Z1868⟩,⟨(R u120 Z2660 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4025,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z5276,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z6466,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7339,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4332,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1502 29),Z5616,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,Z6723,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7459 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4691,Z883,Z883⟩,⟨(R Z1759 u102 102),Z6046,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2475,Z6848,Z2475,Z2475⟩,⟨Z3512,Z7606,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3794,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1169,Z5116,Z1169,Z1169⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6328 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 (R u38 Z2754 38) 62),Z7148,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4140,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨Z2170,(R Z6520 u28 28),Z2170,Z2170⟩,⟨(R u124 Z2975 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4426,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6771,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7477 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4771,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u103 Z1809 103),Z6086,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3574,Z7644,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37618 ok37618)
