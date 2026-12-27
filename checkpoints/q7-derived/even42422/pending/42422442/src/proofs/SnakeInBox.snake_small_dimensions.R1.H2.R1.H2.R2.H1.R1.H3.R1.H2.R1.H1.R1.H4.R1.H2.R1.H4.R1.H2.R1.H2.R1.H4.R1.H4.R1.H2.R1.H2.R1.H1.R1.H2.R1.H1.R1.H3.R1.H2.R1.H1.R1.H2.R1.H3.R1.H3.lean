import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 7822131135164449013776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1130534362850115672) (lf 7852564517) (lf 7852564517))) (node (node (lf 7305658333200028598407) (lf 774698305241579536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 9297942723055982067736) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929432590) (lf 828747552983023628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 118756651761676) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 1135014319085289502) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447573) (lf 7896125284738862252062) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1269808) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 10066722838) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 112163272900684) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 864786791201767470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1024093) (lf 138004279394352) (lf 1024093) (lf 1024093)) (node (lf 3522845) (lf 13288210502) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9297942718657935556624) (lf 11611185285) (lf 11611185285)) (node (lf 15638143173) (lf 14362001486) (lf 15638143173) (lf 15638143173)) (node (lf 7047274535) (lf 1130538762373087342) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 1134996725959720976) (lf 10268778629) (lf 10268778629)) (node (lf 26941189349415) (lf 9298077831044803428376) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916691) (lf 698140415144149006) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1062926485121794060) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 13087637548) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819308695) (lf 138549069316126) (lf 12819308695) (lf 12819308695)) (node (lf 6510288983) (lf 2097307) (lf 6510288983) (lf 6510288983)) (node (lf 210014103650366) (lf 11006246948) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14429642899) (lf 117653516173379) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 8265105211006091182126) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 1071957876786708536) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 134154915053656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 954842291477528592) (lf 15503515783) (lf 15503515783)) (node (lf 1053954476615417994) (lf 698136016694919176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 954852741401444376) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 6420241643651337650206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 698140415546802196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 17181032462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 13087653934) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 7527136367765052981292) (lf 4362543157) (lf 4362543157)) (node (lf 15101272217) (lf 91269867372582) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 129753513033766) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846089) (lf 1008923977362178134) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568176) (lf 9298077846437966217268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942040) (lf 1130533261996294212) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 1153055656032239652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 127555698196616) (lf 6420241640352802766872) (lf 127555698196616) (lf 127555698196616)) (node (lf 990904631520952460) (lf 1062934733338279944) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478765) (lf 135249057988616) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774698310208405636) (lf 864780749256523806) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 7084360459103108497438) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1098963531162615828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 129752305074196) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425477) (lf 1135006073083625524) (lf 5704425477) (lf 5704425477)) (node (lf 1414164371881738282) (lf 7896161321232462676012) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 108863999754296) (lf 3375377) (lf 3375377))) (node (node (lf 156134677839884) (lf 5829855753602429288464) (lf 156134677839884) (lf 156134677839884)) (node (lf 614467) (lf 7822338327135587500096) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 1062957271447371844) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 352291) (lf 7084324422609508073488) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 13690847308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 1130533264412213352) (lf 15638241477) (lf 15638241477))) (node (node (lf 9739988966106397196292) (lf 864780748316999696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 9297969744653746339864) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 85221547048972) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 135249326424076) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938911371) (lf 810742495423397932) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 963857187447881758) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 16845930564) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585126035516) (lf 10066984982) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 47830433718279) (lf 1008918477656555596) (lf 47830433718279) (lf 47830433718279)) (node (lf 532541) (lf 9298023799943902789678) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 134150821412912) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 130855172161606) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 7822230214356251344912) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557845958852) (lf 16912449614) (lf 127557845958852) (lf 127557845958852)) (node (lf 7986798663) (lf 140753998405750) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187977) (lf 878288798956634136) (lf 1187977) (lf 1187977)) (node (lf 61026049810447) (lf 10201186328) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929188018558074372242) (lf 85221681004558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 1153051256375050252) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 864786790262095907) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577405079) (lf 7822203208151649861676) (lf 16577405079) (lf 16577405079)) (node (lf 53332287332377) (lf 828752501791981604) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249042624) (lf 118758262374436) (lf 17249042624) (lf 17249042624))) (node (node (lf 14429642887) (lf 639043) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 9298167915131978907694) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 135255500439656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 9298113855443775946768) (lf 11208532105) (lf 11208532105)) (node (lf 59928551710733) (lf 738675560167014408) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908965) (lf 7969669054559328321544) (lf 1908965) (lf 1908965))) (node (node (lf 3020038157) (lf 1008895936929988632) (lf 3020038157) (lf 3020038157)) (node (lf 35737416622097) (lf 774706002561171486) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530437) (lf 738675560972320788) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980596) (lf 675621311187435540) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 1515701) (lf 8265006130714777223212) (lf 1515701) (lf 1515701)) (node (lf 761931) (lf 882796796832153638) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 12348489776) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462613) (lf 1135024764781297750) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047669808) (lf 1135006070466002996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 140748629082150) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 774702704026288152) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 1107970729612066824) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 7969822176946659196936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 918841536971112478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 7896017198347805163550) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 747682760361295894) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913337) (lf 17181081620) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235091) (lf 107215269249088) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 8265105209906579554348) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 130854232637496) (lf 3162391) (lf 3162391))) (node (node (lf 1279072875734794252) (lf 7084234350616960499728) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1663171) (lf 954868679756595264) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1130538759688732742) (lf 1925283) (lf 1925283)) (node (lf 3293515) (lf 1062958370958999622) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 8265105227498765598796) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188963496839159812) (lf 89619861979152) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130304812884109) (lf 7896071238244798824472) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513254010252525584) (lf 1071941932861472780) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 131407344877742) (lf 76971183046668) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 918841537910636588) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 8265096195010743402526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 2056272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224653533) (lf 130851950936086) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10256777031044682629126) (lf 13691805772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 112161863598126) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130511270958104632) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 14496235600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 1324083581831888902) (lf 864770298527350800) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 127557845958792) (lf 123159530176596) (lf 127557845958792) (lf 127557845958792)) (node (lf 16577798375) (lf 81372987424776) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 878300893584719896) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 116558433779736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 85221681266702) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 107761669537806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035389090457605750796) (lf 918841538044854318) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 855785096216887446) (lf 7084360466799689891884) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384981) (lf 972867689868099620) (lf 14564384981) (lf 14564384981)) (node (lf 141304157438144) (lf 134151425392676) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301653) (lf 963886874261880899) (lf 31337759301653) (lf 31337759301653)) (node (lf 516127) (lf 7822284277342989189172) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 1130512371275055172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178801) (lf 135255768875116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 6420178589958019465240) (lf 12416491657) (lf 12416491657)) (node (lf 59928551661581) (lf 828747552714588168) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 101164197019656) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 13087473688) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 828747553519894548) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 91269397528596) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3556941843) (lf 954862087988478004) (lf 3556941843) (lf 3556941843)) (node (lf 1515673) (lf 7822338316140471222316) (lf 1515673) (lf 1515673)) (node (lf 1827037) (lf 91269867634726) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 14496235568) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 15033720928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 9298113875234985246772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 108862053679174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 129749620490288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 94568200896536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806735) (lf 698136016963354636) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 8707529812508821061644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 864777995108745246) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 85222218137622) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597337) (lf 9002839851673342902292) (lf 7852597337) (lf 7852597337))) (node (node (lf 117110136316053) (lf 1008913531800387648) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564827) (lf 9298167914032467279916) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 107762541953072) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 13153992772) (lf 3408153) (lf 3408153))) (node (node (lf 1288081174635470862) (lf 7895891089861657165840) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11953868503918561476612) (lf 1135012667535769664) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315726437) (lf 127553751547984) (lf 7315726437) (lf 7315726437)) (node (lf 3539277) (lf 1099005860212703312) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 7527055287578597376016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277897) (lf 963886874261880910) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 1130534364192292972) (lf 1892455) (lf 1892455))) (node (node (lf 1122439) (lf 954870333050617872) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674252) (lf 918817892102406168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1107970729880502284) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1153029266142167052) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 963864884028997667) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 117658348077086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 15838961772) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 972859988790083606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268893319) (lf 116559171977294) (lf 10268893319) (lf 10268893319)) (node (lf 12953559221) (lf 11677581358) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 138001057972280) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 16509747280) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 1433767) (lf 9298023783451228373008) (lf 1433767) (lf 1433767)) (node (lf 99740291179273090748661770) (lf 9298167937122211463254) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 918817891968114712) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 9298122867041077215256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 1071941932995690510) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 127552879132686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731948684) (lf 1008913530592428078) (lf 9731948684) (lf 9731948684)) (node (lf 1107989974287171734) (lf 7896017206044386557996) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564384921) (lf 1098968479434702884) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846103) (lf 14227767363) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564847) (lf 9298023803242437673012) (lf 1564847) (lf 1564847)) (node (lf 141302345490649) (lf 1130522266879852612) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195187) (lf 135256305746036) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 7822131139562495524888) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871693) (lf 85221278613512) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 118756383326216) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 878296495940796446) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 783713201815928862) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 85222083919892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974935) (lf 108861583835156) (lf 974935) (lf 974935))) (node (node (lf 5704458261) (lf 1008905283517022260) (lf 5704458261) (lf 5704458261)) (node (lf 12953526425) (lf 963864884029276204) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1044926383417786406) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 16375513136) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850651272) (lf 1135030264486920288) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441906360) (lf 123157382692916) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 1130531063107223622) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1153055657374416952) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 783709903281045528) (lf 26941055082509) (lf 26941055082509)) (node (lf 61029271330887) (lf 16845471756) (lf 61029271330887) (lf 61029271330887)) (node (lf 1067481769849749676) (lf 101164465455116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789794823) (lf 10603749406) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1098963531296833558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862825560) (lf 9002983966861419020308) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 954862087250813074) (lf 13087801408) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2056371) (lf 7896017207143898185774) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 10402529328) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 130855037943876) (lf 3391773) (lf 3391773))) (node (node (lf 855771350710796430) (lf 6641539514444890226704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295867589) (lf 9298113881832055013440) (lf 14295867589) (lf 14295867589)) (node (lf 7852630117) (lf 135250333057104) (lf 7852630117) (lf 7852630117)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 86871082516496) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1130537661385048152) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122313) (lf 878296495001272336) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 7084360455804573614104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 882790748511567884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 127552744914956) (lf 7449960527) (lf 7449960527))) (node (node (lf 87420906365063) (lf 783720904101576748) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859493557) (lf 112160789856286) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 2056240) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056427) (lf 101165136543766) (lf 2056427) (lf 2056427))) (node (node (lf 17044108140563) (lf 954875284275494988) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548349) (lf 7896071250339426730030) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 129752774836272) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 118760544075846) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 7084360451406527102992) (lf 15369347237) (lf 15369347237)) (node (lf 14564237449) (lf 1135024762163740750) (lf 14564237449) (lf 14564237449)) (node (lf 7986864231) (lf 140753461534830) (lf 7986864231) (lf 7986864231))) (node (node (lf 1122437) (lf 1134986279256612880) (lf 1122437) (lf 1122437)) (node (lf 26941189316623) (lf 954846689524039704) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 10403037198) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1071933684510752780) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 1135001675037114412) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577454265) (lf 6641611587432091074604) (lf 16577454265) (lf 16577454265)) (node (lf 53332287348761) (lf 2097403) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720439936224313406) (lf 107763145932836) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10671546503) (lf 117660831105102) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 117659421818926) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 1130534360702631992) (lf 778271) (lf 778271)) (node (lf 3375405) (lf 135254426697816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 9664315408) (lf 11745419399) (lf 11745419399)) (node (lf 1679437) (lf 698139315229851656) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 675614714117668872) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 954846689523949592) (lf 1140957195) (lf 1140957195)) (node (lf 8781505959233624260750) (lf 6641602572536254922782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 1130485979774369812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664330421) (lf 78070694674446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659219) (lf 1135002774548742190) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 864785691690139692) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638552) (lf 137999849750566) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988180) (lf 14362001443) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806208975238779568176) (lf 963869282075787316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668572) (lf 1071964473856475204) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506491) (lf 972868784883367974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1071941932593037320) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792429613) (lf 17180983304) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918813498284261508) (lf 864777994370547742) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579221) (lf 7527082316872943042590) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 1130537656821645332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259798) (lf 130851816718356) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5704687637) (lf 1135014320561684532) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 8265096202707324796972) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1098969578946330662) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 12348686392) (lf 3408145) (lf 3408145))) (node (node (lf 156136825323532) (lf 6346364587667236257808) (lf 156136825323532) (lf 156136825323532)) (node (lf 680003) (lf 8265060184905422045248) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1098987171132375110) (lf 1892515) (lf 1892515)) (node (lf 3227975) (lf 1071964470836330564) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 417827) (lf 7527046280379342618640) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 1135019264605536332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241445) (lf 1071984265065775208) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188959098322862084) (lf 864770297789153296) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 7527136356769936703512) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395921) (lf 972862741059141644) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503516619794991923246) (lf 17181016076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 1008893184392675358) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976533143) (lf 13288824902) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088509751603462204) (lf 118757322850326) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 47830836371475) (lf 1008918479804039244) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 7822338317239982850094) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 138005084799024) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 134153707094086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 98965710602256) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760544960648) (lf 8265105231896812109908) (lf 118760544960648) (lf 118760544960648)) (node (lf 7986798631) (lf 76974940848136) (lf 7986798631) (lf 7986798631))) (node (node (lf 1253513) (lf 774708756306296856) (lf 1253513) (lf 1253513)) (node (lf 61026049777679) (lf 1134990677303214104) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 828747553117241358) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 91268994875406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 864786796906020910) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577355927) (lf 7895990184446622285868) (lf 16577355927) (lf 16577355927)) (node (lf 5973385241) (lf 882795697320525860) (lf 5973385241) (lf 5973385241)) (node (lf 141304157438144) (lf 127554355527716) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7895918115861830975622) (lf 1597518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532543) (lf 138550143057966) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 140749837656120) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 17181769832) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 117657408552976) (lf 15637733541) (lf 15637733541)) (node (lf 59928820162629) (lf 747682759421771784) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 90169080578056) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167521805) (lf 1008913529116033048) (lf 5167521805) (lf 5167521805)) (node (lf 35737416605713) (lf 7822194193255813709854) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530389) (lf 747682760227078164) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 6789077440436839301140) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7748434236364146507923) (lf 878307492533633076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 105564659515436) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 1130511269750145062) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 13153894448) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507029) (lf 1135024762163740739) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187618913452080) (lf 7896161325630509187124) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876645) (lf 1107993270875504708) (lf 876645) (lf 876645)) (node (lf 3408193) (lf 108857020432432) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139655) (lf 1130538755527983112) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639725) (lf 78074720927756) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401540) (lf 89620801503262) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 882790749182656534) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 972858889278455828) (lf 7986815065) (lf 7986815065))) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 117659287601196) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 140748629696550) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 135252279214136) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 7526956208386795044880) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 963875879145553984) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 140750777180230) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 1062968266563715152) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 9297933711458680799248) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 117661435084876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1108013062084804712) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 79170072240144) (lf 84122371432583) (lf 84122371432583)) (node (lf 846771849111306380) (lf 8265006119719660945432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791076880) (lf 1130534357749841932) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040935598) (lf 972854491231944716) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206245908618) (lf 94568939372588) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 116558836432926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 14496784472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653501) (lf 135249997512726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893331) (lf 1135019267223158860) (lf 10268893331) (lf 10268893331)) (node (lf 499757) (lf 954858784151945262) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 891813891691561016) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 15570108496) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368627269666) (lf 7822284257551779889168) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 127557845942408) (lf 9298167936022699835476) (lf 127557845942408) (lf 127557845942408)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 864780748853870616) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 9298113859841822457880) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158293) (lf 972862741193359374) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 108861181181966) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724190736521) (lf 95668451000366) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270054) (lf 7527082324569524437036) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441764505) (lf 1044925283906158628) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 135250937036836) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 963886881576763476) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 7896071253637961613364) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 107762542051396) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 17181802604) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 15637880997) (lf 6641539518842936737816) (lf 15637880997) (lf 15637880997)) (node (lf 100344237589254090412032012) (lf 882790748243132424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 107761266884616) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 1134996726496591896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 9297933719155262193694) (lf 3557187603) (lf 3557187603)) (node (lf 119311307415701) (lf 882790749048438804) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 9932505108) (lf 2023543) (lf 2023543))) (node (node (lf 5704425491) (lf 963869287243235380) (lf 5704425491) (lf 5704425491)) (node (lf 12953526453) (lf 7896125292435443646508) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 137999850012710) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 15570108464) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850667668) (lf 15033172035) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620231151800) (lf 8265105214304626065460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 138001997496390) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 130849266335792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 9297933715856727310360) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 698139315498287116) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 90169349013516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863553039) (lf 954849988058832926) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 7822284265248361283614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 9002893894868871446548) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 138550008840236) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 138001863180336) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 118760409858116) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777367054) (lf 83572547584016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940561512599404548) (lf 7896161332227578953792) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 138004547862608) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 1071986461069115472) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 783705505234534416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638143175) (lf 14227767374) (lf 15638143175) (lf 15638143175)) (node (lf 7449944167) (lf 1130537662727225452) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 1008913528579162128) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709974640019669132) (lf 7896125281440327368728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102158438002440724053245970) (lf 1130538755796418572) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 891789697402585100) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 1008900885470511148) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416606375) (lf 9298122870339612098590) (lf 12416606375) (lf 12416606375)) (node (lf 53332287348821) (lf 15973179502) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 7969822184643240591382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429659287) (lf 116553870327875) (lf 14429659287) (lf 14429659287)) (node (lf 12953559213) (lf 7896161322331974303790) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 972878684984377400) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 2097232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 918813494055895056) (lf 11745419399) (lf 11745419399)) (node (lf 15772262603) (lf 138552827412566) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 7969660047360073564168) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 918841536568459288) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 123155503644696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 129751902421006) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731948680) (lf 11677319203) (lf 9731948680) (lf 9731948680)) (node (lf 1107989973884518550) (lf 8264952087519248678956) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101272277) (lf 1130537657895387172) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 108862791794726) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 14228676692) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 918833285265195060) (lf 1564831) (lf 1564831)) (node (lf 141302345474265) (lf 1044942876092203076) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 17181868148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 127555698213028) (lf 7895918115857467949080) (lf 127555698213028) (lf 127555698213028)) (node (lf 121509793800333) (lf 972862740790706184) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 878297595452440606) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 972862741596012564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798679) (lf 9932767252) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074117) (lf 1008913530995081268) (lf 46730922074117) (lf 46730922074117)) (node (lf 516157) (lf 1008900880974069804) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1130531060959739942) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 16509747248) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 9298167918430513791028) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1062958374113345606) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 9076689904751377694788) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 711647910458277904) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7895990173451506008088) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 738675560435449868) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 107761535320076) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025331) (lf 9298023791147809767454) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215052822) (lf 11007123492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862694456) (lf 1153055654958497812) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7822230218758660702340) (lf 1135012667535654947) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 16844980272) (lf 761941) (lf 761941)) (node (lf 3440925) (lf 134153572876356) (lf 3440925) (lf 3440925))) (node (node (lf 999886538786652302) (lf 7084261372214724771856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369609413) (lf 8265105220901695832128) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 1130531064315183192) (lf 7315693637) (lf 7315693637)) (lf 3211601))))) (node (node (node (node (node (lf 90119) (lf 3342675) (lf 90119) (lf 90119)) (node (lf 303139) (lf 9297870661063897497616) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1130538760896692312) (lf 15906709733) (lf 15906709733))) (node (node (lf 13745036271623) (lf 783715955024183312) (lf 13745036271623) (lf 13745036271623)) (node (lf 95119232770189) (lf 7527082313574408159256) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1130511268005314572) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 129751768203276) (lf 7449927759) (lf 7449927759))) (node (node (lf 96216999387271) (lf 878297596391964716) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 9298077834343338311710) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 107762206408726) (lf 2072701) (lf 2072701))) (node (node (lf 17044108140551) (lf 963882476215304259) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 130852286480432) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 127556637229126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 7527082309176361648144) (lf 12148056197) (lf 12148056197)) (node (lf 15637979273) (lf 15033172046) (lf 15637979273) (lf 15637979273)) (node (lf 7449927751) (lf 1130538762775740532) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268844169) (lf 734173610880778264) (lf 10268844169) (lf 10268844169)) (node (lf 61026184060967) (lf 963853888912998424) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8707836057283482812428) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398543) (lf 1135014320024813612) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416508055) (lf 7527055302971760164908) (lf 12416508055) (lf 12416508055)) (node (lf 5973401625) (lf 747687708499165220) (lf 5973401625) (lf 5973401625)) (node (lf 141304224555201) (lf 108862657576996) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118208171532423) (lf 123158389325902) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 9298122879135705120814) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1098979474550980664) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 17181638744) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1134986279256702992) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 1130485978969063432) (lf 44535388921925) (lf 44535388921925)) (node (lf 197919140266084) (lf 6789077433839769534472) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3020005387) (lf 954870333587488792) (lf 3020005387) (lf 3020005387)) (node (lf 35737416622125) (lf 7084324430306089467934) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 10403086356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134705544077493) (lf 1071934784022118414) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013707411) (lf 1135002771931029550) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 7822284272944942678060) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 828753601303609382) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 135251071254566) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560971784) (lf 14362001475) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702584) (lf 1008905279020580916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668568) (lf 1130534361507938372) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522875) (lf 1062940778772955174) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 7084324427007554584600) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 1098963530357309448) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 7305658325498614562824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 878307491057238046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864371) (lf 810734799580200990) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1130538756333289492) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 134150351650836) (lf 7986913385) (lf 7986913385))) (node (node (lf 83418980840614172431630340) (lf 105558351282211) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 118759604551736) (lf 3457297) (lf 3457297))) (node (node (lf 156136825651220) (lf 6420151563962208682000) (lf 156136825651220) (lf 156136825651220)) (node (lf 1614019) (lf 112163071557696) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1130537660177088582) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 1098986069003206724) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 774698305979777040) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 8265096220299510841420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 1130534363923857512) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188963496369373188) (lf 878307490117713936) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 864774696573861912) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076940) (lf 1044920335097200652) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040935654) (lf 9002749775282748817420) (lf 16040935654) (lf 16040935654))) (node (node (lf 6420178585566483398790) (lf 878307491996762156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 10603839518) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 16845946950) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 127553416003606) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10256524826167014998022) (lf 13690830883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094074925) (lf 7896125293534955274286) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 138005219033136) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 135253218738246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556637982856) (lf 117661971955796) (lf 127556637982856) (lf 127556637982856)) (node (lf 6912794663) (lf 9076428662987640897544) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 783709901133471768) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 7896161310237346398232) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972369429) (lf 882790748645785614) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 9529851918) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 864786790463569966) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577454231) (lf 8264925065921484406828) (lf 16577454231) (lf 16577454231)) (node (lf 6510288921) (lf 891802896575283236) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 129753378816036) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1253401) (lf 138546787237955) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 140754334187576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 130857722298476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 15637880999) (lf 123154966773776) (lf 15637880999) (lf 15637880999)) (node (lf 44535388872717) (lf 1130494775062216712) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 91268592222216) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217707533) (lf 10200834072) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215908654132681342992) (lf 7895981169550786134046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134704470319301) (lf 85222083657748) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 7969669061156398088212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1220629) (lf 918841538447507508) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 9298023798844391161900) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 891803996086911014) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 13288128560) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 1135024766928781398) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197728441) (lf 8265096207105371308084) (lf 141300197728441) (lf 141300197728441)) (node (lf 827427) (lf 1130538759554515012) (lf 827427) (lf 827427)) (node (lf 3440961) (lf 118753162035248) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 7895981166252251250712) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 140747891343368) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 81373255860236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 86866653634590) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1130511268676403222) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 1098959680723877908) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516071190661) (lf 963875884313002048) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564851) (lf 9298122878036193493036) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 140754334040102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227927) (lf 17181376568) (lf 3227927) (lf 3227927))) (node (node (lf 1288063580368977934) (lf 684626313432203280) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1613893) (lf 1008911876090347584) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 118757658394704) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 1071975465952673872) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 6641611572038928285712) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 123158993305676) (lf 14564253893) (lf 14564253893)) (node (lf 16443547813) (lf 1130538761970434152) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 107212048023568) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674276) (lf 105563317338136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256791060496) (lf 1098963530625744908) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040902830) (lf 1098955282677366796) (lf 16040902830) (lf 16040902830))) (node (node (lf 783713206245908614) (lf 107213927071788) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 9298113863140357341214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 15570526312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 17181098006) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671562903) (lf 1135019264605519939) (lf 10671562903) (lf 10671562903)) (node (lf 8389107757) (lf 963865983540903982) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1130512370469748792) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 15838576720) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 138552693194836) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 666607514862911496) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 864774695835664408) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 8265105198911463276568) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 1044920335231418382) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 9530114062) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724123619464) (lf 107214061289518) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287270038) (lf 810742496161595436) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272279) (lf 1062939682415673380) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 17181212708) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 138001863278660) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 135255903092846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 7526983234382605828120) (lf 15637717129) (lf 15637717129)) (node (lf 100344827939109294114947084) (lf 891797947497889800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 108860778528776) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 1134990677303123992) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289920812058490978322) (lf 7084333437505344225310) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704738771093) (lf 1130511268542185492) (lf 134704738771093) (lf 134704738771093)) (node (lf 974963) (lf 101165002326036) (lf 974963) (lf 974963))) (node (node (lf 1677893637) (lf 963869282075697204) (lf 1677893637) (lf 1677893637)) (node (lf 106115288703129) (lf 112161729380396) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 972868789379727398) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 15838576688) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441922748) (lf 117659824472116) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 1130522267014070342) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 140753461166128) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 98966985793588) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131661) (lf 7084333434206809341976) (lf 26941055131661) (lf 26941055131661)) (node (lf 43435743043599) (lf 698140415009931276) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598604) (lf 91268860657676) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43432789794827) (lf 963857187447791646) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 7896071241543333707806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 1130531059885998102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 9002902902068126203924) (lf 7852466233) (lf 7852466233))) (node (node (lf 810731505810817156) (lf 12886237248) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466539) (lf 810743595673223214) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 108862053597232) (lf 794717) (lf 794717)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073))) (node (node (lf 105014031999119) (lf 9297843639466133225488) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565910645915652) (lf 8265096213702441074752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 130852286480464) (lf 7047258181) (lf 7047258181)) (node (lf 3457359) (lf 1153052360986968152) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 7822203192758487072784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564253833) (lf 1135023662652096590) (lf 14564253833) (lf 14564253833)) (node (lf 7986815079) (lf 1099009161364930670) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907717) (lf 10939924496) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763625100) (lf 8265060162915189489688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 140747891376140) (lf 14430150867) (lf 14430150867)) (node (lf 7986896979) (lf 972854491232206860) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175854093) (lf 1008913530458210348) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416606359) (lf 123155906297886) (lf 12416606359) (lf 12416606359)) (node (lf 5973401685) (lf 16846323828) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 140747555340310) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671546515) (lf 116561319460942) (lf 10671546515) (lf 10671546515)) (node (lf 16980123837) (lf 8265096203806836424750) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 1130522266074546232) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 129756868477016) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 1368199) (lf 112159850332176) (lf 1368199) (lf 1368199)) (node (lf 13758980235) (lf 138553498501216) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 9076464691784659927048) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 83568118751256) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 9298167903037351002136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 1098963530759962638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576181) (lf 130851414065166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731932296) (lf 11678277678) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 1107975678689460260) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260675) (lf 11140726822) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 1135023665269669972) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 1130531062973005892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424565) (lf 17181884534) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 127554490237064) (lf 8264852997332330070040) (lf 127554490237064) (lf 127554490237064)) (node (lf 130305886822541) (lf 1044920334828765192) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 810737553727979550) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 8264925058224903012382) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834406036) (lf 1130531059751780372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 118757188632596) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 12080021539) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 11543363628) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1062940781927301158) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 2097200) (lf 3162383) (lf 3162383))) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 138550545711156) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 972885277557784644) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 878288798419763216) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 8264925054926368129048) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 747682759690207244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 108861046964236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81605370723237347941498886) (lf 1134996726899245086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 918821190637289502) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 11141341222) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693417238545760312) (lf 90170020102166) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954862087049461892) (lf 1135012670153392192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 138003205521456) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 135253084520516) (lf 3473693) (lf 3473693))) (node (node (lf 999903581552459926) (lf 7526983229984559317008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13758931077) (lf 117660629778496) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 1130533263338471512) (lf 7315693605) (lf 7315693605)) (lf 3244369))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 319523) (lf 6641602564839673528336) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 954875276826361932) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 1062977065811017832) (lf 16443580645) (lf 16443580645))) (node (node (lf 9739988966106397196292) (lf 878297594512916496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 98966247473176) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 891797947766325260) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 134149814779916) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 954849988058923038) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 13154607172) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585662906428) (lf 108861718052886) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 47830836387863) (lf 963882483530252364) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 105564793733166) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 138004682096688) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 129755660517446) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 810727102998806544) (lf 15369412773) (lf 15369412773)) (node (lf 15638143113) (lf 1135030259721961550) (lf 15638143113) (lf 15638143113)) (node (lf 7449927719) (lf 140754334679156) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268844169) (lf 711652308504789016) (lf 10268844169) (lf 10268844169)) (node (lf 61026184060943) (lf 1008889885857792024) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 747682759824424974) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1153040261258608652) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 810743601377476654) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577405095) (lf 783720898397323308) (lf 16577405095) (lf 16577405095)) (node (lf 6510288981) (lf 90170355744804) (lf 6510288981) (lf 6510288981)) (node (lf 17249042656) (lf 11006509092) (lf 17249042656) (lf 17249042656))) (node (node (lf 14429708439) (lf 639011) (lf 14429708439) (lf 14429708439)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1130537659237564472) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 129757942218856) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 116557896908816) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 10402988040) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908967) (lf 7305586267904576503816) (lf 1908967) (lf 1908967))) (node (node (lf 5167489035) (lf 963853888912908312) (lf 5167489035) (lf 5167489035)) (node (lf 26941189365777) (lf 7527046288075924013086) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400518164) (lf 16845537300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980628) (lf 82473304375316) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 7896071249239915102252) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 1130504672680280102) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 17181229094) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 12080234548) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 140752589652184) (lf 1098986071620747332) (lf 140752589652184) (lf 140752589652184)) (node (lf 3350935) (lf 1107976775717748774) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 7527046284777389129752) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1130537656016338952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 972852292208689160) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891648401546) (lf 918821190502998046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 7822230222052832739358) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 738675561106538518) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986913369) (lf 135249863294996) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190675) (lf 105558351306816) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 9298113870836938735660) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1107976778201088038) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 129754720993336) (lf 3277077) (lf 3277077))) (node (node (lf 156136825651212) (lf 6641512492847125954576) (lf 156136825651212) (lf 156136825651212)) (node (lf 1630403) (lf 9298077853035035983936) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1107994370387132486) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 140750642348100) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 116561923440716) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1099005862830047336) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188963496839159814) (lf 918841536031588368) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 1062934733606715404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407344877742) (lf 747674509326467084) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 918828892922937388) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 1134993975838097438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 1269840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 129752439291926) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10256777027746147745798) (lf 13690830915) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499765) (lf 8265060175009817395246) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 882806692436803640) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 17181491270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 7527136352371890192400) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 9298122900026426048596) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040927463) (lf 5534689829625983565832) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 8265096191712208519192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 891797947900542990) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566579) (lf 101164599672846) (lf 8389566579) (lf 8389566579))) (node (node (lf 10035244958226898321416) (lf 878307492130979886) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16577257623) (lf 95669054717996) (lf 16577257623) (lf 16577257623)) (node (lf 123709622509781) (lf 1130512369127571492) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248813248) (lf 130852890460196) (lf 17248813248) (lf 17248813248))) (node (node (lf 13745439023113) (lf 138551552344142) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 864790089736650804) (lf 516143) (lf 516143)) (node (lf 12986944728738600517712) (lf 891820488761327684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506479) (lf 134156257230956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 138548129792016) (lf 15637733513) (lf 15637733513)) (node (lf 59928820162573) (lf 85221278351368) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 9127198728) (lf 7449960523) (lf 7449960523))) (node (node (lf 5167489029) (lf 10939990040) (lf 5167489029) (lf 5167489029)) (node (lf 1369121227842879504) (lf 8264916051025648255006) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237781) (lf 137998641790996) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298262528114529304756) (lf 90169885884436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677893651) (lf 98961281540148) (lf 1677893651) (lf 1677893651)) (node (lf 12953526425) (lf 918828887218683948) (lf 12953526425) (lf 12953526425)) (node (lf 1558297154291384394) (lf 1130512369261789222) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3178761) (lf 655408) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 116560312827956) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 140750642962500) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 127550328799280) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 8264916047727113371672) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 140754333794312) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603766799) (lf 107212987547678) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 7527136360068471586846) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 891797948437413910) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986683961) (lf 7969822183543728963604) (lf 7986683961) (lf 7986683961))) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 138001057775664) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 108864805060676) (lf 3277079) (lf 3277079))) (node (node (lf 1288081174635470870) (lf 7822104113566684741648) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11953940565911115702338) (lf 12885540928) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8929278100447367282850) (lf 138003205521488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 1062977062656868432) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 7084333429808762830864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15637995717) (lf 138552156323916) (lf 15637995717) (lf 15637995717)) (node (lf 15369543845) (lf 1071986464089030764) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731907719) (lf 954842291477438480) (lf 9731907719) (lf 9731907719)) (node (lf 1062944631225090188) (lf 9298023787849274884120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1130537656284774412) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 8707691942095406694412) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 954857689941966892) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 16846225512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 7305658333195195957270) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 1135019269370642508) (lf 118208171548823) (lf 118208171548823)) (node (lf 1024061) (lf 1008901980485697582) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 101165472284728) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 15972810832) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368157466630) (lf 105562780467216) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302231115) (lf 123159664394326) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 6789068426640514777096) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 878307490654584856) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 117657945423896) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 1062934733740933134) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 118756785979406) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 963865983540813870) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986675349635222) (lf 7822230229749414133804) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709622509721) (lf 1071946881670430756) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 11140464678) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 14228414548) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 972885282054144068) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309873) (lf 17181818990) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 711652309242986520) (lf 15637880969) (lf 15637880969)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 9127460872) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 1135014318682636312) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482931) (lf 7527055295275178770462) (lf 1482931) (lf 1482931)) (node (lf 134704470204565) (lf 891797948303196180) (lf 134704470204565) (lf 134704470204565)) (node (lf 974951) (lf 107762072190996) (lf 974951) (lf 974951))) (node (node (lf 3556974613) (lf 963877534721294388) (lf 3556974613) (lf 3556974613)) (node (lf 12416622745) (lf 954857684640317484) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 1130522264866586662) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 15972810800) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667656) (lf 1135030262339436640) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441922744) (lf 9298122882434240004148) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 1044943975603830854) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 140753863868464) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 112163272884259) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 7527055291976643887128) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 10403020812) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598572) (lf 9395634188) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 25840603750407) (lf 1008913529518686238) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 1071941933532561430) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7047159865) (lf 1098959680724140052) (lf 7047159865) (lf 7047159865))) (node (node (lf 954846693886673028) (lf 12885450816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466523) (lf 7822230230848925761582) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 138001997414448) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 129755526299716) (lf 3375389) (lf 3375389))) (node (node (lf 122606218043535) (lf 6346391609265000529936) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 134150821412944) (lf 7047258149) (lf 7047258149)) (node (lf 3539279) (lf 1153055660864077932) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 95667175669776) (lf 12148121765) (lf 12148121765)) (node (lf 15637995657) (lf 1008923970718318670) (lf 15637995657) (lf 15637995657)) (node (lf 7047274567) (lf 1108016360619688046) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 13087408144) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 112160387203096) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 698139315632504846) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1044912086343876620) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 11544059948) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405107) (lf 9298167906335885885470) (lf 16577405107) (lf 16577405107)) (node (lf 48934106603545) (lf 16510050422) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640521278) (lf 91270471270436) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118208171532435) (lf 117653516173347) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 1130531062167699512) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 130856380121176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 1892519) (lf 9298077826646756917264) (lf 1892519) (lf 1892519)) (node (lf 15772246155) (lf 698134917183275016) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 82472499068936) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 107212584894488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 138548666662936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 1107970730014720014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 135249460641806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 9297969755648862617644) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 140748495478820) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 118758396592166) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846101) (lf 1135023667417153620) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 1062957274601717828) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 1098968476816900132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 127555698213000) (lf 86871619387416) (lf 127555698213000) (lf 127555698213000)) (node (lf 1062970472097464516) (lf 1130531058946473992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 130851011411976) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 810734798842003486) (lf 112711552835717) (lf 112711552835717)) (node (lf 1990835) (lf 95668115193886) (lf 1990835) (lf 1990835)) (node (lf 9002984002601856041108) (lf 1071941933398343700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 3556941829) (lf 12080930868) (lf 3556941829) (lf 3556941829)) (node (lf 417835) (lf 1135001672419491884) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 107764488110136) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 918839882334961728) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 1044942872669454404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 95667712540696) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 85221546786828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 9395896332) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87420906365067) (lf 1134993975838007326) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447589) (lf 7822338308443889827870) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 16845684774) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 91269531746326) (lf 2072827) (lf 2072827))) (node (node (lf 954862087250813060) (lf 1135014321366990912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056347) (lf 7527136368864564609070) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 127553751547952) (lf 761933) (lf 761933)) (node (lf 3490077) (lf 17181474884) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459918) (lf 711647911196475408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295801989) (lf 9298122889031309770816) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 1071975468972752984) (lf 7852564549) (lf 7852564549)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p34321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x814874476f840e1dba3afc84f0ebd45a600881aaa2cf081c11a911101191dbe3108069046d0c66424876e862b0c641b28314a2cb1c7c80981eea2c7160c8b0c5a50b7d457e0cb85a90a252cfe59f8bb9072a2cc259fc38b070a0e1c59f515da2ba3b540de8f64a2bb06ec0e08edca2b73eec79a82f11dd145661d4859721a91b460a181748d97160c29d85be8cff1b442eb86ca8cf719fc2ea867aa2af161423447a7909a1e9a8aac6b50d6e2fe28a9c7290b89454630b822ca29f1944347514d816a03828a5c69f0d91452634f86130d91451e2c38728a28b0ee41985143828606aa41ec7c710790866102803b04fe08628a0c0b5021944fe05a80e4a27b1bfc395504783b6411c2b6513b876a429a2e3c3e50b06161420145c58b8e15442e247c586c21f4c3e24269852a0a7413480e2a2731b8c1978510a26f0ed434751358b4e16fa899c0b501c544c60ef80e2a25f127c355512d816a043a17cc2f902e944ae10882690059440e0309102a25340241ac8174a24f0ed41e75125853e1a42891c01f0bdd4486316840b87be102a88fc6390d19447629a872ea2370f7c036840ca2330b5c1c0511786d20dec1495115841e18ec2f75113846e444634a874e89fb052427e84a8a21f0a7c3494e2d825604b4716510d81161e463c8910b90b21d423dac84f0f6944263228235220f1a5441b47ff904a1ffa433c8570f61217642e88670115441687a87f8a2070f7c2059101811643fe3ef886790ae1d3a403c86710d2201a87ec01d0046043a87dc4bd10c2202e42a880aa1f317bc38086a50ad921761038799046d0876102908504391d1642e874521ef20a42d8485390c21bec3a3c74710a50fce1ee83f29cdf00ec0218e6ea1eb215c3ef50f38ab215ac23050f1840a0862876c2b90d2108ee11d869085f70bec306870d0e4e41bc87650eb8e0243aa876c53b0d8d0bee306870d0cee19d439487270736161487685bf0512157c2b0869320de408c82f86c905f60e02877c3dd0bea0fca876c72907361a4c837902320be099c3648307052543ae350856ca1d30bac2fb803f0435439e873812b023a3ad2873ce6b024a39fa872c6c30e2d438e0a18176a1c310dc2b8845281d7065c2d4820081cf039c00980eaa05f0eec81750d5a1aa16c286fc58907f2118286ec3ad01f607c2860c3a721811afe35f86bb0bdd436e36c871ca1b30e543328708a1af16cc86ac3c721a720ac41687ce83fb076c0fe473989f2421c3c347198b6212e40f243d98b1a1c620bfc6ff0e2e1c6434f860d0bdd05e60bc801502fd0f5e1ec836307ad1cde00787390e6d104e03e8412a1a316cc867c7210ee74044413450d90aa1dca209c3e70a1a18f420950cd8bee0862865c12702523d3a864c3350a260b5c24e817ca18f0b7c1c050c58b121192861c2d7066543061c583c6a17f008c0d550bd87ca083402b802ca17712742b650b984ce0a4a422c857108932ee65d8cb90ad91f6e41287daa16f21643c850b582861e5e029830d02f51d0e3a18796817f077c05f50b38c72190415d50b1a0f232a2855c22100591d363c685b30e9a20ba3c1d0ab0f0542be34082bea0571d243c447f5a0561fd2856c6510d191fce2c9857508fa16cc3f990ab90d2209a0b7c16902de00b2854c5e50d91429e13382bea14b162426d50a38c7a42861f38412a13f0f9c32084128eb7213c3ad509d873a0f5284dc8690fe51d9e42487669083213c42050998d3e1b1a84bc5870742425637f8718a12721643eb5091800e00042fd866707e6210442787d8a11f209c408c869102142363bc88288e931d243fa47a590be1e92845d01d10514226408886910b5205e4168816a10f1d1c40a50858fb620943ca50838b1a119a840c39b20ad41fe3de88550ef541f61339048a0f71f5c42c8838a0f3076c0ef810ea0ef1ad41c88706a0eb1ef442a8860a0e718dc346507184ce0aea837c5df0bca1a32836c5d30baa1a32835c74b10c541a60f387090182197c82b50678e3e4196808885aa0c721ac830d01d209d417e1cd83cea09f0e3c827505d86b20f3a803c355200d416e19d83750585416610882130701415682a83c4a0af099c14c5055a0021c82829c43d0ad9414637f83a30ce61c6a827c5810d6a1c1a826d0350789412e3e5877990be1de2824c21f073e0a4a823c14903f91eee42f87baa08b0fa41f5856ca087147424c84c0a083126427c503f880200b281ec1e50e0e053435684dca0770b5c81cc267073e0e0281bc58103c940d680e87caa0670d440eb50318b021c1a817c1db032a07f2816c78f0d2b215c3cc46938d26177434a411585920f1a089c113003604521e1c87307861f463a687d09063167c39047358e6a20c42e8502b909a21ba814c721204f0abc43787ad909a1eb2812c5a30e41408e1da87288f5321a43d45021828600b20ffc1db03fd407e24e84dca03b217c42e501b83e240663e4901790d21e0a80ac1f1202721c43c5c82d0f1540464348866a01f030414c500d879e402e1b28332a0130d4c803c399079d40161cf8294a0070f1c800c86710d21f223b1c3a707120b141e380c90f9e079c3a5c74b0efd04c606481e702621de442f87628797164c2d943c987960d6c1e44fff8aea0e240f24ffd8b2e0ea40f74ffb815607622dbc43b08bd16d62db85450b693fe632e837b0ad9) (ReplayFast.packedGroup 6 0x11b43d0521f8082487a91bc62d00da1a548d18234a3e7050c8f99142a0f741ec86d46a787760cd2253c4a70d4e052a267c61f107220dc84990f521de121c20544cb899e132a8e8c06b23a148d61d983d0a46716c43e188288fc7019c8d682a70fc548c616b830ea25f0b7c897522fa1260fca916c26f0bdd48ae36c8aa4a453135c2015227854e286a912c5dd0ce902de05b8270a44714b42908ab6a443112c877521f896e0fc290ec60f0805486e4008776a43318e485052178b06136a866c0652199485634a918c93e314b429089f0a20f441c8c052138d2a08da908c58508bd483e3288822a41b05ac0a550db807a436a905c5ff07e9116e11b845b081948261b1833a8e771cec07e52078c62463a902ca27068228c2901c2dd02951cee3af873aa403136c2b18460a3ff15742df51fd8ffa1f628fdc78d0a9d477605787369a5f34b4697856ca0b70ee482d51cf889a0fca83dd07b22e1441e8839170a31745c42fa80411072424c1fa51858c3e102a8c0c065239d45fe31082348fff1ffc41d51718bea19128b3c61f081644e68828492a2134484872c45b2319438613a82e30e79436e22690ee8f431e8489050cda3f218b415187a09ff341bc8f348698776217e2d381fe90b318bc85647a18fce1e8411a47678ece003a38cc5750e31215e82291dc90ab18fc89c484f80be459a098c393026121363109108909317c432248358c6e45fa419c6252309138e03684e285f7194417d482d8e063fe2415c05b239d209602f918a90470f948b8482180da4602279c3df09e50be60a282f8903f0814866481d8dfe439240dc59b21b51f4e24290e0842f081410b421b840a086a1f7c3dd07dd0fc61ee83f087ef0f741fb4231840e08c2206c3df081908d610382348467081c119440987be10223c6c7d30f191e063e987808fd320b43f4480d905a20aa3e3c82d10191dd641687748e831f1c3a047578f8e1d5a3e0c8250f8110e641284388e7f209439f47e5904a1f923f7c84d0fdd1d9642687648f7b21543de47c390be1f0a39ec85f0e791fb642f87ec900321a440047b990921ee23fec84f0ff90b5642c82d48eb321643ac473390ae1cca2e8c8350ba1206641985d08a9f208c2a74805903a153a401c81f0a9d200640c854e8fd320842a747c39036153a24dc80509351f06401849a8f73200424d44398fd210e21b0c7c306c11cf63e0836085ab1ee416a400f8e7a003a39dc73b001d1cce399800e8e7f1cfc00747418e82003a8bcc70d0c1a45e28fcc62d00da11bc20551ad80ce46b28fbc52f22c54636036918ca2a308348a8512f8e0244ba10cc5fd043113f61f584fca24301b48904e6f807e39ba075c1db01d50f6637f83d8a1bb168486e505f876a417a0a5c1dd02951aae38086aa84e30844138444187d21102116c20d0459100e1f284028cbb1c0c32e47178dfe1c5a38ac6ff0e2912a61f584a883f7076c0fd420183b608020fcc1db03f11c6e37f871aa0630e5c81850518b1a41428fac37506de0cca8f9c0ff00590a762e5868a852f0a5c1b3829ca3e305340e9516f808245ba8f7c02301c147b63288674a3d70ee481d477f8efe0d8441687c282f70b840bd47a18f8e1e828f4c5ed0bc61b8a8f3c6370dc5442610382a5221147968838644a3c7008c08850d18b2a43428f0d17d0c89202642f8808a2df0f742fa916ea3a30f7c8e851df80fa427a8eed0eb0ada052425451db80fe427a8bfd17f0dc50fd61ee83f4846f081c11b51d9840e188411b51d787420e028c2c207235a0aac8c2411b8236022a8cbc60d232d475602a802ca3a700cc0de808ca3a313ac206517b840e45ea40ac54f102a215440e51cf8c42462a8e6c0792141472e2fa91c98c3619128e3c12701151e6642b87990edd467634f86132339471634f91c38c7e1b8a8e0c05521c546fe328870d0ce920f63ab883d0c8946f641e8756a37704fc0d9818e8a13444404345058a1214123aac755059e20943db44cb899615b28dcc58909b9002600480fc907f216441f475d90ae1d72423c84f108d46de13e85fb08a246a28dac867059d46ce08b829f059d1efe43487bf06c146c610381210546023c8888230a317081c8c544e389d6138a048c605012146b6312847b0815138e1ef862d2359137e26f855309c546be1cd8292a35b463422d840c8fc703f43af87e290cf219c3cc51ab87660cc41b283ce8ed3215c3b446298c52116c8c951a98c96199a8d3c30902f146962f085e300590c7618e8380a3470a7c088518187be13cc8c6845ba3021f9222bc45b08ae15b2282c5050ad946860308628a33f1c34394519d89ae0c243665191840e017c8c840918ca219e2047c08f000202428cdc3dd006e0fd28ccc62f0d2145de8bb8674a32f1a7c38686c6a2171de43c247d7a2161f5a8cac0370a2d464e10391918c5608da8c7c69f0dc54636103862d046d444e10381b52226023a8c5c2a30469462611c8692a30f0a7c08b51858fca460411a5183809a438a314c3df0c5213a420647df8fbe06d442b874f01194606412879ea2ff179434b517da1ea20da8bdc2a5046945e633b91778bca1b1a28bc3dd0bfe12d41fa45158a2a156c28b51758a6645ce24e8512a2e31a7c30985eea2df12dc1fa44f38c5213cc206516d811a0ce64128754866f0cdc1b68338a2d70114099913ea1d3)) (q (ReplayFast.packedGroup 6 0x4efe1f28dbf0c0600f41f38ddb049e4ee4630488391060f9c6ed881f0f2a02a419c8c61277b018404553bba48a207a9dcc06125594ede13d8920a76b0f9c1f293b504fa24829dac1dd1906321c63d85fb048e09241258c81187e323401b80610c3e191441c883b21260ce41fa808d095606b40dd817718e524160ee81df120a240c01653b384f631ea9d8c11920f14ebe017804900a630fc639864510760ce49d681bb048e32029d6c1df03b6023c95b8119021e31c240ec58b074220729d5c0d103cd4ea61f583e70a214e9e108820f05714e962ba92e8834b067c0d2802ca74716542ba87c2a743127429884daa73f08fc12e4445861a11129cec3e507d2117a9cdc6bd0d8217ba814c26501e640a29ccc3bb0b52069c0fe53978bbe174c3665395886610ac31990a0a72715d49bc5391877606540fc538f8b52065c0fd538d8b52065c0fe5029858e0ebc3449028a7170eec0d181f8a71315d49bc908d0b614e1e2448593270b15d49bc9383a11a16ca9c0c0f1091207c43c185b4a6ff158c2ae8512a6fb07c49bdc7830b614de61c980c903cd4dde11c82bca6eb194c2205373812a04ea83ac4990a3e13020f9c3b103e5153683a82f4888b185411642c18a9a111425f42bd85820dbc15e53338b3a4cca9b8c239066d4dbe1dc823926db47d415d530d8c1608b296ec71f25ba0d04986536b8db213e29b4c689055d4d9e800871ea6cb169429b85bea6a7161c9a950278d12409c39153638d720bca9b0c4a5029541761da905ca6bf0e7439283d2a6bb0e7484a535b873a1c941ea535985763fe41995025876240929abc72707ad4c2e0a6930aa6ab0ed480353538e4a42529a8c3090d914b661cc92d890a71b6442990308df71bec96e871e83e7404c0f950af81da42ba3d7c78b0f5d4d369a6906b03d14b462c192d0a69f08e415d468f8c6e1a3a9a6c6650afa1c2a86cc57d21b1115621b845489f3126428e84f8a69716942e15349848645129a3c09b02794d161d5931d8b364c729a1c6ad20614d0636c933f87561c7a99ec3b320b94cee43292e0a6730d341e753378932147436c84c1100e1c7a99ac59d20224cce1d8931ca0cf16741d886d920ce4b82998c5850b7d4cb606c932ca65f087c187532d81aa00b2995c21f04b14ca616b8312a64f1b4c0c08336847b08f41985325a06a1c22991c5870e2d4c8606e813ca63f12840a5480f8f02203a98ec6d90e3d4c6e2d080fb03e54c661cb85810cbe1c2298bc21f26264c563868294a627087c188531187364b62987c49d0a214c3635b86faa6171ab418953098b4a14dc2e05307886e11fa982d1ff08c94c0e1cb8708a60305c418952ff80ee00b2961c5d725854bf640685aca5f7037414c52f98af241da815d02b08fd4bde2d3902ea5eb0e7496c52d5877a4b52979c5210b694bc61d890150e3d4bbe2cf84370fe94bb6060865f05314bae3448720a5d3055c0f252e7a03a41da3fac7210fea11fa972c31706ea0a52971c5790d661c1a970c6b320614b7e8328706a5bb1d1c43652db8fd221c225ec80b09794b661da83d4a5a3169496852d782c607a296ac10710bd4b4e29e85830b814b4629785c0902f205c43852cf8da61c7a966c8610e8e1bf2965c39120ee055c431874b03c94b26220856ca58f1de43b852c58c1a1b24961c5e50ce94b061d99008a57f41fc17a52bd83021b4c19a4e6584720ae2723cb5d01a230221e9c3b3069e0f4a3c4c7650f11390678b8e4700da01ac7204e479e2e39940348e469e2f017402f80611e2d4aee3019262a573071c8a149e193da279407d89e0a56f016c0908086a56b06ec9308791011d4ace90a874ea04301d481052b1825a023a957c62d0469475e36686c705ae475a956d263024e4432955c339011d1e5e26a8796a55300d4093910d25154a9e15b81a7022d432e865808ea54b1884951c5f70c8948be9178750a5430c140bc529f809e04f2905c4bb2415116e272845aa53b00cc924529b85d6085a94cc79f0672022a94bc60105e2021c94ac791043505ee301817aa52716a40ff529184e604ec073528f803a05d2946caa9090a2aea285c50b21414a2e2fb9262a513185c02b8402a50f0ecc80352858f960f12941c61f006a4a062fb883ca4ff00dc046527d8bca1754366527b8bee186c9229262823700c402d811a907b20f404552798bea49d28f0c61b08da478293bc603249144fe30183f321e2110c139913ea4eb0fd41f9857709321154401c7ef100545ee313917aa4e709e4069526d85da49b2938c44324df180c1f9526d8c02086a8e7c603239d49ae3128031025211b4881465d88761972934c2d70669499e313805f02460aac87fc08b222208d2044c05b235a43fc04452658ed21e3a8f0d1e10815491e92383f2a46f01bc09980b5246d498e01d827921e1498602082eb0435497e0348236a4bb202c402525b85ae0ee419a5259873e415a92bc0dd08c549560b8901ea4a70ed48045245a16e49128b3c46f22cd494626d924f8ab616fa926c0430c064924175924b8fba1d0c10d5249896e0fd2923d093248b20e432252438c0643c4920d08507e948fe16289e2a47b0e6c1e7836f053148ee19e81d2a20f010c2fb86451072424c85b83f321e2110c139916a82f7010c1fa821b095605ea234c621220d118e231855508d148e6316806d054a) (q (ReplayFast.packedGroup 6 0x23402e8c7499f3432c0d681b7234a0c940bc830919f146961928cc0a12300dc0e090cb275938a601b919507e60fd422184ab1c2f385c8568e1c9c2f18347038e1f237e38a2703c60d0d3e465c7118d6b1bd7194488a4ddb9bce37ac8cb8de29b7f06dc8654d8383ba076c28081aa9abb17d42fb8d7100ae349a69ac70d06f60da48bc867f04520a4a599c0611107070404647db83ba077c8d242058576045a002cd01000a3462043c05d035e021a025c36906ee2d440b1888316660d5c187403b815e0474069400586d20dec14c803b000a311c3ed804b1a0e15642b5804b08ce09f410247db805e15ac2ac8c3f00960124023846719064ecc63d87db191a4f0c2138c73190615642b38c8b09b612dc5a847db903e1e543ed9221191100160028c76996f01840ef81db022e0adc63e8a678c5a43fa34cc0610be2187c41e4465864a364a10cc45107e508162288b54800b0014093827d010600ec017836906f60a642b5855908ca086422793c31be2015c793820525161e3c3c987950f6a0ce4167829f277a04dc658805b0d324ada10cc56b0ab21194093827d01060da41bd8299043122063ca83392195086609e8a0a800b00ec01782190bfa4ee401780048d3300bc5058881089e4f0c06380550e66053c66c40058bfa498c3c9875b024e09f4956800501a6113c9e184171ba10866093827d007600bc1b4837b053215ac0ee855903be086434c90bd00a60894129846727862ccc5338ccb19a6334402f85fb068648bc0434a678ab2159c0b1815716a2299c29f84da8d3309f41b4837b053215ac2ac869908ca2d52647c7d701151a662278f26843308641258699164b077c0ed82b7022d1a66093827d01060da41bd82990ad6156423281371e4e113c505421986f60dc434c82bf053e00ec1b4829903be076c5928cb7005e323c10c8c3f0096012464193b318f617ec16790f1107f42dc3d9421984fa0b3c3d9883f216e46dc10c8d3500ae012c6244d3598a601246954c8f8ad615646488c6304fa012c2338dc308a202745054b2586f60dc434c82bb053e00ec0178c8f27662c942fe90f10f261ed4167837b06e24ec415f4c8f86f60dc434c82bb057e00ec0ef81db191e32de08c810e991f014c14f802f191e077c0ee90bd196e022a647c1df03ba42f4647808f196f1d443a990930f6a0b3c13e8c830bf64f0c1f94c8f80ba01840ef81dd217a076c0d68c8f196e06ac69a832519ae06ec6c94d3580ba32dc1928d350a0206ec0e08cda996f192c63a8cb719d534d63258c811b1e32de13e84512121323e02e8cdf19ee06ec1928da0964b4ecc63d8d37024e0b3c3d987b7107e0ce48db8d2b00aa33248658867837606bc694832519cd1a66433869919f520b62cb937c8d331a644338d1b276608643c987b518c2077c0ed811719451a66592836906f60a6401d88671a364ecc2ac85610ad6159c416802f18f630fc2fe90f10f1e1a5434c8c7d1213017c8bd46998c9631ec2fe802f21e21e4c4208667216e20e43c791c9191a18d412693c3190231ec102801700320da41bb80550c1231cc18785ef05d61a644848b230d0e1cd2592cc770ab215ac01d804b08ce0da41bd829910ce346c32593b3164a17f410c879310824f0c3334c61854e04741674b258096077c0ed8d2b08a22c94153809d021a3292627c1171975220e0ac8a6690cf346c01d80530092077c0ee90bd005e220c13e8c4f18a6334c0938c611a920a94313805f059e219c11a4c6183be077485e82470496363c6dd81bb0c3621248de90ca989f11442fd8843a36e210c482c7db07e5220e325804903be077485e8c83187e17ec4418c7d0496323430d93ae9107077c0ed82a50c4e017c11a879d108e1a2c08b8c7108e2322201dc36906f60a640ee837103be4f2401d820d042a42f4627802d1106241413e93b5192231f415d8931854a2502482c3e70ab215ac233837b06e2323c70b8dbf1bb6241415d8d5d054a034449849058c4a00f4124824b18c2381c093806111b3022c8de9170910734641b4837b053215642b581df03ba00ec85e8467041a00b4627821527920dc49da82bb11b100ee9e4836906f60a640ee837103be360c9e693b300760aec1078921005900ee9d981dd03be076c48293d111b2385c69a82a5054e00ec6ae8cb7041e0434016811911064efc70348d9920a077c0ed811703ba077c9e7820f005a0f9446c53d1920a077c0ed8c91054e045c63853b3a7a24ecc64753cd9b064f241b4837b053215ac0ee83710ab2077c23383e5005a083c15d93bd279e24149e893cd191d4f4613c827d1a694f3e9e782a7054635829e7c56b0ac215642b38ca7054a32ea9dec1df03b6045a6c1d3c906d20dec14c856b03ba0dc42ac81df03b6360c63f8d851a4e4ef413f846707ca00b410782bb1a822414155811719514ef6693827f121e113c6bc4c4f98fe360c1b4837b053215ac0ee855903be083485e802d08ce35c41f384510bf600f46ba89110192223c1f980a90fba313c3ab93bca79b31f46388c7b054609ec48253cb86f60dc487650ff83be076c08b9079053e046487f53c983ba077c9e3802d278317849e053c78bc617a434653c587520f12487c1dd03be243c488802ca7874f0c227844b19054f0e64484511b6523660ed89151222236407d8cad08a231c29e0c5e70d19) (ReplayFast.packedGroup 6 0x373c95d824b1a7d05ce628841b0ad6156420b846103be07741f38c4b041e00b40178d01000a159c66d8c811906322c84887512126145c64a870d1a6a4b140b984da99b7314420d84171896340466d8db31b2e37b48488751216e4aec1258f2699b73404628841b0ad6156420b846103be07741f38c4b041e00b40178005276a363c66d8de70ea242dc9dc805326a246fc84f53b986f60da41498d2b0cf649b43868dc6a76b34041bd8369089a4ed412582931a6209e45aa53b5889a0014680837b06d2092c1498b550cf609e43868d290dea34e2628c41b0ad6156420b8461000a312c1bd836918a2316c63686f518ca092c38682930cf5336e6c781c11b6d334666d81c119a146fe0cd81d499e3310c1b48377049a314418782eb1679312e67880050c0a0f9c2b581dd0ab2077c6258651276a083485e802d08c246fa9dac00519e2312c32886050ad60dec1b485590526105c9d8c4610cf1312e9d88c4b19e234041bd83710576318c152841718b230fc2b5855908c2314c2268b90a76334048cb8cf1000a18141f3856b06f607741b4855903be4ed463e805f27621184917808b0e9e1a548bd93b919214efe02a8cd88a13017c284917aa76b34048cb8cf1000a18141f3856b06f607741b4855903be4ec423093b52773194433c8293041a42aa9dac03107ce07740ef93b3041a00b402993b500be022c3a8874f21261a548bd8df51b86337c226921f083637fa9dad3b303be07741f3820d005a014c6a88d49199611349dc87512126487c9da53b9811e06f49dac41b1aa94ece01893b31aa2352469291cfa57642148e753b38062017c04587510e9e42dc34a917b1a6e4aec6e153b1882e33c627f8d0103ba077c6468c5d1be235646788dbb217a0972678c05f024e00c4226808b0ea21d3c849869507e61724412823519e232d29d7c031253245ea9d6cc7d1ac235347038ca6a54f0aec9de522f806200dc64151a7943e28dc8d2c2c5142142a68548676a343189488151258c064ab26dfc78f0d2a08ca482c9050f29339e01a803118f532ce02984449103018488091a089ff34046238881000a465c6598c8b224a469463d85f7006a469c19c883b0c8a186430e84ff1b7d32ce659922f0ad615640ef81dd196642f423080050c2208341f3802d19ce19448dfc2210cf133c614f93bc99cf077c0ee8cb3217a190c2198d01188e465c65981df03ba08341f3802d00a615ac2ac90bd08c208540028cf119a6370c8df861b0c8a17cc6e392a70ea2424c67393510c22089411086790bca14fc3665351953e08840688a7099cf06b40d78ce6a54f00c48658087035a46de6c18cea99673404623919711024d449538cfb236e32ca9a8c03103be076c30f806122064aa4793926b08de34dc65290ff022e0adc69252a78c8615ac2b085590ace34bc954805f00ba35346779283864a0982931cdaf207e34aa917c64303ba077c8e4d0bd085932ce954927b00be016c6ff8d55164a32ca8dfc031107220ec84983392196021c0d68ce79b06339a678c3e70062472441c883b21260ce48df90db2196021c0d68d8319e147268e591710c32187427f8e1ea37f07740ef820d217a00b40298cd921b6334a673c1dd03be339c67890bd21b633aa8dbc27925164aa43c9879500b601743da8339059e432c14f81ad1b064ef465051a7a75a022c0d6805d234d469689283e703ba077c1068611217a00b4641802f00a631cc8d293ad010e06b48d3cd8318e946963a88339212620ec90591cb22e23254648861d0c42194464c8c7d0d3e4452892c1dd03be321c892861f00c242f4641803711b1465e09681271911449663d8c87207f01849414e29811601846854e2380da2132703c0af023a1f8e23d87e29b4b18dc85644ff89fe4282634c3fd00592206680800506f607741b481df18d2220461f8c530c1e42f41498c4924f6318c32886f118ca31b4386867699f318e485648819a021464002837b03ba0da40ef86f70de21bac67c90bd052636fc4408c951b4a34e4954805f064e358a6dfcc991a7a4aa493d805f00b6387c6b38b25197d22060ef81dd217a0f944409197193a34fc954927b00be381a440c1df03ba42f426b8dbf1b56327469f8e2311024a2a6dfc70d1b7d388e0db81bd065233026f3c08f219604b46444dbf8c1e0f940ee81df0cee19ec2f4903e99f315642b38d8f1b8e373c6df8dca98d3146400283ed0dee1bc43758cf90ab2159c6288c6518da31a46dfc60d232e1a7c386935109b533e60028d010dee388c67c9093107236fc8b84ddb9bb618ec31b8d669bb7387c31f8d609b7f340400286f71c4633e4849883923961bac37883ed0a3215642b386190c3e18846ed84d91b7e15842b38de71a9a1a7c42a4ddb800a36fc6ed4e23806e1bac37885f50ea20ce4849883b07ea472c28e8e230c32187c31080370bea0fd42558ddb07ce38a2711c3391076472c01b85f50ea2424c1fa84ab1c461d3c87a916f224a376a711ce1f1c46465c70e51258c7219441f383391076472c3a786950ea2424c2fa8e2900be449411a516f80c210326dfc5190ac2159c0ef90a11b7e359c2898e1f19324a9c08d8cbe9b7f104c8568c911b7e33da67cc0370bea45bc1fa8517095634148d281272196022c0d68cf900be358c8d38cca99f333e48d2cc73192a0c240bc81ad0392)))) (q (q (ReplayFast.packedGroup 6 0x4408b4b51a3fa0fca533c077022d236646c8db2922f35e46fa917b1aa124562c09302922735e42368d74921f40641e249058f6a2116238846f1bbd20fe2c087088f6f11c464847b58ad615842ac8567196232ec2368cae859f4a2c41f82ce8f6746f44244767854a46d48bd41658ece05923aac639229d1cde0028d0118ee04740938ca300de311a2e6c44d007a09e428bc60309ff241487842cda51617dc922429d9b5e11b46e142178ad615842ac8567190e09e46974205996a0a8c6ac404b9a4a0a8c652403b8ca24662002c00506d20dec02582931a1e00ec6808c77014604ac0ee81df005a33ec13c80a910fd05ce1bd8371254d00161b4837b00960a4c002856b0ab20f942ec85e72761012e68781df03ba42f42b5855908c200ec6808c7703be07741068049005a42f4683812b089a02a4447403b9a020dec1b881df03b605cc01d8c591ba2465c0258df5040a0aec6a88117054a04dc658847b1435081601d8c5902e6374403082cd1a02465c64484ff0a2e07740ef820f040a3c9c1268d97042e00b41f291251b65085e030827901164ab43a88603216e36cc94d93be840b340427f81730496145a025c0050ca2340427f81730a2e18bc348803b18b2374403082cd06f60dc402582b914ce3542025c0051a0213fc0b9851706f60da4025824b0525012e048873721e500ee10282cd0076340427f81730a2e001414e804b042e113464385cd0f69085e6d7806108da11bc6e18cad0ca218bc34882b714ce3522025c03b040a0b3414e8d01232e110c27f81730a2e00142b5837b03ba0da42b083710ab2159c0ef81db07ca42f414980910f6a1d546978ddf04f2012c23887b30f6e32bc85b8339022e085c6f382bb041e00b40ab805519ad1d562b585610ab2159c0ef81db00c211b42378d37197609e408b808b053e1d523dac7b5190d0b360ee81df19ce42f4917429d840a05cc14e8c871a02465c00291030c3218948568c90853b081401d84431a0213fc0b98517000a113414e8daf059a0da41bd8293041a07740ef89ab21550a7601d844306f607741b481df217a0a4c72342058076110c68084ff02e6145c002837b03ba0da40ef8c3f18aa113462990bd05263124048827918c611b45ae403b800a340427f81730a2e07740ef803b187e081462490bd18a6216462a803d0256077c0ed8c6308da18947038c5d18821fec3fc81172126211414f829d07e508161b4837b042a0a4c01d8c3f1a0209e400284ff02e6145c2b581dd040a310c487809121e61cdc02a90df02ee05f41ab8258921f31540ee81df18c611b45a78913122a4754879420586d20dec10a8293187e340413c812b02e6315427f851706e2077c0ed814d121e318c2368a0d19e2081409b490f86d20dec10a8293187e340413c800509fe05cc28b86050ad607740ef8651012219dc87983e521be10841fe8c5b005a245c25c8c6d0e1a3192025c1df03b631841679187195d00ee680919709fe05cc28b803b0096321a3dac46d1921012e03081dd03be012c63d90bd245e320c04587510ea6424c3fe83f318ba172464891030b9b11bc65b8c7080970184002837b06d2085401a829301161d443a78753212643d43fe926f1906317464880910e6e31f48fc862d21fe31c201dcd0109fe05cc28b80050ad60dec1b48559006200ec10a91cf0526012c2308daf059b02449358dc280971734680803b06d20dec10a8293232e05cc3da8a0b121e04dc02a83ff16a2012c1668cd68f6b0f941b4837b042a0a4c680919703ba077c1fe802d027a21fa166c03103be076c03092ad011617243a890b7042e045c87f81630472332a01dcd0109fe05cc28b80050ad60dec1b485610ab2159c01d82931a5e0184018919724d6022c69b874f012243d48798737189500ee2e680311a02465c00284ff02e6145c2b581dd0ab2077c85e8461189e092c1298d4d1b26017c04587510e9e1d4c3ac86950f6a00ec8bd82cc989f00c4680919700c24404030856b0ab2077c0ee90bd08c217340188d01232e13fc0b98517000a3144045926b0ea21d4c3ac87b500760b36125820d03ba077c62786510c5e02443488221043e0a7c016894d06820b32628c03118a1313e2b5837b0ac20dc42ac856703be076c15d8c4e98bb11b42484c5180c2092c1298d4523f218b487f8caa9897018463445cd98961d3c87a87511a0209e41398031000a13fc0b9851718a2317493585cd1a6e0244879873718d334948fc862d21fe329239bc3e503ba077c1078c688b9b49ac1ef909304e600c42b581dd0ab2077c85e84610122370c1f985cd0bfe3874659873719bd3176849827904e607740ef8d2d217a36bc1ee83f30b9a17fc6f18cb319ae1cde062873698a3340427f817318a2145a625cd0104f213fc0b9851718963146030805f1a9a092c6964c4b9a0200c48cb808a8a2f07740ef8c8d0a2e09e46254737a1261cdc0a983f08a2f323462e8df11bae465c0ee81df0a2e312e8e48d328a2f145c030803103be076c935808b255a382c3a885c90eb200ec65a90ff022e0adc6ac451780c200c40ee81df03b611346dd90bd1a6609e404592ad0ea617243da910308de46cc65a417389fe345462585610ace105c0b9832508360c9c289939482e7340462891970836105c6258173193a36ac28b808f0382344a28bc751216e) (ReplayFast.packedGroup 6 0x119422180db0e86424c8778daf088a34ac423c12d207d1f86027804d002209cc06c8743216e207c67d47438e8607740ed87510fc2022c0468121035a342c30f840d09ca41e40d58c9f035e32823a1c1df03b6018402f805b1a9a32bc15b810c88cb013c026805101ce04643a187510116018402f805d1b5e335c6968d4d19de17d495a84648e87346485b874319a634ac2fb821b0cf20bc43068dc68e87424c68c821719ae482c6f1860d0cf1085e030808b067220ec489411b9a32077c6ba80610236085c0458751212642dc14e868f01d201440268d5d1ae233341fa920b095636248bc8c648d1f110c22e90ef1ae10a7668c8273051e207c693421783be085a08dc0611a32077c08c811b005e00dc071845d1ae1046e08c8d1903be046c07180e108861174139828f1ae243bc69387dd040b1d0c40f411b80a235c430f8d79099e45c2001c081010634640018119023635d46c28061040a077c071845d085908166ae91e11af1046e08c812d1ba237d430f8d190236111489880e7005e014402782731a5617dc9dd411b8c3e01840608037239620e441b909321ea102c206847908e649e2001c0810236083c10280030d1e377c30d829d239617d441c883b21260ce41fa808b011e12ac02e81ad19de0c946c981bb2306335a14ecd1903ba077c6d783e500a200b414e805925011a3e68c81df00c2187c881808b0ea20ce485b883b108e21744898dc30d1e117440f8c5d84e603a2489c61f22e1217630f805122e2370a423cd1908da472c81f87e300a2013c93147e3888a077c3ccc0e9051e3c9a222c45d1b65000e1078d1903ba077c000802f000600dc01a80330d1e0a743f185cb00ee00b41f2926319a60a3c2228dc70be647846d9429d8ad615842ac856703be34bc14e8dae8d1f077c6e1829d1a6d172e0ef8cad053a3292102c11b010234640ef8d751b0a187c1028d45042f00bc2e542059aea083c03b82051226440a102c1dd03be00bc01b802d07ca35c208dc0811a32077c08d805f0c4208146ba8d85106632a410b89132206172e01b80351ae2349c14ec45d051e03a210bc05f002200bc87f42058236020468d862100be34640ef82a522f621343b3879d0f3e172c2fa8273108e0ce4345808b005e03a422e829d1b65046e04080831a3235346b08061207e3494308828f009e097c11683071ac635442f991e081030014102808100ee085c08d8c7d1a9a35849358d50823700140408077042e0814347807500b21cdc3108799245e00c40198c7f190e31d408d8c9118e6388c88985f31902467464a4799800a0164310873710b91a3e00280590e6e35fc6468d59275e382a10bc0811a321944002807500ee081402c8737042e1a3c6438d4d0f3233ba347c737000a0164102808100ee01d468c8651042e1a3c6d2811a8d1f00c4045874f0d2a43d43478ce9221e45fa347c4f3231a1a0468c8ddb2159085e6eb8c8d1ab233cc018862d1042022c709874f18ba1a3a08dcc7518fa208464c4081840a001402c87371a3202046eb8d75195e321c057811b0e9e1a543ae91811a9a085c07e829f054e377c422c63b229d085e6578d75190e346408d874f0d2a46046a68cb7195e21146e84081842e081400280590e6e020430f8cb5191200c404591030ea21d3c19c909321ea20ec67b87b500b201ec65084f3197e187c68c86110042194488a8cbd0c8933de002807b1a3211bc23d8d35196e33da69ac059003e13cc69a822f1bb634646d98df51bf219444118df70de60c9c6cb4d35845e376c68c80210bea0fcc1fa8443095635041238d349a83376c68c86f31c2d34d68568da09913187c6388d350e9e43d4205846f191132d665a803118fe31c463e90cd191132d600280590e6e022c3a78695196a46346534cb5800a016439b808b0e9e1a541b8837b057232d48c68d40996b460434993ac8103001402c87371afe323465a803101161d3c34a808119e601ec6ac8e078c5a2092040cd7f196a323400282050106060470380809c3b0a7c8a74e079c0e382c31d8df1a15a346210bc205000a016439b837b06e2339c0458751216e085c6f88e0f84860ae210bcdd71aea085c40f8d2c9be30014041825d04821cdc02c8ce701161d3c87a8df11c1e40fc6f34e0fa29e34626f8c00501060974120807b0e6e01646738d1901161d3c87a8751216e007c6bf8d33191a32d467992bb255a381c2798dbb0c02382c709920f1c1d379e65291ad1a6d35166ba8ca91afe361430d8cf188f6440a62dcd591ac2472c6a44205800a1cdc678807900fe01646a28c8d196a35641028c5a9b5732c46a88d35054631626a2c07900fa01fc02c8d45194e328463887998062022c3cc874e997b17cc34f8cbc9a8b01fc69a874f0d2a460467e4d35823631da678c371000a01e41bd807f057234646a08ca918fe35e401892670eaa361266dc6390d2132de31d90ac993b4eb46a040098012063a641c4d70de234e263dc72f0e2d074e0cd81d298db04cc0024c69802201140024c6586d2156433d86790c1a1c5a631c1dd03be179c2f4802c98bb0a7c34a823498b7046c62cd1110461315681690f098a70dec1b481df01c6039c027829498a307740ef820f00fe00b2627c603008644348784c4b8ad615640ef80e701c2014422f4c498c424a02621c5a303e1310603c93bc987f)) (q (ReplayFast.packedGroup 6 0x484044468f80220014026802f19be1a3c64f862519e114266d08cab0c4a1422433c61d037645b43ca485d9b5e335c6968caf1b26180c09092b490571d443a790b721ea102c2e4862521e234da412c087040a004401790790232342c68787e19a361e8623691a0840b000c0b986351be105ce10280871a32000c42c80111a9a00bc6b081730c4a329c284c12119e108160438d190006216410242178c5a1e82102c22f005e00440b9811b195e32c491c8cb88237017c117812101161d3c34a90f522f6245c8fc8dde810f004400280030236106c02f8633009e0134028802f002e004400c8d190c0a021c1028cc919b204b40458c4f0ea21d3c13990930d2a49bc8bd84430122337a102c05f009e00bc68c82050ea21d3c849869522f6085c0968509253a0fcc6988dff0886313c13980908a13013c68c85c90c0608d470e8d36842f3c9c93b8dec840b022c8e9812d1bd9021e02f8d1919a634ac6d98db7010e04b48e98509252e1d3c6e18dc70d2a19442f7869f1b9618ac41290ff1959046e67e800300220014027804d00a2106c102812d049a046a102c003002200140278cfd083601440178205042e1f840de808f0ea2424c85b882b1b1e49dc694482b80220014028804d009e0da41bb830f0ace156426d802f1a3220ac695920b243e34e42218d3f0e1a4b12415cd190c3a4a6c93682731b8e45e46e747e19b6e34c46cd87998c064ad230ec60324c1172e0b1815913cd085e2b380110ac20c941938513213d08160088005009a331208dcdb319b23c9c6cb924d1bd9021e0de8db7035a06bc8db4081841a013c01640039a2a020468c81df0236000c0178037006a085a001c11b000602041028799010e21741f38c5100a236ca043c0810006046c102879907ce172c6288051009a013c6b880870232048483c8cac8b97000c08d82050f3207740ef85cb217a3c9c6fa8d791aa217dc30e45cb9a92172c02f8d71195a04840458d71279e1f823ccc05900fe20aa102c11b000608143cc8059105701e46bc882b1aa11e66102811b00061e6442ecd5100be188442e482b9962048494c882a90bb34641bd83710eaa43fc15c4799840a17d41f6811b1af2172c9e7879900b61f843f1c12101151f863a783390d2a20ec8bf8c5a8f33329c6fa861d80be21322e5d0791bea046430d8d5100be2362102c11b00060f9c040807f18a2013430e81191a0204841029079193d08163f0811907ce3144027807f0bea37d42e5861b107220ec8c590b706721e64046907904091f8603f8b251af21d0e0908cb08d1f33340908c9e8c3b000c1f38c510102013402785f50fc601fc08d80831a3218743a89093216e1f842e58b251e4e4a4440f461d87ce3144026804f0bea1f8c03f808b040a2c942e5d1cb1be9081602d8cb08237000c040811b040a0044028804d009e172c3478743164a021c2fa87e3239645c469b8cdf0c3a4ad470f83271b411f8e00888391076424c85b833907ea022c047805d035a1e6466083251b0633423ccc7e310cd021e6958cd30bee370c30d8645107220ec85b833921d2021c6c7832519d51d0e00880510d1e013c02683e71a321e646958cd3195a17dc02d808b0ea20ce485b883b04361914178861d0c36371c6e587431b851e66008868f009e01341f380831a32217487784430276039c1398c410ea20ce485b883b103e472c8b88cc90c3a482c3cc4c418116016c651485d8fba424c3ab8839011645c402d805d0c3a32841978cbe8fc7057410d47999a6e34f469c87438ca21a7c30691148d1f076c08c812d024644b465445cb840a00442e58119025a048c85845cb8102081402680110236000c2e5808b011e017c02e81ad199633a46c181bd1aa9172e0408205009e013402880170236000c19c883b0b961a3c02f8c488d1f0ce441d875121260f9c68c8d4918b6332c3288639241645c46b1861d0c1a359c34f85ee8b9734ac69285f5053b188432242058236000c1f380811a3207740ef8c51040a110c22e829d0e861e6404587510e9e424c34a868f21de34ac6a4820d105600b403c85ca8f3307740ef805900be00b41068d248e87020408d8205053a000c1f38c510f321d0a14ecd1903be046409680e1053a421434747999a32117422187510672424c41d90ef254a3522102c00307ce314408d808103be03a489882730232081440f879506721d0e045844580be33f2102d131023234640ef80e9051e0f9c6288d271a4a017c310808b0e9e0ce434a883b105645fc8b882048237000c1f38081010634640ef802f006e00d40198c510236183c22e840301d210541478d3119063322102c5cb053e310208dcd2b19a61844147822d060a097a001c081010634640018651023608140178037006a00cc222846588ba341a222c1df01d20a3c6958cc90c1e100c2698430842f11143cc42059a32077c2328743042e046407180e10fc209cc14787dd040a3c9a10bc74308ca34640ef8dd100c2022c3a89093216e1f840748273103e085c3f147e1888643bc222474388ca04b43a187511c511d0e0968d190ad615842ac856703be424c85b87431a0e43bc22180e904e60a3c40f82171a5d1d0e09680831a3215ac2b085590ace077c307845d080603a421884d104e60a3c40f8d2f1a72018430f85f31079119668c865100220144026804f0fc2) (q (ReplayFast.packedGroup 6 0x4b92654c56308bd089e1138260994f09b43da4ca58b024de2651c2672009328616b8c7485370dd414d4c9f85ae1a9a64ec2670529326601f9296992b04948b34c918c422122160c5490581323e2c993809107017c4414c8d8c3e1912645c05f2361322602f9112840b18041024c8785924692641c10526e532062cf902898ff168c9784c7d871e4ba263ac39f262531ce021924298e3010492447c187c61f023dcc3e30f71126e1f1849a85ab082c16a443987c210e2624c3931891286e2d18a1a8e870e5c3a14c6d808649ba634c06d255d142e31c850a98cb01c495c44f380d613ca631c3b710bd145e308851688f3184c23c4c5d873a4d4a02bc05722a131461d890172022314262dc3b7271931462d18a1b03de1b4c0c08512989315fc9d54c478b4e14f42e04c418afe0f1482593aa964b15d41c7852d0b6242349d24a1b87621c7a4f3c3970b021de480e81e5261640c2499c57902b20e5c0f2491784724512475c59b07561b649b3882491b30e1c16583c0912315ec9bc46918afe1a42433c5950b61217641385b090671644415c5750b6120961a283c88e731ce40f74165815e00e40b247e18b3a061c0f747db8b621ede3b9871e8f6b0ee4732479d832a0eec19842bf85760afc05a92fe8ecf0e2c97147438b02079a39bc67307b11a4606581e68d1f087c1304517809e0a3c11645098c1a37aa27fc05f22fd11e602a9228888b010c30183f4810307740ef8080881b18348bb420585e2086a0b9d1e5046900be03a81168007000c0178c4682370d6412c404b80de31b2017c0a918d234640ee81df01320014898845d0096083c01683e7049e00ba025c099000a076c8968099000a31a468c8445226211740b981df01c209cc221837b03ba0dc415c811b040a012c44288870059081668c8c69013200142229131088611740ef80e104e605cc08d81dd081a0f9c44e802c8237081411d811a881b077c07082732262110c68c844502e608ec206402fa26234640ef80e10cda09cc221844502e600bc6998dbb0477180c11d446581ba19d2222c1df051e0382206cdaf1b6635248668cac805f077c071844301c209cc0ee87db005e00b420685f50476227c83c811a881b227c83c8204805f41e4017421780da085a11dc04309fd05ce6938d71008605ca017c20f06e2076c9d393cb005e24cc44888eb279e03bc654402f920a1ed40178dd11bea01b441942059b660494656411b9e4e049465240878086180c878402f9aa2329c2388d608007046c6858205005e000c1f38c51082e119411d90790232111468383e718a2077c0ee802d041a021c01b808b0ea2424c87f85c907e6110c0748273189e33ea043c0871a9108ee1f3802f18a208ec02f805b194d08ee1b883e7005e31441bd82b91a02077c0ee8465005a083463182050006105c31986910475021e0ef8d25081a021c6274465840a000c68c841707ce00bc6288d0106f60dc40ef805900fa01e43a182b908ca4f3c11d828f04a603a42218509006e022c3a8874f21261a541f883f308f212ac2e49179046a35aa284cceb1a92370c6c78627222511e601b83f30b9217fc11a8d6288cb18cc8a7423b8e86119411d8db3122e00dc94c446583be34dc6e18035189e022c139875101d2424c938423b83be08ec13980e9088610348bd879d0f3e1ff419c8491011611c401b8cac881b34946a48035191e49ba11dc7671a4a313c6a44205823634040178d190006020c1bd8371000a1cdc010840d040a08ec6288079082e119415c8137222e02449e793b314361edc638423b805e340408d80050e6e103402c8d190006020c643803101161d3c34a823b00ee35348bd88591bbd08ee39b837b06e232bc09b823b1bbe241415f922688cb00bc00280210006314403e825306ee0dc4198440d80b200846e88c5100f236aa102d0f30886001402c8737023634040018d19082e321c018808b0e9e1d4c34a87fd10b201646ef917b0922353403b8904823700bc00181dd023600c40198205245e339c639842104a6322c640846502fa0c3420644658006081408d8031006631cc91784211916339c1298c8109ae103637a8c94840b046c01a8cfb1a3200bc08d803703be0a3c23280e882371a3c2848061080a340401780030236092c102874301161d3c87a8de7081a1ed448291ad1be91036030808b0ea2424c68c81df220620ac312827301d2110c22e926f1b850816125820f018207740ef81db00ee44b4016811907ca1f84030808b0e9e43d43a890931bea36cc793862524de180c881840d086e11e493a411b80c20dec1b881db0576046c089811901161d3c34a82048237145c202874322061ed4482811b1aa11d0e09687428d1f000c3178df08ad719cc07045678042448a284cd1900062164284423b8c5e19441bd837121da18bc328823b00091426030873701161d3c87a86951a02000c34785090ace17243128c91255a092c6f345678ad615842ac85672206209465d846f1be92096236847b19611a3e002807703b60dec1b882bb0226020c09e45178c4a18b46b04509880a32749e792ae840b346c8bd8cfc82e734640ef80e301c2110c139828f0a2e349a043c44318b900be6808011000a013c0268051005e000c0438173040a2094126885d00c2142434781bb11b20234433874f21ea379a46ccdc3195a) (ReplayFast.packedGroup 6 0x40d41e346879cf23abc8a0801122990abe3d7913d0d5a09a48bb8d79194203241c982e10506329455e8c030e563302141c3af04ca0b1c3bb877d0f521d943d382af055a04bc14182810d0e017c2fe80350436484c3c74ca184d21ab43d78d7922ee03cc6504dab994a36aa8bbcb4916e22cb41c48d0b074e0f1c8b3d035206144f613486a718062d2465287770f522d245c282c704ca427e5f68e1f875e03cc9b4445f8b12117a6f1c15921cd32866b08c26953b40446e58b5a8f5f0e6484f87af153a1b0c13483af163a32843bb8de2953b385c3618b9d11221ddc80b8add07622a7270bc26916dd1ebe1cc909f0f5d35563a5887099d30b1c5b747af87321ab470b83af19d20b5c1d98d55058e09946b08b1f224633bc11787ae9ac335846524d5584d22dc46aa8e1e9abb35741404e178d5a09a46bc4da1876e401a385c7810e1535e65d48d611afd1ebe3d782ac9a7303245b84d378eee332e1d78ca1a02e33ba54ecce9188509a66d092c11956368465082690cbe0e7c133821f052603048bf8ccb20a244f454e877d0fde30542bf8e16994336849608cab22fe368469b8ccb20a244f46504cab8e5e2072650ca9d0ef21f2c1e4833d194109a608c8ccb1b42414410f839f195609a46bc4ccb9b421bfc69c9167199534e66d08ccb0ce64b046008d371a71332e6d0839f043e32748bb8ccaa307412c1e24ccba2fe332c69ccda10d8644f41c48a9d0ef21f2c1e483c7074e34e28bfd2c1180109a60268268a2ef1cdc960872ea2db1cbc84a5151a58e07126e7c57b22a130361c48dce953b0e2454e857b1819459e32f800323d51fd62cf87f4953b0e2460681e50d22056454e51658af60e248a8c15903c944f696086a7180144960cc93488d830e7c360866f0e29448e2d183b105ae0ccc88091178da606048b251158196078a879c3970d2136866d090f31801444e0798beca21f1b6463f510d872e40da879c3b321e51ce624c8738a1e736848798c00a1230ec4848510185ae0cc26cdc3971b3543fe0608db28e17219438542ab9e6e3ab41558f56a1e70e7c39383d4a1db0a947da50e98d8e0c42873c397206e1e0499d50c1895215b225cc4b902c942f61d7931ca1631a2461250af8e3e279c4354d97872e365a848c267057241c407686812122310a84fc3b7079d42468099024847b068c11e5085868a3d226d0c3bf1b41410628f9040a0f3372c613503f83020cea81cc57d089e1c226d0cd8f1a6e332c61e82672092197c1c58da0a05b33bc58f4d25829a34926f3c14d1bcd40a613582949ccb0e241e34e4787161c1a714d13d1a45387e5678cef1659098e1c382628d4f1a9c6698e1296232b3c4488b108d4f384c3538d371996099c32f86730712412460a80c10d2215fc3be87ef1c2f11546124e138e5e3d726f3c0c103c136ae4488c329af3087c14b46a79af20e241d586a716e20b2c1e387c90f9640443bc931d1bce224461c8c330a660d2c0e946a78e5635e469086a71b562ea2353c38907560b241e387c9202e4044677931d163e30e40cb8e130da60b5c1a586a69c271c7c2cf8c2684c70c3c1c0821504c60a02705cd45112137fe1d093169bf335143484df7a2161a426fac72f1ed937c6112830e9bdb089418a4de7829a05c40f281e10af603245b14de396de22446184ddf8d8633426edc16d061d375e1c483c09ba30e243484dcf8af6079a6bcc3571af1372e2cf92ea9b4b0ea466b4d9384da0e026c1ccbb10e535e66d28d9307160eac16b83b91af20f1c1658239122e0ccc3ce81810da62b3c2d191649af30ee43e487cb202e40443bc8d791b06168c6d7ca1b257a07ba6bcc7cb0ef21f2480883b9032a36bc6bc4dc78aa6158c2334dc38ef20b2c6c24dbb842a0c526d2cd9304ce0e2c6d287051b1d36de81290af1885366e2c08d9a9b671d2c3a14daf866a167c9674dab9a4647aa6d2cccb2092197c6d0c5810182366e384906b0e85365e80e8779073e16044f387430e120dd49764d938e0a34dc6c7c72d1eb93626381826b070133be2d18cee9b0b1f2c1e34d83994a2b3a6bfcca5165935e66528b5a9aeb03048624d7185a21efa6b5c3ad03e1359e0ee82d92071358e2c083971ac20792699c53903ad042e0858d329ac341ac8184d5d8f4e1df26acc3f9274135564f387849aa31b1c1894d4d8d8e0c526a4d01903d9351682583c69a8340641e34d3f87520d1448787e09a7b0fe42314d39868a29f269bc2c9174d34d61ba8367062134ce084802c9a63246c48e85ee8eeb1dd43e74d2f93a227542f74d2d8b422692695c2d9005932a62c483f919521362694c3950b02329483587089a4f1f2c3bc8ca49a4b1ab418b4d1b80a210ca68ad059245a0e02685c2c905962cb267ec04f229933de82583c899e7439c73b8f4f023e3ab2094c1291ced33c616d838099df03bc0f84c0d8d22303214dc29b062d33ae1c0905904d617ba674cce9172e03c456e4ce981de03cc5854ce783fa07fc03a811099bf01442014cd9a05a086a05dc0bb04e1335e07885a103e1334e1658b6e99a30fe429f84de999b34848f542f785ee0e02665c39f05922e9c10f8c9c99930b248604cc1868a3db222ac48708a932fe24f84d8997b09ac32e4cbb8fa20f1265cd031029a1ab426f4cb5875207c2658c7cb195f1de43484cad87760e02655c39f043e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ba140c265055e0ebc140878519de2c72157c2630f4a0abc3d58b3b165a2d241c783a716b623648fc83c091b31f2480883a71b951eae3d287ab170a098c5bd834111b12b3e1b2833494fb126425f48d98756098c5bd80c9072623643e487cb20221de444881e1173a05340ab8a7d159e0d440ca80ab03a92b3e1d58533263a2e823d5c7ab04c632023d5c7a5055e0ebc3d5826505021f2c1c98ace8f571e941578265075e0a043d5909e959f0d041e0428181920a02537c3bb252524762c586cc8f4b0a0c173c39d076e4ce2140c3930ef21e94140873c850729bc5678283123a2dc2141cd39050636ac58f428396e2098c5ed8b1f175233041d68265072633bc14187850ef21e94140c1e105ce0a02709c23920b536ae1dc8239069a36ac3c5887114364094369868126d936ae1a683b10b46310c0f780ed03022af655e87b4959f29bc6d58acf04c62cec1cb8e130752474a709ca6f1b562b3c1318b3b16920ecc1a68e13236e46fa709cdab165a29bc5678263167641843c290dd16b536ae5378ca5233a46ca55ec375122d29be5378e131a722af45b8450d8a1a1dea55ecc0307560b2c1c9826317b635e43e487cb20221de498e8dab26f2078461c854502ae16a40d3933f20fe2af2709ca6f04c60e5c7098bb516760b2c8c551f986822d22709c3971c2647561d591d3a0c21f2c8cbc341078940361cb919696230b7448b4a6f94de098c5ed838f1a720edc1a68b11175208e480691d30da62af461381570b3e07843bb901123a929be537834d076e098c6528777202237c46408b7b0472403436991f9178932066408bc4a3f3167c8eac71d0d020aec1b383cea01b08e41db900c94df0d341318b3b0b020e3c83b88630e9640dc537814d032a02ac0e751d3832a46aa854c60d2151473e16e8380a393413c57551bf90b6413a8dbd017202232b41ba8db6a36b099c6fa886b0f0a36da8d9c26316762bac65283b10eee405c66b8bc4a3631e044329076a35b413c8d2d0652639468685d856321bd46763c08865209d46668308784a32f1de480e903705de40c2891c16326c541fe369917494df16045375069871e15ec0b181e49c2737c45a44df5872e16043bc901d20d136de1d88db694df31f46528a6e9be31ad46b04ddb8ba61b226c9c77903c9246e30386c88e1741fc17942698b020e5c385874284c709a4131834719a51a9e2ae846084c74b04397891b0742098c16b811904d21bfc1dc8df11d1609a496091230d4e37d41a28aba8d4f0464134826312361bfc1d082d7077237c482e89171bb61a9c0cc819312e225bc891802d18ee364a6f8cdaf1be1334e6698e12a2ff0ef41e7512381922d22857ca5d0f914216013801901c137c66f880e103be0e026edc2251bb5382e2d183b103dd37b61d086c30b161c6a621c3b1188524768cb8c0292370d2448d44678b12119c2b184e09237246c8bf8c030d4e2af41348b710596421248dd17f1236465c8bf891b1ac21ab465287772022098c8918bed0b3e25bc4b882d7077a08e448b8333033a1b4c38e868126ee0aec705810a92371604131912304d22d6c2cf917f16920eac1c5891b123a0b5c1de8239122e0ccc0ce86d3267e42bc43583670ef240743da81e52062042c0a686ad1bd9448e1a492c104d2448c5678af7232f0b2c6c7512384c60ee411c9122a317349c3d7517f84c645de1cc9126a283199460a4cd399a6300289ec68101da0af2889c531093a42ee1fc90a4a0eb183433b502d8422083c15d5015a04a0ec42d19014a04f043c9d34e1f8c2219da70bc49d0a6216241fc84d88347068c0ce802c9c17089469a4cf18e0233c26f8c37504da03846d7c04d1be1098e13183471b5d375e2c490ba9b7700440884daf8e5e09a41318f5d06a60aba615c52b185535fe40b84f49af30e1c1e341eda02e1ea40f682ad0302357611783308f0f1e1c286c50d038517562ea86c696232c445b84d0b8d5a053483a49899312262c0164cad8b460ec46564d0590b64b8a660cb71058e2ea2656d017202236ba650c30f0c2a0c4a5cbc3bb06652c466408c26847b0eec11e4aaf85ae32b2157cd0b055e2e1239cc59d0a3e1ce2553c59f204d1c8e43887228f130ec466b46878f1204ba157c2c9058e2d22131c2af0742098c1348ba719d21a1a54ec8710f161f8252ed01114351e8e0d39100855f098c1348a9d1a721e8c6858a5d04d22dc413282af0f52387c6134a9d8b021e8c52e87630f4629741348d0b074e0e243d78a9d0f9129761348d0b07122ea46bf87790f961ebe1d583c68f4f335c5cb47a384d20b843d18c03170a2d241cb80c9198232923d1c269174e33a41cc82630d0f385c064826505ae1a1a157c3930eee1e8c0f082af05011a1e1c98311062608540a68d5d03c10abe0a68dba850709941c987bf0e7a1ddc3c28ca52059098e15786c307421bfc3d7826905c204643d38ca101920b1c6bc8a5d154e0e9c16b82831bae341473c8eaf0d0e1f2c8a683bb0f4a01341314283954e03241c98aaf05062242557c345155d2a9e064839315262fd41418dce94bb1e9c16380ef01e62fb452e9399154e23ac60f4a5d94ba2c4482588249af303241c986c305c21a9c5fa88911983444c1414ca184d21e9c5a48b630d4e0e2468583a714de0f1c8258dce8f4f2e145968b9d0712342c1d58e0a8ecb) (ReplayFast.packedGroup 6 0x4b1610692c4a59f0eac86852cb872e2d3205dc0bb155d4836250920c955f076c5574c4187263102963c38903cd4b161088294a57b15c42b78b8a8f5f0e2c3d752bb8cbe000a95cc19b22014ad62fa8e22a55f40646bc52ada0024cfa3e3c7c70f9d49c61d0939b0e351f6e2ca87da825349c409450c185b20de416d90c0a5030e249e24d39830249d2481c35702e234e2442c20d250121fe4818885058a21fa481c2cb0592240a953cdaf01d14a966248ac4a53b036c016520d85b2483294dc3a9078d2dfe5bf8691142d4a5e3eb888299d70e7c67552938ef2079a948c0a902754a061078258a4f303a409e52778ef2312266fc60f19bd0bfe29682fea4eb165c9bd81ee955b0ea480d42ff8a42149c55642f785fe0bda938d2711cfe049c72b5271825604b4715526f86ea0d9c18b526786ae31d2094cf4f0252393a931c1970a721442930c07500ee4402926c2c7170534ae82c8d2b0701492615382a31e85491640685b2a487177c2e986c6a1d3083410990e894b314b42938a58962b149c58a476587161d9472350e98bda176c874522f8ece0e2c826522d8b2e0ea4914c5b30f0607c290fc52d243d489e1d6882ca43f149c5474f198a4229b2775c59707524df26a8cca11aa1399e78c8e67035e3baa907c80d0b6936de808901704ce0ee46db520b803a00440be51f99892412c6bc43c387560f0c98e483f8bd617643664281872e1de480e8743107e0304140470b8d6e1c2a8eac525030e1e1c3f051d3893a314283cc6150d911eae83c87ab17b541e635a9078a39302343c890f0821b0d7c08685eea36f01d40d54dbb802636ea2b3c6a30d9904362b38027021946d60558258a33b0d5c11280a104b140de2cf80f3206d46661c7857b25ad45262c584d89623064c5885141869e0f5a88bc39b076a46d2677c3af19dd43e62d49172a1230ee48db50798d662f32179c38505e5418631e90f8a0ab09941c6873ca06f1a248584a9d87622a7498e5027877208e41d885a3122e445c1994df9987a45045b7473787461cda6fbcdf719ad3576012801f204d34e629f8ffa99630e8c1c0479d84720d443ce4c27871e474a5a4c1490ad92c2e83087cb06820f2257bc1631dc92bae14986510c2219d2385c38f0e1641a21afc025003e0432156c35f05a2357415647ab8d6e30ca140c65f052d04568258b9c81bf045414087ab01be098c5e28bed0d022bac57b838f07562d241e287c920221c842cf8b0a98230b7c1994bed84720ee48484bc584722ed61dc907093a30eac82a40df8502037c1d18365022a0ef43d5826704c61c544e88221178a091c83882b90d0204245da81a306764e647fc49d1822a0a0438a80df06ca0ef45de810913a20a5c5f690710ca24f04346862f0c6e097419d80a303452fb611c8114978b0ef411c8917066641c40d38ff8977b099c3da49d18f56045414080df06ca0e8c39681090e2a0ef411c907127824e647fc833b034601144e84715877a178c2f4868d2059037e140811504ce037c1498221041a1eac3978bbc81bf076c08a83bd0502099c06f86ff070241643d582630e5e1c543358517077a08e45de9071008a1a34317825c93a33d74731812d1f35037e3d5872b022a0a044e883bd047241c48368bbd0442037c8f68c9c977b099c5de83bd04ce08e43da82dd20e24f040854bbd877a076c6918380976b26944ad897113b2167c1d58ba9a33a1c825c7c023002a038a3d5c1150f560a0248ed017202236da3d5c39b0f551c5664e8715212a088c351891c970b166c2cf8c1e95271c9c98847a7870a2e7208acba70f4e0a0413183af152633bc80b87c916f604545da82c91cc904561c78cef0f1621c480b87c91b9604545f64b7b87462b72549ca9316392b761d993388f4f2a4c1318b8516f62ea456e904f07621e9a5c2cb85075e098c5758cef0f1621c45e24b85875e2e1458f8cef0f1621c483c4b85875e2e148cc8cee970b0ebc13191c910b640445c247a78f4e216a5c2cdcb16152a4e69c872f1a720a041318a9307461cdc5de8b7b170a2e3c1c78cb117392ef669c8281177a2a4a5f1c2c91eb92ef61d783a30e6e098c5f18bb5177a300e16483891bf12f8e1d783a30e6e0e3c5f182c9078e1f243e590110ef21a4485e939918212f8e1c783a30e6e2f8c3488777202242f49cc8bfa952734e41318a9316f62e145d48bf587124752549ca9305920ebc1318389078e1f248088bf5217a4e645e94bf595260ebc1648389078e1f2c3e490111b9640748278c269527098c5da8c03071e413c2c091bf10b6218c5fa90110e9642f4348903718fa2fec5f1814d15261274299858909ba136c8a4915ea37f41a483592f8a33b0e5c8ce51b3867e460c63e4bc59b962f128cec86b10e632ee8068cbaa3170834107825aa16310dc243847e8e17058c385509fa1622e9a83fc04501c534e614083b719d30e6c99c4cd385ba0cd2174c85b0eee0e3c81b82e9206133061db839b07a932062c092ca973b0eac8cb4b718f922d6e808931c8587405c8088c43204a03b416142818502334a13bc2770f7d0b0e34082c296930d0457b48d982ae0782141c0ed18fd0a0614188d905012cb61ce83ce91b30e743d5c3b5267111562bf845485030a045b747a7a02e1e9a3d2c3b3069a0f42140c28119d22e9a140c26317b20a045d342af8c66)) (q (ReplayFast.packedGroup 6 0x116c70d43f58c4e244c34a8837053a017c157830706fe2134648879f0672471c1fa85690c6e0d246f08517192515a638186ff1f62326c22dc28f1c3d0fd6381868d08b638821bfc05f18ae362c3728c4d08b63632183c627053a017c1578d9118ae0c1c6268d8a860f0abc31389130f3e0ce434a8837053a315c02f91c71922189c1bf8627055e0c1c2f98c8c86ff32342f98c970a2e386a14ec9130d2a20dc3cf83390f36424c3138621055e1c0437f829d07ea22a430b83e50e0615a41bf855f0aae083432285f31bca380c83086eb1c490fd662b93e100be322c01b83f524fe472c648852b1c02375467c8dfc991737243788db898bf17d48cd429d92261a5441b86270c420abc62b829d0c8a17cc20a8de4853b0abc62b89130d2a20dc31393e10539315e38086ff115131362f986e51b1a18dc6c391e11af5244e4898626926319148de93cc9227017c8ec43078c2e1c0c37f8307043e386c64b845d0cf922a618390788c4f0abc1298d16855f0abc119825e855f191c106860b055e31346a389130e061c046c885ef0c4e36c401b8d4f1aee060438089310da61b8c28181a7033637540e08c8b115207ce50d85a303e524c66a7805f1bd246443cf8339011604b46e946278c4e24c462b86391ad9315e36c8c5692630df41b98d8d1ad24f0415d89311c41189e380836b06e61bfc37184e518ae189c6b64c57a1ca446a626cd430466083462f860b189a0dcc1bc8631066531361578c57189a354c635845b8c5a01b4380845b0dc5354e1b983790da60cca157c7030e020f9c1574ccf8c2e1c0437f8cce9a971bfc3728d6f1b4e13449214d478c7236b26a1c2330c86097a66dc6e90dde38446fd8ccf89a21b1a489c37906e60cc231cc36b06e61bfc313c3cf0e5108ce12a86390c4e08cc6ec46278c7209546678695049246346ad423384aa092431c8d81199e1a546ad8d731c1a189c15282328c730944124837306f20cc41248251199e350c31c88392126336c31089131bdd336e667869519b608dc1248cfe92270de41b9824904a20ccc1f387030ad20dfc2af8557041a18f420e90611b22355c30886151a96354c6af89131ac9336e66d8413049235f266dc24904a2336c6a38dc500da1bb46f44d7d9a1a01b467f4d479b2a01b46a34d738e06447a66dc249199e1a5466d823319fd336e1248251199e350c381829f1ae635a41528cdb1c4135ce128841d1adf1bb43758d9c9a871a546a18d6f0dee35f420e918d1aed333e12882550dfe1f546cc8d811ade1bcc6c586150dda363437b8d7d084635cc84c85f509560fd426a8041199d366612a824904a220dc31c8d169b231c0c380820d07ca185c2f749138bf212d422583ee8c731c0c2b4837f0abe155c106891307ce18e430b90611b6918e638186391b22472c88f8da28c730f9c38185690e020dfc2af8557041a366483085ef0c7245c49f1c6ed1b9945c68e586ed1c41378670c91cb1b81366630886151b3218843798d649b3321243798e1a92271c0c6cc8de11bde1a4c14f93e3122641cc6e24913922645c46d849138e0231a43cf87e52236139448986ed23ce37329f1cdef22e236426f7c61f0c42353a6f0c7030e0208341f286170bde18dc6da4dc58dda35a26dacdb50dee1bac6d44db59b6a108c6ce4db588461bb47024d999b3236546f091cb0dee36c42118dd49b3336646d189131b8a108c37b8e009b33472c6cc8d4b247236d26ccd3e32472366437b84231bdd4f8e6a386f70846355a9f0c5f50be637229efc44b0bf62d4424a53b9873a4ee2878c27b21e1019603282a302e718840b947238b460ebc86e86890f161c8a9eec1590a1a373a9d6c3ab0ae64eb29edc5270ade219a9ecc3a90b2e435a9ebc39b1be94f56078848924591c6638c9030a7a7169c1db81fca7a300dc2fd83f4843b180c10e51c984f647228e3c031238d4f3e01a808aa79b017c045511b8c5a446a421c451007a210a6a2cd451ffd4f2e28d8832a48b491499f53c98b0613629e1c5630aaa13623dbc5950f6d0fde2c484d8843b08741fb53bf83c642342d753bd8a5a16d29dcc7250e2d407e2c1852f203d0a6e1cf821f05354ed62c085ad211640c29d9d10d2763442c0f753af98fa442c3f0535786aa4d5a9d6c38b10ce1f6c414882f203a1f4472386e907894c0616b834b26014eae1cd933ca74f16ac397465d8cd219728cbc385232d4e962d593818e5e1cda9bec5910a4216c29bdc38f03c94dce1d787daa22b15fc88a4ddf82e2377a64ac06719292cce01a8b32a5970e249654b1186a22c425c2c5951709372e1d78dca988f160c6234205807e08129b4c38f2749142e03e850aa6cf0dec001865f06d20a6289fc0351e4d40b6021913e857f40b415f53378b364cda8f9c07523e54b761d592dca6770e2499d50cf8b2a433c2d85363a6a603a278cc52d1e314d4e0118176a6a30e4c0f34d559aaa3ffa965c39325954d2600d801101d14cee8c181e6a44f03bc913506ba0d6436299cc3a90fc1403e4f3874306ea403a6b5c0ef1ad54c5e00d801101c14c4e32085eea617165c3bb8779202e20a40f881250b65337e22e8cdea6070e2486b52ff8ac6155426e52f187421c6a922d24510e11ede3db85b2a5db165499f52eb86da0d8c18852e98b2a0eac86b52e58046005407252d788a239fa0a3c14702ed) (q (ReplayFast.packedGroup 6 0x1c1406985d90d8e13ec22f86b31f41034e069853b10a906261de81fc81a7010401580210032009c06985510aae15642c4898909f60a6c43580410b02179c2f085d90bd6062449c83db08ce232c42d8863205e1d2c47b8c491b6e34c20c4cdcb1349034e02080d310920624435853f0a62232c4e08c810db2256c99f92c112e111fe16b834713cd0f6e2c085e70bc217642f5846710c61d2c6248c7d07b5119e2f385e10bb217ac86c907707b734c48f5895a83130f941f5891281a7034c02085310a760622069c04110aa034c0c4c8511381034e2c780d31a5a23da069c1a727510106134858101a6062402084fb07ca20a43bc901d126244343a19031122a053406086ad0cbe119c4dd418989f60624414829b8ef240743a1845112290626134858101a716d42d9858f0b2e16442c983e707d623bc4d1852d0df102c629688d0808309a42c086db10ee13ec134858107b60f944138829213620443bc901d126244343a19031122a260c02082190d5a17fc32f8c570faa1f6428c853f0a6221043ad90770d5e22ec4c3894d029e164414d89810312034c05780b1235211fa14dd10d0e8603040a68ca50536244237cd263117d1b6e2d9858f0db513ee13484fa8db70f9c1f585b50b664bcc2968597130e22ec93188e889f70f947b844078bc217ac371426989f609a42038c6f1315101e20382690df21f9a134c40704d20f9437c86db136a34247bf8d07113716ec2dc90448db709a420386db0a76223c43589a5138217841f385eb07ca1b8c36c881b08da3f6a428c59913491be638285d90bd612ac36386f88e6b1dec40584be8df30f943598f7a8db714d429c85311196378c4da440784d214642c08407090a223c4148c4d0a7214c44ce8de3117d101e1348581080e20a442886f9190919861cc83d4880f1de480e83e5080d13ee134858107ca311444d898b0fce32144148779203a101e3a189150182197c2318c5e8313031433087330e6a062420386db09f5321628c85b1189a164c298899c931709a429d8c8513051f9e4da898b0b121f9a44dcc45126220a442886f998de09a428c85811bc61be429c88cb0b62164c45f46f98d6609a428c858107ce0f94626889b138210b432186d90df1313662685b098df09a42a08c851bc622ea633c3ab0789226e8df8de318de029c465426984d20f941f3842908561c142ec802b003217ac055825701520954633889b04c631bc3648175237e137c4da4c678e0a179c2ec802b003217ac013885502ee1b1c18a8c850cea038c6338983237e2532642c5850fcd319e6228c6698df226c131895a98cf0f946338c6b889e3dda633c3e51cf509a61f2859504d220a43bc901d18ae223c3a19031122a030432f84630d66260a626c5930b22268a4d9c521136509a62c085b107ca0f9c21582690a4e14b446280a71899223e1cb8779203a40e43a1426984d20f9c1f2842b111e260424588950a5a029c45f488f89121214447852d014e22ea62fc9ab090a264262bc779203a32e48864c4d913212244ce491392261362622c44d0896366a498c779203a443425d903090ab0f941f5858310aa244e26d88a98d5a05346b1485587ca0fac9e4484987ca0fac3bc901d221a40c40a686ad09c11f9e1f483e5273a11843efc65f0faf03046cd445f896a12dc6b1426987d20f941f5858909b2117c23086ad0cbe0304134476f808a346a2fec5fd23911bb62e985dd0cf11b9602e8035036a023234bc6c3260108662fd821889d313a478384ed1f1913a627584e91e2518fe2fe90f08c4f0f5c1e7839d0e4d18562fb8c8c8ad318b40968c888acb161c9dc4517872e413448a44738a5a4eb21f8c3f107e5116e310812d12610fd615284fe87e31f5c9e6437f80ce11bc8c24219807a0862183c47310010a76030803303760232119c233053a091c125820d06fe185468b83071a3908ce1198d0c86ff1c0c38083e7262508ce1bf8233053a091c31c8c6e86ff0a7412583f50e060dfc30c86251c1a08e434b437f853a092c12383f51b3e01841f886150c2e38446de86e90dea00dc70a8dfb06fe1394281916f0fbe33d21f8c29d0496091c1fa8d9f00c21014380855f0aca116c6de803707e238443748e1506fe13948b787e70eae023442a8503036a33d21f8c037053a092c1238d9f0e061c0437f90790d8e087c18684ab19ba06ec046875121264f441f88e09088619f222dc29d0496091c6cf87010dfe364431f8cdb1c290fd614e83f51b2218fc22d86f30dee1bb47028ccf1c49116e14e83f51b2218fc1238d4b1b510fd614e82471a8e0fd414e824708b6145c31c8e268a2f018414e87010dfe185428b830d0ad249fc3a890930d8e12ac62f4569837606d4661832f0dda339228bc7010dfe41e222dc3f51b92116c0d681c1037606d46dc8cd519da135485a445b87ea372430f80610a2e116c8b745178fce1f943ab883b011a432c4248033190a370466a84f3861a145a22dc29d08b633b419793e288b7139438084f3238637321fac29d048e0c1a1bfc70123850c1e3798d46853b0a7467f42af8a2e04f214ec307106e1a5411982af053a189c62b8c670dca31ac194876f18890c1e11982af053a189c3108c5718ce17cc322429d855e315c31389130d2a20dc14e82af060e0dfc648879f0672017c8e387030dfe4f841fa86e5192e) (ReplayFast.packedGroup 6 0x4f042d98827202e40440f880ed227621f44a0475b8eb603341b989d518be251c48949b38e4e3302468c35b03cd21f66e589aa8eb726441b989d50eb627642ba88d10a5a21f42d84851876621424c8c3b719d20332465c52d119524d61da907091b74924155487d904e405c80880cd27820084013810f227621f446d88ef19de24d246dc7891b96236a4a6c373124315d44ea49118b2a2532474c8292779227e1c98dce90a30d1c934484387621f823f3c52713651d6e4898745873a4cf2066c0cd124111ee23d8eb48df34f046a18d4a8bcf4f041f38f8f08da3eda066c0cd0bce333c06083e707ca1d6c28c837313aa15d41c981e70ef220a443345e787d20f9423089df08c51146567933c81cb14b42d840cd8bce17641f3801907ca009c3a286790df210b43f38f27049202a4072885108a203347ef8e9f10863f3a228d3c11d463f4c13e8450819b17c400c802701ca0f9c4c88921113e033474d8e911c463a3a428d3c107ce0f947f48ff31fc23fbc7e292b51fa11f9e428874527821f9c9db8fd288a34f041f28fe30032009c48884510152039475147e790a20f9c1f286f9085a1d14490827f04f63a447e5916b0fce3b0a428c6f90bce176433c87451fde4f047f98019004e3f44074927b1d411be63a2837313aa1be41f283e70856179c2ec86790032009c05580a901ca02c442846f98df2109c4744ce78b2a4e22474c019004e0394094889e90a34f041f28fdd1fd63f347f68e9d108717ec421474586e6317c4ea46f9884e343409e4639875e1a2407987f488bf1d143844373a782179c2ec83e70852117c39285bb0b720dcc33b86f911d234648228ddd1c3237cc203c46d13550dce203839b278210a422f85b90b761c940138ced0cbe000c82283730c7221449e98ce7064a41c2428c429278217842f5853510a133b669686f918a633b48224407873610a422f85b90b761c942f385d91a5a037433a8ced1136076c2034ced86fa33b2203c4290a6a117c9e08725080d117e69885850b0e160c2ec85eb0d8e10a42a887a52282117a3d2c39b0f49117e2f385d90cfa23a422f8ff69a6334c46a7c3b326b5352e9e083e71f023acc2388f889a8f03c48874d4388de11b475e4d31a78217842f585c30b4a169c428c6e310a134be06e8460902b20548204d2d80420014822836b06fa08cc14944bb89763eea68ec0cb1a350b0624c81590582200268dc3ab1a2f0d1499d4d11820e29ba687c34f20bd343600c802701d1265e1cc89969a13165459248cb91964da249cc5291271330e13d823a8e7b041c39e49a386ce0c9415c499d818204e24b4c44d08963a1245fc9a3133a22fc4778969068a061c64949df8bce1764661867891d323a44ef4d07874e0f1a67fcf7125ae3e5267ad293105133b6119829499cb056488a4cdda706312266dc39304fa079a66ac23306fa0dac14a4cb987ce0f9465c4ccf8bce17641f483e5210a11842318cc38b1a19da65cc0ab0855326e0dd8ecc930326047ff45af8aea16ba64bd33920324f1246bc04111ad324e1c493dc992315d41c493d89917373c0ac91509913268c0c388be990b434c1e24c6fa4ee20a262bc4850b65313629685ae918b14b429388c4988b4b9c41441318aea04c24ecc5930b2e23ba2d7c5af211a4da24e0c57b0d6e410a4dfc1e50ef21f2c63349bb8d6e3b924dad069101e13024d2d0352789260e1d58982932f0d1c91a44cb8732132a4c5c3a10625261e1f283eb0d86162c2704983870a2dc45ce49718db2418c50d494787d20f9433980dd210524062d49262912b029c0ec455987ca0fac26dc58b09b5117e44a845f0975132e16b83470625117e28c85830b1616242ab855907d2132c02088d7132e276422f89710b6a209c414882f202e1de43e8936912c624048f5894692030e7c020898312fe330448090dd135d260e1c483a7078a0cf4994497193b212144d7492585ae0d1c1d9833088bf01044cb85e70bb200641f2802701d219f449280d118923a6475487790896117a465d08d0b6912ee4b8802b003205dc77488950b0e232c2c688bb07ca260c7f384bb1375232e4da81591195260e24289869177260c0ac88ba930f22fc0ac899c92e30f944b88f7e930301044df815911ad25c6015801902ee01044df84bb1dd1256e1d790ce912b348c6909044910f42c484d877690fb21f444a90dd110d253624585b2927305649df49318e3e1dce3b985ac880f101c428c041135e24044e686d91f323ed42388c7e885310a41f383e50eb515ae2c386ff07d20fac42844299226161c00c83e907ca009c21486f90ad61182214c5e70bc2244c34685870dfe10a41f3802107d20f941f580270b8a1c94215824f015624e42b691350b4a043c15e89309273008400c9131000924c644f89c712f2250446882c911d5143e2d2850e922701044ef442987ca0f9c214485183b6214247bcdcb20ca1d9a474c9910cca248243bc5a50a21215637f872890a3169c2b64849877a4e323f3c47b13550876021821c8fb30f941f591488eb702a4215473d877a07fa37cc58527391b6e1a093c489f70b5c1cf932e896341ac624446786964ae222fc8290b690f6e104820b0e79034e8088dca8083010406985e70bc217642f58d2e84d312c440040d384d2034c14dcd0f1a22226c7cd40d38536034c4dd429b8bd6)))) (q (q (ReplayFast.packedGroup 6 0x343652684851485006e00d801101c533b61db935a921f243c0f74ceb85ae0d2c1894ccf8afe032c99d46538b4e194a662c3a7058a47e265cc3a9059235046b54887910e1a42644c3a9071221ac43888730ef21e2c3e881e7188604741e3465d84de197263dc1870a4649d2634c3bd020e07e262fcc510f911e0e3c487830795315635b84c0833f12940cf8512973b148c4194acfa1a616c24efc3ab068a276698e9001080d11ae235846d0f8621ac38e49d5a7a6255c63149cd87164c941e349c7871203246e193508ab3099c2ac49bf84ce429c2acc2b920ae156414949b5871226fa4d7c14d0ef244323bac1c50eea0f124d5c3ab070a16048d9499187521e1e3c381ee930f1de480e903c93030e8438b497f87120d144bcd1831b9d25ae1d587da92c715ec0b189b48e73061c39c4237806a017c62a8236850f0a1c146838087e300dc1f84957816a013400c494d859633dc9bc494b8c6e4254328817e8cfb055c19f8cf703c1142628486510d7619f23f1c05b0fc522ee0d788ba85ab460488892b682473e6475f81231cc105060a082d50ed6063a4a3c56f0b61250642d8863202e1d2c0f88165a21a05943a146538b0a170a309c05119be100c309871a8173194c05c844080330064810492f803233aa490c01924e1244e00c8d2a834700640d1410b8032042a486c0191a290afe00c82be920b00646f54509803214220d2c019034905be00c816e91f700649cd48ef80324cb2472c01923e5235e00c912a8d7f006435f417f803205fa2f7c0190bdd00b600c802c918b44e41bf44cf8c5a01b426792a288bf15cc2ca845e917700d402e808c916f2f7459e8665177d22c630286769133017c9e7488d8b024cea41fc5fb008609ec9dd47e798421a245d143cb89120f2a3ecc3a9071215d40f387792616361237cc33f192d078e0ac81e28db7006414c8295016a42aa308c0190772099c16b91eb1ace077c9b38daf005a498470745eb872e03449a645e186ea0d9c18742cf84f20b3a2ecc01901ae4a722b5cf031ca206bc76a4559803218446f54081803202040024551802a45a225dc5970b6620bc3e8838d0db511ee6e5901321b910a61a083e880970d2c92d4041867a424200cc0190096248200cc04b13aa006465c85190a72219c41390110096275425d804113b24d044e343eb9ffe101c08ac14d247503361658d7880830064066804113aa14f42144041897601041c48575022a00644338827105e40443e883eb07d24bb45ce83bb032a0cf4369926912c50fae25d81150aea033443388290ef23ffc0a680190a7e15621f3c57507cb219c41390112681045628c80cd03b612ec1c480410a420f9437f858b0fb2156482286c3029a16a44ab81151ffd0f9600c83e707d624044e64307877606541a59268819b012c00c9399060e0eec81781950aa2275425d87e70bc217ac37180cd07d20cf419a926906ca20fc63d4307809627542ba9399097603342ec85eb07561f9c39586c70fb63eec37483e885371b6496e404b80960062087c107272102c616b8cac8097150421440278b3612642b785ad104e4044408871d060e13d2010c0cb1cfd006600c89d508520a6c00c89d50852146402580cd0042009c29d8535122615ac08780b080573e5c23d8f80803303341f28019111a20a43bc802b0df222dc1f48fff116205344c346f98b5603349b486f91956252a015c0cd07ca006402088d70df225fa00cc519003214b446b4019805600642ac87d90d8605d2446c57510cd21e629686f9868a0fa62ba86f887cb15d402588c5111a0e2443388290ef226041f288791b9e22621f2c38903ce03040f283e907ca1a4445d858d08c1223646285ab005600640bb80cd009622dc4b5888d02b2331476e8543019a01044bf86ff0aea16542d88b252712209c4a5890d273247ac80b88e519de24ba46dc33d080d22fe08383bd214d226e1c2833f07891d6e7759159054e433a37cc8670bcf20bc3e884078712319a058c6f9117d012e058840708524f0406683e70bce0a6c39486ff1136012c48289aa8bcf101c3ad842900820a6c2f389ae8eb7101c21485350ad61d6a203c0cd0e5e101a25dc0cd12f102c60588119097522c645880cd068a0d0c4a548b1819a22dc1a088b090fb3d8c0dd8eda897703349e083e707ca1cbc7db8f7f1f1e398c7cd85e70c4a00dc88140b18162178401580210bd610a429a84bb0dfe15ac0d586e310fa226c1bb8371066921f625d80b10b0e17842f584290a6a1b8c01580210ad606ac1f383e5085a14ec00c817710fa1c5c41f833705ae092c187487d8bc217ac371836506c60cd225dc4290a6a14ec2ec85eb0d8e21f425d85a70eb521f606687288eb700ac01081ab1f363c542f38c8911dd02c606680b1080e1d6c2b58728880f4f047db83e71f36101c7c740b1816204649e083e707ca3edc7bf8f8f1cc600dc3d08f9a816302c4066802b004221f488e81aa90fb0f9c1f2842d049a390408c93c107ce0f94129813b10fa3cf479c8e4d1e763d0c01b87a090fb4f041f3887d11b6395c72a8e5f2472393a46dd3c107ce4f3c3a7869511b63e248bd8f4c91b70084013918718d121f69e083e71e423cbc79392391e4902c621480b10eb7033439740b1885227540588fa486e703b446d40cd929a264447d83b106e627542cb875b019a) (ReplayFast.packedGroup 6 0x16946208979132626f42c2849d061615b2180c33d1b4618742ed8017005217b4458861d1b460cf41c48da70602234c45283a9278a48bc6ad87cb11821ab44d748f192f226f2180c3ab0c3a26641c4833d078a1f246d386d30b4a23c424e8c5111fa27641808303203d23c61c483c50f92405c4bc8da30bb6083c00b80290bda084c10681770d8e23c418b8e0b06c640fa6d3d3990c39266630e89db07560cf41c483c51ab61f2c3568779203a44340a6901f25c20e241e287c9202226642cf933e972f1ab45cb49b786020c0c80f88cf1bc626da458c6c902ea407c45882a3137a15ec4da4da38c3a35ec1a5833d1b46241c1c48da7137a356c1d283a9271a23c26d3c3891b4e2584834870b0ef20d749424da78712356c8df83a507524e3446e4da38a6e458a6bdc20f041a46d213ec581071208341e28d5b0a2e4cec3e5827d050235ea63bd13518a223f24d7c77918ed1d962c08389078e26bc3b24d9f85021e126cec39f1b25231623788c4916322c46cac2a31ac5350e1a48d4284ff083c108827f278e0aea4d7c6ad0f9626bc18a4d93842608346c5c31111520c3a692c14d1b2527661d58389042608342c08d5b1a4a26d24e4c5a703f918761d585ed0bc61b8c107821313920cf41a083370666060430e83630776276446e8953263a404c70549d9842608346c549c9875636544ec89c89b2b0eac1c4820d0b0236546ad89b50d5a1ad40a689531b330d2418a4d95875627626c8c58522690c2e00b802907f242ec9e1830b02e9355e3e490172022355a6c6c597121d362e187817121d1361e2b989a587160d044d290769b03422c9be4d7d8a6a17126b6c77926d135a62b98e469abb474c3e44d5ba2ce0f124bcc38912f1355e621913d2049251e29389469a77165c2ba83c526761f24060901703e203b409b4cfb8b2e14b463cc5730b6131de8868b97829a407a4c8c52b27b9249e1078211077a22aa442c5950e411d8606481e08d0f14a44a342a385461a1c46042a382b2055c4a8427f927a247c162897482370ecc08d41cd8d6a237208dc91f2582176c08d86ff0bd219dc0e685db0bda1bfc36487611c3507362ed85ed0dfe1b2410687611a7609ec6c5411b82360844109839d0702247c49380028237176c2f6811b04fe0a8c1cc83cd110a1b240e68761119e3bec0ab895e910b0d6413f42a3910a0a8c10882130702249e106890b99f609ec6804885a58209fc08d85db0bda1b246bd81cd06b2242a0e6c017005207340ba427f923e0f3c08d82a3073217b48c5891b002e0834012876104fe02a4070427f910a09fc13e8fbe910b3a3413d8e9482370a8c442899107ae0e642ed8017005217b4106811b22521b244938d7b1eba09ec79a4927841a3f5c7e089271df5264644283d4924f09ec6b94885854608441098885070222141e7820d0bb6005c01485ed19f6340413d9009023644a46bd86c9121735cc77249079ab622c635a8d56910b0f3444248ab820e0ae2151c00320b222ac1cc89070bd2083c00b82110bda0834012918b1216246c45880e102663d547b38f2d1e823ebc15c8ebb05da0a8c49349078732005c01483cd22522e5c4b089071322366a5cbc5db0bda1b24106915a91570e6410780170052083463b890704b2046c8948b97115531de1cc820f002e00a41068259023644a44c88d9b11a62e5c4b049918bd2176c1068990972f17a42ed81570cee3b824c8c6771ac9046e107820d0235242e2f488b10bda08347428f671e5a359448d890705da3eba43fc21104260e6c96292bb07011d864af86b513b51a1e0b188ae8c3b083c00f802904262e5c0d544d58b0a4c121afc0a511090bae2ce8187132107b61c791b2838f15d44ac412f823217a42ed820f002e084c10680251ad235b417586ad06be1874198812f06220c541d0839901c2071c7398e790cee3a14485827b1ced04be6b684d50c3a084c10783331ad20d7c0418907025e4e648f4412f825e04646ae412f91ba084c4938d7d04ca0eb4163812f03da1d8230ec4d506be020c17586ad1ada35a410683b307760ee4975894911ba35f4493890705961a1c67744d585d635b46b48119002e083401280e11ce60bb473c435f9ada2212175cd6905d60ecc1dd83b902320d7c1078017004a038473a8e6b10fe39da175cd811ada35a408c85db002e08442f6820d004a038463c8e7318ee39e48eb84ab05d613542688e6d1cf639bc30192410c390bae6b48119002e00946c080e118ee08442f685db18f235b4109820f06620e048eb8e791cea08347398e811b0e39b417581bf1ff622bc45586c31ac2234a6c3c4ab0616135c3688e7b038e010c3018e2b252e466a6c0cd690232005c01280e11d0d35f646e80ef124d21fe43f82a3125535b608c8017004a35a41a4834d06a203846b64acf959e0f226bdc9070d6a248a6bbc8af0d6a234a6b6c017005205d47368d731aee055c6b688b29aef35b44a44d73920e055c4554d6f8f961eba6b6c2cb1ced35a6064891e9acf2ab41e4490b91560d144854d659aca3cb413c8f549acb09fc13e8f209abf234c4b0833f12f9356e4b086b71379355e35989508143028411082589aa71b0c92a4d4b8c6647326a1c239218535062448b5c99eb0d6c67a4d3193e612245544d2d8b564a3454f4d2ba7ae20a268cc489161934564ff848513f9)) (q (ReplayFast.packedGroup 6 0x3ea404490b71072106416ac6151f190226945881f0c7e3a241398fb108ba45aa02dc6351f52022479985f700b6398420c8f8d1f320dfc8be8c8c80b70224799883f1e8a18d47d48ee7007e016c3f192a905aa1d4419c8e891f6242dc41d860f08ba337c40f820504e63ee428489c19f6a186c95142d581123ccc773803f13b618fa044c6351f523b9c04480331cc2092416a40898112398412480891cc218d47d482d59e8a46043cf87e508323e341bf8f98811318d47d48ee7024202240dd81af1ed63c4c1928f4523021e7c19c93cc81130b547a2808912133e3420a8247113327047d1408985aa3d14090869901123ec465b8fb48c6b226420b8f8d0c6a3ccc2128e6104963d1477381bd0066017c959808c8c6b3e6431a889988423e8a31ac84d1e8a146477386351eb61094730812d037a09347fd89f28c6b3d6c31a820f007e182408c84211f46109420b8e61027a3e340de80610f4217f464c8fb51f623ee43288cdf08ba1afc33a484d9eb620fe41f8e6111323e3442684191ef921367cc884d1d7e20fc73088991f1a107c2e68fa91d121884883484d907e398444c8f8d08d2107c7d4483f907e3ea45d48f7d0c06017c7cc812d12120fc46278fb50886112c13980911f6120fe5d48f7d0c06017c44c8f8d0c4220fc553884d1f621d5614f87551f692ea601a8ba91f5217dc63bc45b1f312ea644c8af7882e3e32553c62109fe1a5455349db8f2a0ce43f14899913239844ed8f9891333e6401a8af70c5a01b491c812d1f6a226431787510e9e42dc34a863f046a38747d84af79f5218b40369213154f17dc41b864493b718b48668ebf13b63ea42fb8c8d059a20dc91b8e8893b7433475f8aa71d12011491b81330f1e1f5481689da954f17344edc4251ef924260968899222224224ecc61b041e04b43d0883d0c8a3e3402e883b1e260ce44ab808f1dce06f48ef85011f45275e37b8fa293831bdc7b5455d8aba156c86f8de7217526fe2698cde937b04fc0d8818e86370c9418d814a936f07744779366935f4da48468b9c93330eac2ca8ba8932705340f442438772099c15c82430dfe0e8c4c988ef03ba473a4c9c3a30dfe0ee41339367218e26fa4c4c38921a91ebe09287ae92fb0d0410949518aea0ea42cb852d0b6249d4414877912a225861c4821292a306c47ff49439dde06bc7344131891204c2485c90b00050a1e1198286927b14cc6a946f9870a1be20f1c57b03c517ae2bf85ea924716549a0469782c627020cfc5a9033d11661d086968173116405c491f8cda32f2156c35d05590dde1bb90c091430e5c89146ab875e2a9a17bc23305ed0b7e16f86aa913b4bcc1afd335104d0b961d480cc854314b46474213990a16c2012c3a30ce64bea00fc91f0422084c00f839b258a197c0018025054a25620e6cd9b128500964ed8211041a0e6c14980c1258a197c6cd401f804a247c108820d113a4b1414b900507060e8c06081cd003e248c4be401f839a0304180893d05920e9c45080dd003e0cf4150835f1abd0a86060820f041a1d0c3bb878110ca40c417282ed0f7e0a8478f48a1914216041a0933a927b248c4a1489d804a247c4ba82a50cbe000c108821312b2254449e82c91139256637f8cb092a311941c1839f039a24f41d389db0b0246cc48388ce9283032c6cd49238b0246c43a148db8422084c37f83a3258a197c00182a5070100962f485e3041e08441dc868d0575007e00b801f0052009499d88db0aea2622483c3511af523f66ab93c491e3310c153902491bb1a247db44658bd2176c108820d0526119496243738b4e15042df42a587760ee42f485e30d1a083c00f8025022e24f41b982a491b715fc99d487f90fe046a460c3890752165c64883c7023e406a458c575138d22961da887e854b3aac75e82a51d5921d61c48d4482630b1c07981308ecb0e3c34846cf868a0d0445746c787720cea30ec3890cf912e60778d6688e70e242bf81e48617161c89a42038602275a0e6c949061612ac180895912c21b1c1078213039a0eec1018d77032a0cec36991e90c3a09f63e4901125d9080e180895908e625820e6c30b09560c044ac89610d8e15d4367830112b20c2c25589610d8e07342cb83a90aea21d41c482031b1a09f499d8d4522b2359c09f852d00c612e2367c6e90dea25aa363c57510ea080c6b18d6910b6218c4329017101a1f449be89530c3a23741d4859719f607c47fe8063027e250230ec20f04260eec0d388db06610c2e180830b12b225844a8852727590c2e014801702fa241c2ed85ed0d9e2bdc1a08389137a0eac6ad4301802e00a430e8da3060214bc0bb830b054614bc48385db0bda1b1c772430b8616368c30e83010a5e23042ed85ed0d8e00a400b8177042608344db83168617368c30e83010a5e230419e88d3075623c2180c3010616229445883bf041a364c1b183ab04fe1d92460c5db002e00a42f6820d02ee35323d1c3bb0f4522c61858da30c3a176c00b80290bda22c2452c30b1b4618742ed8017005217b445288b18d9205d480f89071b29229618583011b390c2e1808da30c3a234c1a288a5061643a42c1849d075616941c483c518ee1f22185c61d1b460c044698345114a0e7c1858922914b234c2ed8017005217b4364817512c2407c0ab89071de10c2e1b583691b46234c1a2861d0756) (q (ReplayFast.packedGroup 6 0x3d140228e61007e3df401b808f10760ce43f18ebf00ee016c7cc842d086604b43208120815b013c899408f811e3e8c0328f4500b63ea401f8f7d23963ed431d80451cc200dc2fa86450c3e3e3403f8f99025a02b404587512126436c74481230276016c7d4803f1efa3e640228e61006e02b40458751212643bc85085351a19048e03f863b056e02d48509399022d048604580ad80ba42842808f12811f016c7d4803f1efa472c7da80651e8a011473080ad1f621bdc7b5808f00ba0812047c05b1f521bdc7b580651e8a0114730803f1efa023c1238f32811f00dc13d85fd0a5631ca032c0451cc200fc7be803700b63ea42fa8c76808b3e640328fb11eb601147a2883f1e66012402d8fa90c4200fc7be907b08d23a2475f8133051e4532032c05b1f5201147a286211eb600fc7be85f50c8a019441c8ebf212601bc10c8e89026602d47cc92210002468c0b940459eb600fc7be8f99008a3ec42258cc3011d011602d8fa9008a187c7c6841d1f46186c7da80ad80b63ea43788214808b02b401f8f7d00b63ea42fa8645248e20dc22190f51f32112c83d8fb11d12011420e8f8d06fe3afc883916b051e3cca022c03f1efa016c7d480ad0bea19147cc907b1d12491c41c9093216e110c7d186f118e23ee477381211e6602ac0438273008a05ec05492e4815b00fc7be8043011f0924799408d8e1a1032044c2dd26c101ee2f2867880b7016c730807b01123d1202dc07b1e8a0a1c02d82531ed5016e03d8f4500be00fc7be803700b63ccc047879b0f3e424c19c87e5110602347d181ad037606d47738f130286106c3cb8f8d1f72446c89085ff0b320fcc8cd84370aee12bc40a408f80f63d1401f8f7d006e023c3ea87dd0eae220c7d1841b242a3e32047c05b1e6601ec7a2805f007e3df401b80ad1f1a106c7d191951f323ee409085c90bf608d40478fb0824300fc7be83f318e2112c2268ee71f6213cc74440ad80f646347a2408f853e01ec7a2803b21da3d6a02dc05b00f700fc7be824f1cc200dc1268f6b1eb6092c799808f0ea2424c85b84450c7e021c93684ab1f6209cc03d8fb8811f023c773803f1efa093c7308037049a3dac7ad824b1e66083c3f186e51d7e3c4c4ab8f990b9a3a22047c03f1efa093c730824d1ed6092c79987991f3239840968f5a80f745e47de403f807e3ea403d84251cc1022612a8286807f023c799807b1cc23e642118fa301123e3430f803f015a20dc87a91d106fe3c4c75f884d1e8a083c4ab8f5b059a3a22056c08f1e66022416a408f80f6398401f808f1f72135c18680ab02f1023e03d8e6108460a72044c07b0832398203dc0891f522bdc01f80891f5201ec79982531ed6023c789824b1e8a10847d181c1041a02b475f89571d124acc86540ad80f63ccc0448fa904963d142108fa304a63dac0e08f5b1c0e0484955879e811f02247d484211f4601ec799808f1f1a138c1258f44811f022420b8fa880f702247d48af701123ea42108fa300c2101401a884d1e8a01ec78984e9036e02343a8874f216e43d48e884090c4a3ed40478ebf08de3e62047c2b71eb600ec31f8fb080f721347a2820f007e02247d484211f46023c2218035010601540a1832500f63dac0168b33015a1d443a987590ffa3e640938ebf024611bc2484127841e255c7ad8e891c5a49ca047c05b007e02247d484211f46105c7c684791f72023c1268f6a811f180401a8b3305da4a52044c1271e8a3e6404781271e8a02247c688471eb5049e15a83f903961d3c34a84ff053e049c041803f00aa2134799830500ae3d6c990918102fa482c8f18ebe856b00fc23c8fb90de23e8c2699289050d072e0e58287909a3cca0e5c127007e0c147ad81cb07f205e47cc81ad2561072e01f847925120fd47dc408f811e3cca093c1270c86020c12f4127811e190c0418260811f3d6c0448f8d007e347c30b82471ed6023c7da81cb1d1200c409386991f6224143798fb919661a8c14382b50d25072e7c681cb1e2606d44eb861f007e26fc7cc8fb10f664ac20e5c03f00aa0bec7d184d30396438a17dc0830c861464218408f93ae018401f84d31f32478493585f11d12337c7d840899eb63e640448fb50c3610547d1803f025a0bec04786f70de20ce47b58fb91f7a20ec18484d70cfe191438685f11f610bee0e081b71ed608161928f12811310547d1820501123dac7ad803f08f2110c17d8cf91f610bee2f882471e6600d417d43f589a60a7217dc63f04f61e4c85b88411072199c2e78644853b1bc47d1405b909a3d1201fcf5b00b6108c31a805b007e3ccc12888991f5108163788fb880b718d47738e610066016c1028f8d1cc23d1402f8fa91f32116c09685f101163ec43a7869507ea1d5427f42059cc2016c7a286351f523b9c0198f992472116c7da85f30be23ee47d882fb1f79016e02d8fb10c6a3ea401f8f331dce091c7b5820501123e32102c61f0f660a7202dc05b1d7e08147da82b7108908567de82fb1f71081631a8fa91dce00cc01f8f331f3204b43d0890881131bdc20a8fa2807f016c75f86351f523b9c01f883f0bee3d140448e61042a3ec43078615107242dc945881f040a3a241398fb908ba337c2848f9913b23ed230acfa905aa20fc7a28fa91382190415b914e842b398441f8f45007e085431f8795067222ec9418f128113) (ReplayFast.packedGroup 6 0x29c0cb854709890f7e08a85a70e7a0f7c1f0859f0afa25146e5868910de1d2424180ed10d115f608a85a70d961cf49cc859f0b920eac1f183e10c6a15f498e4635926e23dc4d84611897a111447f859f0b920eac22283e307c216043e187e910d6218c98e876711ea47dc47944bd888a23e4185c587022a169c39e913500ee24fc28c89c5075e184208ac4bd0c6a0454222830b0c750ffe1ff93a0861718d418585c90c6a045434c8d9113291a66065857f1a364bdc46a463b90f60c2c45146358b92146429a853b0a820eac30889b10c6a231a31cc6b712c518d61ee83e30af6056439a91648c230f8c1ef86108bd31b646bf931c822b17241f183df022a146429a853b075617a44d886118db24c742cd8d7e8bd3172428c8576822b04542f4440d87f210343568ca92786197c3eb90de822b04542c191350c22172422288f50b0218d2308d1f7022b160430885c90756111431a86390b3e23e408a92f7118d04562e4899b117a439c9178197022918e62e483ab07160f8c1f088010f861f2442d886b078a1c1c374933e8c6b0eac1f183e10b36178e3e185e28c2318442e483ab07160d145b883c48c2b03048d046118b920eac3088345199e48bc28b85811a3626144d8865f018234f2308c5c90c2216046f183e307c217cc3e488010b3e266a308c5810b920d141d5838b136a2e5c6ad45e9888a21ec2d385e90d96225a2f4c5810b920f8c1f0876710b620042cf88928b9312f42d389770d9617a42e4859f0b36266c4d0852b18b622f22e4c977097a33b42d389dd072e17222f4c4bd12ee33b44ee84bd0b4e1b2c308859f0bd2266a308c397097a169c2e4c6cb0b9117f66e5859f25b517be3bc90f28bd316041ee83e325c21acc87d44f78d86407a25ec44511f1119629d85c0888b12f42f4872512ee26a425e85ef131e168c2c384f703d64cc403b89c5266611141c4886b0aba11942bd89b88bdf17bc2d284bd0b0e13dc2df45ef8b46271499985ef10d517ce1a284068bdf15fc23245ed9006114a2f4c4f70b8914261f183e10a11178e435931c8bb70e2c9e245d9a02e1e2c3e48871278a1bbc99f45cf8b0a16f22bec58125b512f625e89dd0b460f8c1f0858110021f0c42d886b0afa40c22e4c9b907c60f842bc88011a09166605381d08afb1b9c50d4509a3f607ba25ec4bd13b9047e1f183e10a9e1e343c081f1023e079a25ec509097a47dc4e244bd9372168c25e457787ba0f8c359857921f61d9a2a4c38b1c8e1ba49e24547829a074227bc5190a6a150427b8509118d12f62bc84bc8a1316741f183df0db2152427a44f78a6a14ec2a388090a1214642ce84f70a93421c43693328a1326c42bd85088a8f14ec29a85191026151c2a284f70af626c22a3c53b0a6a151c2d0859d1341151e409851907c60f8427b89b124ba142628c83dd07c6056425f44bd87ba0f8c1f086b3097a201227bc3e307be061c27b44c78b524c3a261c4c30a8e131a280c50101e603bc5864501973203c456f44f38a5a2a32271c3b904720aec47e8375067a409a26bd017202223c2269c2d7131512d617d85490c7112be176908d0ec911a62be891088cb0f841f187c2888b1de43e5877720220eac2038dcb263a0cf45d19091163107861c2815723060782206c5891ac640c40a6886321fe480211ac5870e35086610c823487eb169c0d181fc8237010c08d437f87560e2c9d68573078a1bbc37a92df25d90ce62ca85b2860306549c881cf01fe040c0b742fb875e1224178c68921a10bb62b8891085ab0e1c9744243820e0af200bc01704850b3600b89b6856b005c4ab42ab802e252a152c01713a90a8e00b8610853b005c36d427f802e176200cc0170031084600b89208347005c0d1410b802e042a0d2c017034905be00b816e841f005c47d420d802e23ba101c01711c9073600b8822838f005c35f417f802e05fa097c0170bdd00b600b802c82371114301924a821b01a48c94029836606f4721401f896a31ca00bc5e90bc6176c10785ed002e046c108839b04e6236c06092c50cbe007c681887f114a0edc2329137021a0aac0e64017853a04bc483827f04061bfc1518d01002e0b34367401785463d7468088db002e00a410682d502ea3b4c6b982a51aca4cec15a81c6854b1bfc38982a485ab0a8c68086ff05990a8e37f820d003e242c15182cd87420a96152905885471b3c00b802902ea257c00f820d056a09e41518ece856b0e241e287cb0ef24cec0f0857502ae2322101c29d025e241c13f872b041a3d7479a801f04f209ec6cd820311a615d468b42a382ae233a14ec12f120e09fc4b785751166083c29685950fb62c942d886d91292209c4b683492732049c470427f92ea005c014820d06021bfc46d82a504fe3c846808f5d20b21c3c1d08f5902ea3b4c15182f1203e254c47588ae850f161c1b9412f850e046c09783ab11120ec41d788e1124e24aa143c3ab050e0ec41d788e10e2a24aa143c3a519d10846108820d235e046a127c52d21a908d64b48e7a843333fc4b48c6a842b122486b42058b2e32e20e5c5730795049e80890170b46049c0f7417b8db200fa0b9c76710b640449a24143a5be4cca093d3271435048e24e852f0a2504861118c9c811f06e40da8e5880ef14d48b0406580fa428202dc13f00c61cca022c063015e1cea01fcf5b00ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc3f4c489184111fe2ca85730f5e2dac1cd87e90b6611fc4144809a0ee2ce2402c2fb15491ff62458c128fd315cc2ca85b310521de43ebd36917a91ebe2ca87d68ebf15cc19c46db94962ae436d875f0b2a15d49298c4d17ad1d7e2448c228db7292c5d28c23096b122425a420594961d7c1028ab517f62c5c1318bd30752226c3e4901719ae307a102c7e9040a15cc5258b1927aa2a941028b190fd2165452586db0f5e33ea36dc5730db616ca3d7c827105e405c3e887af18851fa63af8bfc840b2c6c3af8a4b040a1fa45f68b6c8fd32ffc1d488b0840b1fa43fe8a4b0ae608145c1880399de405c41381cb17d508161c593d5040a2e523fec7e914962bd456d8cc90f9e20340e58b088fd3292c58d8bff174a165c3f2c38919711f8e3ec88c1023b0474095922c8fbb11ec5f54797859649323afca4b0ebe1e5c61c8b17222e30e43cfcb6904c637c45e947978f3e2e823b6cdf521ed1d7e52587970eda1d7a3ebcd611a5212c49c486ad0cbe304c28c8529195230b23b6c76d1572165c88b8a6d1ac234a425893890d5a197c54d851919520bfa3b6c3b50eda099c2cb8575123a1f56296885c8edb165c3b687c78a5a4e223e2cdf511d11e6e6fa882882632b6c566813116111e5e525875f0f362ae43cb8a7a8f37292c3af879b0ebe2e9423d8c228ebf16543af8a5a87c70d1c1f1475fa5821d7a3d9c68112691e7e58b847b183d1e6e2b98cfb104e20a480b9011203a33bc7058a1b20ee0604369885116f11e6683b8bd48f2f332c41381cb15491db65b6876d19f61e561a38793a122209a3b6cb6d167215cc6228cfa8ed741dc5bc475f96362ba429685730ded1d6629586b3259a4b823abc3bb07ea02d442f47558d12121497747538b2a121421b90dd01f61a248154733873e087c16b8d8a8e2b150c7d24713a41e218a387c34504251bd61d583871b960b1480146f1a5c6422c4a346e7890a1a2496746dba1a60dfa2e4c5b30afb20bc3e887a68a9f1f24413885b078a131663c86f51ad112fe1d482c5255e43721f5c2e920a90f8e1cc82d713ce03f21f0c2d70692409a08ace0b022a310a154c5810eee216c66d8914823f1c949884115800e1ad40318c81209e358c431813f02be1d2c0c7874323ba1daa07ec78510d6286c70586d303022142058c3b3068e02c2006c3fd2729002e05281d4800f04542ba800d0016001c1f183e10b2a4e8c2a7923310d61e1441485b307d612fc0d685c90afa1b6c81284c50762310c7058a1b08e2060436986e7031e0ecc1a78459066a1db44aa82d10ebe0e3c3e2811f055203f2373c3e307c204549d1886b0db61e1481285950aea20a42d98c4308e217242be858b097e0fac91985190a9e1e0449e894f26f605341a781d28db717242be858b097e0fac08a857507c60f842ca92330a32153c3c093a310521b6c62d893d11be4dec0a68d59069e225447382ed10f51b6e2be85c9097e04542ca857507c60f849d188290b6648cc28c854f0f024df447a86f1130a377c8178955071e15722bec5c9097e0fac08a85950aea0f8c1f093a3105216cc91985190fd2218c2a787810db61b9c62d8733072e15f43a190310e1240e40a680c10d5a197c97f90c526fa2612373c5c9097e04542ca857507c60f849d188290b661fa4431854f0f0223fc1cb857d0e8640c481c814d0d5a334447346db822a16542ba83e307c24e8c41485b30fd2218c3c2886b246640946218a1b08e226b437390308b9312fc1f581150b2a15d41f183e1274620a42d992330f0a21ac3898c5b0e2a40946218471128e266a25fc4bf022a15d41f183e10b2a48cc28c854f0f024e8c414870f26fa231c24e85c906b607940a690bb117a315c45c45c9897e04542ba83e307c2165491993a310524df4463870f0b6614643c2886b0e421b6c2e488bc897f04542ca857507c60f84296923287d704542ca857507c60f8491983eb0ea614b445a43eb87d61d4c08a85950aea0f8c1f093a3105216cc3c2886b11c64094621847112cd0fae08a857507c60f842ca92330a32153c3c093a30f9606543aa8c6907d604542ba84be8eab04542ba83e307c24e8c414875311160f2c4b34753822a16542ba83e307c24e8c91987cb10d60e241d592ed0dde0f1225fc92d097e259a2a7c1150aea0f8c1f085950a9d15f61f183e10af9045608a89d283ff1afc0ff474f838e385a39dc3a718051c1e3738706840316a40d282008e6b0fe49e184608db7229c2ca871f0da61b6c87c47338a42272a387c52d0e1d1c5629388f28e27148438944c587c60f8496d84c48e27149c4d844c587621312387c52711851bde62285b08de312144d046e98e9221bc6e544c3870a1adc26183c48dcb19cc82b46db834e066c45346cf8b2611f235fc63b01fe00b234cc3bd021607e231dc103271518d62b98d8120ed151e0ae85468997053426546118e4a1cda2fed0250b9311c4621457da21a160490d45778b0e1c942e044c38f8e130a2a3c6b70985142680e8779221a2e5c81841238b4a048a27bc6c320a1131628484ed143512fe1f183e10bf912f692e84be888b0ea473243df829a13da1eec7c90f4d0c2e29a8077228e171208ac44507be23b41ef81150b920f741f185a706161b2c4d6899b0af215dc3b386b30a32147429588611342131445e43df897a0f7c30844c59016) (ReplayFast.packedGroup 6 0x2dac9118ce68f3304c402d8725186e4eac9608797956e34245ea46c7875a03bc293882c8bc3178498a83148cfb032c60945d7843e412414b870d1a6901ee2eb807a8acf1ff461b44cf995a209a17dc2ff18562ad217bc23906a23042179c2450d8d010e02184ce8263292c5fe82f316320ea461088390b42405c3e4838902620bec1e3413196322fb409842f397fa1e6417b805b149630841d5859f05e60bec5b58387019235e437a87c917460eec97b9011156e4cfc33e86d31a862f52179cc210b3e076c37f83a320a219cc35683890ace1b0c5ea83410f4e27443e587e70f760ef4133838105a24bdc1798157156d159e0ed8c2d0f2e22241de8267024232741c0821f0acd1e5e3cb879f868a33dc8b2479d87f214ec21546fd8d6e1bf23ccc2f714962ff460980cb1ba215fc3bb90170756346c41c8797a5ee2ada3b5c35d0e15130e19f852b02ba130a38ac2ff0e291ba62938b6089730b2425c46e585ba0cea17bcc3700b6292c5fe86e90fd20e8c2ba83890b2a0bdc2d988290ef237449638c1301821b920c7c18f06330c6400746e996d61a961d588b0849f1a940a484a8840b1cbc7cd413197461f9458c411d8cde19ac097405b9876292c02d8205023a04c4127879d076a0d6482e836506ce08e49ac424f849e4bdc1a882390dd20e2c1658acd07c223f41a08b388dd32d1c57a8ca521221dda19cc3b9269d0bee4458b6a849f1e5c449413180b64eac098811d00b6292c97b824f16320ea441c85810f0a367c80e821f0f31093e97b8bed15e904c652582050262160412782c915b61ba462187851b3e40743b5424f8fba2e0a098c87f023b292c127879f1496016c102811d049e04c419c8489101104c60988b69058e2e82098c82505f621142b982c7108204c42458b5285f70edc804885d0ae60b1c17d479d97460b1c5b5424f823a4eac02d411d840a292c3ce811d112e0b2c56687d916d104763ce82051496200c127811d162e307c13183a917a6335c3c290170f92072e1c5900d278904762b981cb07520474985874283972c240e5883f1051093e5fd8beb0ae6072c414901d1bea0e7c1274803949622645fd8b8310062bd244cc2c917422b6c3ecc581023a1f6244bcbfb168e4e1c5f5489396560b245a3479d840a016c525888911162dac61b879d039630823cec8291bea0d943ce488b85962ff2444cba305922ff243dc789202e0f72411c38f03cd081661d887b040a0ed402d8a4b1112401c4118d6116d5222643d82051a1e016a3e2c01b225908161028a4b02261a4c37487e71d89081602d82050f8a169c443c5412661220e073874d8e9a3a2a3e2ca4b0f8a081443fd2f700b51f165d187c5163121ee102805b149621ec43f838b0b024bdc1d589c7139a0f1c32f87c90f96405c3bc901d100a4b1c82782670182496482b8ae906c6247243fc05b040a21ec52592f715ea2fac3c487850ef240746528743122a413c5a380c10cbe49645d947dd8fba2bd243dc7290d261f9c7ea486987fa118a102c20510d2363a404c3b5200e2d646f88bc2867315cc1da9007067220a43bc901d194a2022434cc37152615cc5258c2107964e1c414901d20ee494c59c473f8e7e174242ecb2b1be22de2098c13115b62cac2cb83950de22e6c426cd611a524e24356865f0a3232a2098c573108a04c442048478ef2403a412cb2b270e2e52098c48902622d644128cee908b165c09848418b664e144138ccb15991dae10f876a907f4074140904f043e2ba2374c6e915b603cc5844825a2164e4a411c6b517a91db61ca85950de117be69b90f288d311a42f788288e9b032c0648b528d37165c3a68cee840b1c9c3b6405b98762adc411805b040a292c34d8d2710491a6e2218919075617cc3e487cb2022407448a903116b217e42cf8721267e1a0c34291a90d362052412c2cb1049208e02d8823040920164028acc9047292c1d58581138e208c5a9405b840a016c5e28681071630841d5859f13561c844e88bd510d60cf46cb483b8e02431a41ccc2119ae2c62411c5811a39207e33388159082205202dc20517461f9c349805a9033372c610405b94960b247ab4007800e016a022c007008905960038164801f001c0074741800e1d0240ac0071031174600385d08e7f001c39f4205956e08145fe4813a3de06aa402c78916b10816102881316320f8c40248138b4e1b2c6f18c2c863b0ed41cd8267063a417a10cc21919fd1f7e2d080f1110d1f1667787850bde304a3d7c15702b22f2a3afc1b71e291ba607780f11729132e2c08c7c840b081426542f797460b24974424fa0ee2eca102cab705ee30ec525820503b61cb43d78d23049e0ef43f486e90ebe20a43bc936923d62f52127cbfd17460b24127476d8d261f9c7db424f8ae60e5c2ca83ab049d1ba65a38b591356072c59c882720224bb43698d4285f70bec5ac42f785ee132e2658c388db71ba481b44cb94962ad41318c8117a511fe2c98aa485ef11fc36d8a4b05ee2a949c381cb1a5629b217bc47f0db608145258573076e076c17b848910261654296839b0ed90bde17b84cb07361f12265c813270e320459c42f78732132c133917705ee0a543ef82928997204c2c9938703963c6441493b50ef21ab4265910c90272d642ca87c6900b32045ea447f8db6292c23f8a7b0db615cc4028a4a88ff)) (q (ReplayFast.packedGroup 6 0x20a441790170ef21f440f78fff258e101c09f8063137a00e4063831891f31b9c178939915ae23e452846e785e22e1a2f3c3891ffe06c49e242f18aea1b9c2f382f08dcf4e64373857115de11ec5ef490598922d0a373c6e70b2a16cc413901721ba2fba373d3990b2a16cc41390111b962bc2178c2f127321b9c482857108f62a62482c2f127321b9c91680fb15511b9e52a85710dce295a480c593161923fe2ca8cdc91fb0b1453848fb867a211a47bc3a711ed23e62b885e691ef0b146bc45e78b2a16cc1a285e691eb15c437348f382b22ec2178ca8d14ea2a2c2b883af05e123c61d786890ee61c82163cb87058e2d2a477ca3b0cca28323cbc797145d23b664382cb165d23ae1c78b3e91d314c48b94549800615249b34847a03a4c644234753943e290c3a98a3c91730e6c56e462b825e047445c42378c5608da26dc6df0dc2136a44dc593260d02b6133839b01591c46388866b2591152632f8c5289b70c7c2a444a7893a136a10ec21d0736226c1d983ce881f14c4207442f82f2129a207c1c7081e191c21742df89460b7a471c21f0bc12356244848b177522ee215843100a222ea044c1a101110b7e36f82de91a7235c14e48c78c8e071a44dc34d043902b684080ad052922668ae8e311ca206fc72c457d8afa2b7a445c5d324491c663c290170ef240744138718911315cc2b88aa081e703bc0798a568cdb20ec336457d896a2c322a4cd89025d0fde2458b9084fb0fdc18690a4843b087451b93a704fa152440e857d1111152610e8a37274e087444487370a9222647d28539111522662938bf6912f03ec458488b8b6a20a43bc8bf7180a24cc54a4889a74e08743f28f9a901316c406988268fc71a1c84689328ecb162c49e454989122fba176c2ed11aa2bc2176c0f101e62b5210ed3a704fa08746918ccc843b087428c82ed0aea1d949d387370a6214e434988451f6e4e642ca888b0b622784414882f068a40743e883c9111215241538a20843b08742d5876505da09f43978fa50d263edc29387e30fe705c488947e3943a1a24520421d84fa0bb43b293a708860b841398fa510fe149c70b83f9043a444a3b2c2ed0b561cbc4608f9a8e2718f431884308d9f05ac85d454b87122392176c2ed04fa152c27b857d88861274255827d05c209cc2d587310af908761868f7f043a3cd22bece1707f23dfc10e853121760c3479a454b85da09f42d5872f103a226a1aec5ab1b1d0bb61768489040b16ac10242ed8aea16ac39782ed0e6e306c2938867105240743b38c2885db0e242ba82ed105232bc604427d86ba09f451b44c78d9e41a213ec54b0afa0d742ba84c704fa152c9cc85ab0b26315c2d88713149e4e0444c47138b26315c4548d8713f911f62c98437090a11f213ec4c706ba15d45138385240a09f42ca89ff278a1f2c3e78779101a3ffc2d9814d2226230213ec35d144e131c298849d0b2a2c944f6915f0da609f444b44c786ba131c2a5857d0b26251c523454b86ba28aa263ca41144e41a43bc87cb240a1dac8cb435d86ba131c2a5871317de15d41e588290ef21d949bd814d22261e0c57747d3829a444a389c54b093a131c1ae81db0b521c4c2448575079620a43bc901d0eca4dec9b4814d22262a2c4808405209e2f9c37f858b0ada10d43f980ed14dd1c4e1ae8bee8d9f1de441489468a97131c1ae85ab0a9615d41e588290ef2407483488c7209e4e045fc454b97d215bc8348779105220242d886b70a96258a263c35d175e12242c985750b66209c414901721361de438987d317721bfc2c587e30a6212745d781db0b5215b421a8a6f034e03b436784c68e270d743898bb08fc71e24570471386ba2ebc2448713177215d42c985b3104e20a43bc87ed04d24e945d647d3915243cc5d642698aea164c0658437222a09a43e9435d8fc6238c1ae88d311cf1de43e587a691a73ffc0a69113107d0d762ba848b09120d0446988e70ef21f2c8cb835d0e16306a473c5ab20d2301c9c08c1c91cb0b2468348e38fc623862448bc68fc74e6447085750fc60e2457283cb10521de46e88fff15c605348898ae71b9e294c29c835103a523862ba85950b911c4e97085270e251b3e20286ce9153385c454911291bf40648cb48db8aea1f8a46ac0ef1701234e83b8b0b10c604ac6d948cf82c626d2464c5952489231e3b2937b02c62f82461d0691445172e2e589ef02ae28a2460ca43090a28f245ec431085622ee3048402917309ac14c48b58752465a459ca45090a28fa458c597245122be1648a7e914f02f422048a585922b7a0d4c1a9034200b244dc83f1135228e8aa8bb90d662ec244dc7311f3522662ca8a25147627f43d3838506821f3c2ec89d1101a310c23885b2912f1e9c513489388f62912445c5950b62209c4149017203a310c444ca0113f61d9c502487f8a4e14b44f7485d85ae0cea422c96b26e6285a336c6710cda04ba420c6b3098120fe244848b181120e62938b9e85db0bb41e58c08904b1b4c4b544a58046129496448098a4e2fa2401c52d0a4e2a8a3fec2dd12b11fa625a8bee8fcb12242458bde8fbb149c57947d989162bf23cbc48514611b6e36d8aa88cfb372c554456782621e6402d839d07a6292c3cc805b0e6e1e5c40e85ab0ace15d433e8ab7185a165449c47998262016c3928c3700b604c43a28a4b0f32) (q (ReplayFast.packedGroup 6 0x259e2c387250b85210605a8116900f12644204229845200b2337d31d100e19ba47ec8fd1529258e2c184dc92c30e5c4c344d787561ddc3bc84d71b09257e11c87a292af31243bb83ab008231022f1c4990bc525566c1933e815b02b455d466f8a3a29f2056c0ad1a9e19ba495c72525e919be3378a95075629c454f857f198a31044e38a7f068227cc54392d507c2297a484c3e1150d238e2bf92c68cdf19bc0568a9514fe0e9c1d183891212255452f85a712560f143d383bb067a2a1c42f81fd0bae0ad4471492b8f92404433e490994fe1a4c46e8aa8911f08fc107466f8cde02b42a48a9f152a27cc1d183ab04ce1bfc667834112562a1a337d2d517da297a303c3a30cde181c38d47fd84ce0ee43fe47f5951e058c54146dba4be3c52056cabb153e1fd40568abf096229c20b2c0f1155102b654f8165157e27cc87980cb0eee366c80b865f111e297c63180ad0db5223e4f9911719de29fa0b2ca9f157e059453f86931552372c344886b111e3e5a0b2d2d5222e297a09fc13f02c920c619e85da8db71b6c53f47f5953e2a5455f8abb075612c453887f513e6374439d877714fe40445e2868110622aa23faca9507562afc4ab8a5f07764b5442f8a7f155203b421b8dcb0d1224243fa4957957e12c45388bed14fe255623d8aa892a70604091450d8a1a31f21fbc3f71431253e2968345159d251618e894510f22f924a2c31d0b2a2c949608bbe897b01349b14447889a111c25e42c18eee0b043bd450d82ae1432160c80b05810f461b383d0924f0b2452748ff858e469a465c34922010afe02782be8ee70d1c91847158b561c5239ec26d125516be16b8349043e0c3c6858c7486270dd41b38312863b21e439e857101ca0c742d781310a4616542d88827105240443bc87731107312450447d78c6a2e2239ec0e5063a16bc09885710b2a148c2d585b1104e404441487791c521cf43b987d6908b0d6c34847d783b6148c63e83bb0db2288c81d88448e7b15c42ca81310a4616c44148779104e4044423877313f516be18e873d0ae216bc2458b9d104e20a4808877918fa28ac92988828b5f1cf43eb85711196165429192530b5e28aa465c5950a4616b44139011110742f450f47d78b2a148c2b885ad104e404441487790ee51cf6072873c8ee71a441ad931c8e7b292c3cc856711050c763eb88cb063a164429185710b6220a43bc81db17de31f46248773176e2d2c5c391eb0abe1cf218ec5710b22148c2d888290ef2209c80881db18fa312447f873d18d24b042af831d167923fe96088d7a17a2df23ebc0e50fae2ff2465c0e50ae2232c5fe884715f1232e3eb8571108e235c2b888472582249a3ebc52d0ae203942ca85b110521de496087d68ee715c43b948c190e2121497e4847876231ea3cac5250e0f1b649b945b5868e211a072c0e50f290dfe3e482a91af10bc61c583ab0b2a4eb41bf854f0f96404480e870725d9039643c85b501ca08740108a2f16824e1c5ef40e5928a16d401088c107621654178857501ca209c80b901103e207bc50d872101da060436986811c2503962cb80e4918321e457745b58b6a1e560108a9e8b6b0bc42da80211a22165410e87948f8f28f49bc8b548f2b28f43e38b548b6b0bc401085b51606230429685950aea2c942d88795177516d60108b030a5a16d441390172022382c50d818111961b4c42848cb91962efa08ad04f10b6405c08a48c18aea0ec4296890708e220b2458c3b111611e4e2c98c6f118100863c9883f11fe1e4c01048ff8f26253c2b888fe929f087450847938f2625162d4873d05e11c3e2ca83ab0e1d1e4e4a2879314bd25164a78793128a20a43bc894a929f1e4c4a288271b6e0bc24a5cc4914e125162cb85711a5a16ca49fcad10cca2c82010c21d01ce0082495c3b92231235e2428b0c91370404082802c8f27226c4a2879311ae20a43bc92a5068a252a3c9c2f11136251449f882f0fa220a43bc8793067a31242038b4a91af16542b888d691370bc44a285ab1c521cbc5f68d2123d615c45e28bbd0d0203b42ca889b11af24ac2d8489b904e20a484d87791136235a4a5c52d0b2a15c42d888290ef20fa4952494585e225142ca9253164a2bb24a2c94505e125262cb8b24928b0ed42b8893f104e20a480b9011123a1de47058a1b04ce31f462481810da6214459e493f8b2e15c40724773890a23c238ec5950ee61c7249ec48b143d24e60c093b28eff1dfc9bc49378d261c9c7db49358a5a149c535492d8d122c32495c52d14bd249e4658aec91af2b949b48a568457083408e8299052e09ac46b822b025d0ffe2c583fe9243164c46042f185e20d341d985ab0c4d23b624589f28f2f1f943cb4755875e1d5239ac5890e69078619f81e0918315c462b42c7858e0464476489b890a226a41fc83f11810bde1dc82f68a8f14ac2a345f78bee086a1fac3bb07e9159e10e856692330ee46a1491186a619fa235c59f08d5243e1d4890e804f146c01342a3873e0a8a3adc3890eb5242e2b9838b0e1f14b438748ad8aea2582178c2f110f222b2178cd2d05e12426447886a9013164c2968808920f14b486748f98742083c38b48ad85e21b9e5f285e7890a2fba178c57509ca0bc437388f9075222b42cb85b3104e20a441790170ef21f442f381ee915b0ea42cb8a77115a15c42d9922d104e) (ReplayFast.packedGroup 6 0x2e1c1d4882b07d2209c19e823f024d133e5be80bb0e0e29fc56f85970a5a0ecc16b83470aea133c2d8470781761c1a404c57113591c1e5c38adf12a229fa05dc70701762df44048b869353251453f4977950e0c745df45df8bbe376a4a7cb3d177e43645ee4707929e1c1c4b7c3b70b560d3c31347078e0e4e645e38bd51b9621c44068b9d150d253e38380bb176d252e9c38bae926323742b34927a7123502491cc1b1bc630a2474c94b153d1fa69c48b568e0f1c1c31d87e888d71a245f740278aea126428d846b004d1fa638380bb1b421fa246ec57501a51fa63f48a3688d711ac27a48c18ace21a62ba89ac903f146c9c447958db224c2383c0bb0e0e1e5454a8809876e40223cac57510111c1e55485750f2a0ebc48393990fcd0f9e85e8566842b17e440f40bb842a02ec5be43e58a4223044914215877e16ac39780bb0d2623745e340d38a421c1a05dc0d307ca02ec31d80e5128a08541f38a7a817718ec05d42158a5a148453d40bb8176085443c8a7a81770efc2d580bb0ec621a205dc3bf0b561cbc43486ff07420f6433480bb14dd21a62ba887905e22a023dfd01106fd0f961f280d28f6f312453643e587ca18ee9c8834b032a18ec3df43e5877e16ac1f2872f103a1edc072894505fe15d49b986d9156d1ede1f283bf0b561cbc39b88790e1f1c3c53843e58aea0bc41f247ab82061afc13f886888ff164423f43e587120e9c55f8c290d120f92387c6f515510f962ba8595219e274444281bf1aa9034e06983e5142a0eac38780cd1646159c4918871101a25bc979470f81a60f941df87c90f9e4044406892325da4f6c09886d316ee16a40d388e887cb034c1f2870f0f5621e44f247ab877e15d43db87ab02611ede2ba859507561d940cb8a1d0a4e25ac45686d3067a327a387c0d307ca26c451043e581a60f9438786a5164e0eac24485750f6e1b4c183486789122e62387c57507121a943878a60842b14841f340d381a608545138dcb10e220342ba86f526fa159c503421581a60e244d488e50ace1f3c290880d1065034e10a892707ca034a3d5c97726f9034e3d58575074e219c2ca89890b620b1441380d31419219e1df85210a4e04c43b288668f571eac10e89f1077e04c41f3c59107cd219e52086f5141d1eae1d383bf0aea253c43388790f55219e2ca8866929f16ac655887e87cb0efc10e81310b2215d44a783e492ef209c8088922929f0efc290813090cf43544a7838713c5085610a89b70acd1d8e2c6867312ed152e2458a9e842b249c2a582c9074e219c2ba82c9074e08542ca8988842b0b241d3852707121d8c2ca821516ad219e1df876502621644433454b8a96249a4dbc59105920e9c433c5211311152e1df85ab195615d4433882f0fa2152a433c3cb1006219a4d6d37d16b6209a493c9ad136215d41d38a450712164c4db8a130ace148449390d4936f0e241d383bf058a47e486a8875147e1484293814d0262444c52449b18ae60bc24d6c3bf0b561cac5f149a98aea0e243b188e50f9e20341e58b34931315d44c446878d0e306a4b7c48916e91eae164923e8d7335c46564517875a4c6a13bc58106fe145c13b933a8a9b4be435c81630a991e3e0c98cd28e6b0fe486f843b08c641d439a46db877232b2360c65f1ae91a5e1b292088bc33e7472e81bd1dc1175e03a90bf005d0a4e76e8ec7036e38c2009c013187d025e04f8097005909063d58fd8804b00941b783a3079d063e0c782931352063c9c082928053399c0148ec9036e38d204ac3a3043e0d4c2eb85e101b2090416c809484830d4c6ff836f201102560bb8ded0d86175c63a820d05b6025408e824126550a4e4b792c105250c4637f801723d6041416642938d2e06b4397896f031e348440e86c105ae0e8c13986ff043e0d2479a923106221af423c8f7f010e1e3c34a829306de24bc11f91f50c62096a149c3a3052a0a4c08e80d90c3208fc87186db1e8d2686083801692df063c5bd8c010d2e0eac60a896f17b106660cc819304191a5e34b89a1031e26a633980dd052e48f4128813c9343063c34b83a3267a02b234bc18f27021a5a06dc0db0279266e1d5897e932b02940e7473987621b6439c416985ba05a498f498ba15e101a467c57b119d239e473906883f30eec31d81f9131604e20c7c18f12ea3002121c32504851bf629586fc931f0294819498b833a09fa4bac39d15b914360c385250a19063e4c5818f021e041c55d8a6f13be30da0c7c98b163a0f8458e8975182a262c5b78bd906820e1c2d189830f4e27444878c370f921f2c3408181202e40443bc8c43143641a407686d3031e30c24c5cb6f174e1bd461249878d86385a4c2c26f20e525de1d0916c82c30584022418f8cba416c122874e82a7054c0c74975877e110c34b89750afe034468d4975877e1cbc2218697068a0eac2bf897903da2d8c40e8b3a92df15fc0f6496d814e34ca4abc02d02de0ffa3dfc0ff014a059c0e74301814a0d441804141a0221efc50d86d502811a5e60a8c01015a1a5c0508957021e2c724abc95716dd1a5e3978ba70d262374612416da332203c34b40a184722c445de8351020a0404050802c82cf059c0b6802c92d30d4455e420b8932147431c42098412082c3df40f381e629e40788a5089df166c36c84f921124b8a1c8c6b50722050a241c4ef0905)))) (q (q (ReplayFast.packedGroup 6 0x2fc04b801d099e07dc14f8e63077208e448c88cb06923d1c20981a122863db47c78ee9037618b4019884e817f09b4080843d01ae02fa04bc097027604f4082827e8463017c66c823084fb16dc34642259c2e0c24889411b863a12ac1708225103a192428c852100b612741fc8f7f04fa046c79a4649844a0c747d2853103ee0b8405882390772232c32486c7a1fa46da112c5ab063a4b04112431d8b564b0439782fb063a3e6a35cd0b323991a6e0ac8c1a89c33ba40dd8e6286ab1b4c013422599561caa107c3930aea07920fbc35505c202c434d810703ee20fc7cd41f786aa1a6c0fb820f09ca0b84058871507f212ac9068f7f0216046c1128f3483ef0b84058835525b21a6c0848107041e13941de81db03ee009438a8d2307f212ac2c491eb1efe046c79a8cfd044a042c00c8149208e138421d907508c51a6e17080b1041e1394324c91904723fe415e45b58c8e1924097455990521de4474454b91da152c4f543558b561cbc1a385ab06aa1cba267c5ab0e5e11ce1a382e122ee02c21aac2e101620e648bf420fa582083a18ecd310b2a249c2ba85b110521de4508889f148d083e1078355099e11cc18e4539820e0ef40ed8267073e22fc06e8cf10ab1133e1708d11016111ce2c98bfd075620aa1aac20f05c202c46888024863b2fac43c8aa485f721fc49a93871005083e9cc813081e703cc4f040fd99363922058c02111ba1c1a012c5ab0e5e0092010c7070176033c01080b1250e083c07e8b19182630ec17d85730b2e0e642d885b5105103f658c80fd041f110c18e8ab681fb242c34d87e70aea256a058c0bb019e008458c80b116d631243bc80fc816302ec38380cf00422c640588c1306aa0eb42cb847300b615d45b58c3b041e16c428c853888e72dac1d685970aea11cc10789471bbe30b2239c57514961e64363881d185902c605d8707004202c458c42fb8b56146417d840d0a5a2ae2058c575075a488c41680fb1841009640e87148043033c0128443250e008204ac82927b5024e09d8139012609fa012c0cf012a11cc38380b1099e009419bc47b181100961aa80250eca15d43d88527075a165c41685b101f62d74107c8290ef2209c80b8393041e0792058c4730e0e02c42ba821d066e28f2294c13f03dd0cde2cb8d6b0f0a1de43e340b181761c1c239809501621fcc10e87b1075a165c3ad81f10f0a1c643bc889327262dca058c473012a1c1c3b28575112e0cda04ac0cf08e614a438380e5012a15cc058851908f6200c24e85890a5a19f44b0886a816315cc2cb85b10162209a04ac0e50d72025447d869b89ee24da04ac6b90d3603ec61480e5012a1cda35cc93b01f61ae447d851901ca24e449b886b093a1b0c2ba8779237205340f2839316b91ae649d80fb0aea165c2d88827075a2d74132839307660d1c35c493b875a165c0f8878b10e224e434d48fb8a5a23ea49cc52d0cf924de23d88028d370eb42ba882c8a531c1c05d85290b56044c39389371d8114a607289870aea0cdc34d847b155214a4520469b8d3634c429487b0926f03ec0778a42866f0eb49138337105911ce0678707017624ec49c8b030b5611cc382892d126d11ce5908355004a0d544db851908e6029c2ed813b13730ad40eb49b78aea16542d888290ef22b441aa839303ca05342394939843a24e249ec527162524e65688939140524ee38380bb14be14b41d78575125a433a49cc5951a324e12485c94515352406245869a8e330e5c38c48fb88f62aaa41cc52716cd1e7e4a28ab68eb7140419bc0fb148508fe23d8bee819f1c1c0678597075a08fc5fe89c30aea25441c4875b066e30ea3adc951156e1d6c29384591859153e4a28a90847f1c1c067879f107208fc2ba854f05e230a22a7c3890aea0eb42cb90dd01f61e1480b922d0ef212147ff814d0a9e225c8898c16912f149c3d8423f875a165c2ba89891dd60b1407d8c29047e2d7241cc707075a165c6028573072e1bc45fb88a90dce225c5f7479f819e1c1c3cf875b0a4e20e43d8876501c920e629389870f6311ec60d475b875a15d43ad479f819e1c1c3cf852d0a4e2a543b28bf68f3f15d41d6882d01f62fba067c0bb163202ec0678af913622c82067c0bb0e0e20e43cf80cf160623d4586479f874e1e7c3b287b11626149c4808988907302ec57c479f81ca1e7c27b8af9074e297c4bf8b128f3f03943d88af9130e297c3cf8b1290572adc4858c3a8f632be41628ad08ec734645014707800e2df2377c063024d176e053813c8a732254053814d1272075a107c14d041d0fde49e83f6899f16ac9ab435f86be4df2003c4cf250e001a28ac13f03e11316290805a88e714e444a423f873e0ea42cb85730b6222b447d8828800f02ec2678007047e165c2b981ad12762e1c1d4838b066f153c37890171ffa07c409f87790f021f2c4148865098a176a09fc063027e079211fc57305e22b52003c4cf250e001a107c35503de06044ca41538eee1bbc52e412787264d4406281e50072054a003c0bb000e2b7c5c38ba3075221a2067c5ab0ec5001e05d8adf1756133c3b28839000d031e1a5819b0dc20cdc3208514800f133c3b28597024e4af42d888271052405c3bc893b170e2e441d48eeb1ffa11cc47180cf018e433c4c48c49000e1ec463041278b561cbc1d085970b1a0f6438b8669041e) (ReplayFast.packedGroup 6 0xac486742e98b6220a43bc82e886af012457642e9933a4b1a158c7070d024dda13bd06915e507de3bc906910464dec16a8aca832f03044114111920a2f7a075cdc72149009e1ab847301d6009c62d80e714961e643a64027804e11cc1ab81310b52065c8ba80eb022209dc0fb848909161f943528b4e83ef15d436985950b6623244148779270a07da13bc0eb004e11cc1ab8131022215d402488eb0b52065c8ba86d3056222cc3cb83ab25da21ac808901d0e1223bc2428a0b144a40341748276856303ac013847306ae04c40888575009223ac2d4819722ea1b4c299849d0a2210142ca938f01da4e3442483a505621c7c435886f203a1d2438488ef09021a2423e8a188223009c23983570a0a04c2075c0eb06ae0edc2398c5b0f32427402d40eb804e0d5c239804902624e3c07586490a6612742d481970a2201e40888e17087a02d485490c481d714cc24e85a9032e14441de80eb00f204241ec46498a6612742d481970a2245d431e81db0dfe375c21d874e8a0b16a40cb91750a66127428881db0dfe162c2828a6f02d201e405e89568bcf4e142ba8a25144603449c188e2831b0c640c642d5871a0eac16a90e118cd156631a8a388a37012451584c7930628da239c96f09ca009c2d5819527221cbc78a853f1f4a13ac2768f8f007e119e31e91cc87cb238451543d982de42ea1aac3a706a90d5e180802682074e3c08180ff02de065c299859886ab0b144c442b1948a28843aa8a3e845f16545cd8b9317164af41f2410f86822532013c02706ae316c158810f045e0d52158c357032e316c013810f06aa15d435282b116ad0d5e013810f0b2a0d5c60c85210fd10d5e9c38b6486ab2d149c38be8821f009c0878a46845f1a9459484b516ad009e08783550b2a131c2ca804901760ef423383d9032a08bc3698473004e0d5c02d40278b2a012428d93cb2712209c59a8811004d11ce2ca8a4b144e4f2c847802688cf012462d8a2308a3252c59843d9809204c4511881f16610d5e3cc839d07a50d561aa88e701750d562b7810f032a0d542b7804906ae1a9459a82b18912232436982b086af0124515435582c60d044da42b186a24dc2117c34f08a1043e08780bb0aea0e3c81781950b1e08bc1a782b10a3216c4414877903ca05344ca422fa732043c1aa822f16c230645cd86f517e508be11789830175026e2ca938d074a0db40cb938f0aea26d4456814d0a324d8404d81d086ab043c05d8095a0d21de404a409b81361afa198c10f01750ac60ca898e845f165405d9391273206541dd80ed170e0ebc235872110d621b443790870f5a2d2c132905505620b445fe8bef17ee08bc1aa833a81a705343374093817e024c082827f268e00b2024c57505c2012401080d3000d0c7642d8863202e1d2c0f78315a02e07c4104813e84270d5c16b8239162244948ce802d0202329a024c049120600920fbcb4d141243cc5a041d583b2073c28c8d3882830b5c48b404980920504568814103ee075429086e883ef165c2ba85b1104e0c7401241d5804a0ee42ac41418092050449e81d5077e15d40fb83a10dfe00942d5872f05ae0d2c1dc816719d6328435e8213048a34844864213804a0b5c1a583b9104a0cca0eac049028200942398049028215d40fb80250b2a16c4413882910221de462481d526aa2bca0eac025009216541dc834b05ae0e842d593550e5e2bbc1ec858d0cd223e4122833108ce06049b58af482a70ea462481531881050618a88db070e165c0fb83a10dfe00940a082130a32291c2ec8ffd0302029c1a5816703a9050618a85270aea050218ac3150c9200921aecbe518921de441485e70b650c562938575004a06b41d889ad06290c7616b834b0db50c562cb85750b6220a43bc8393105a49d403183db024d084e1d483930aea165c10941f780920c5418e8acb009207da18ec31d062a15d417883970b2e00949aa86f116890c7618a802526aa2d341d492cb0b2e15d441c82139dd649d410980ed03020cf455e43158aea0c54178802526aa0c541ae804906390c561ae83150aea0124012935515f625ac369891886bb0c54012869926aa15d41c985970b6220a43bc901d0e12336c1ae46998aea0c54012935502821a645fc41418b2e16c4414877926a20e4c413901705c200940d683a922b23bac7fe827500c6404498e81408d3300949aa85970b6220a43bc88272022405c0d6897b0762382c621931d0ddd19269aa8bf6862b0c540248b15062a15d402480250a4e4d541788af2862b15d432483150726165c37882f117ed19262938c348c5b1e0c5ae45598472119a0fbcad3072e07dc37844f78a42149c61644cf87962b22239d3550fb90c569aa8024860f032c0648ac682cf0b5c89281670297077c39e4049877a009416b8195060e0d2c8929145048a4e3481793910ab604240b381cf02961a64024918f06290c464418a2e804b009417080b108e616ac18892530e56494c7148ccc88e70b8405880250b5611cc9298e290a9247aa239c025043a0b8405885ab08e638a48f58d21004a16ac39884cf09ee0bfc68944cf8e6213dc2a1431d958a1db4579426d8f06306a0fbc5931591025e0a6820e804b025c0128945111207dc2ac937c83ef03943cf4025812e03949608024834303943db890a823712843674097823602a417080b10236)) (q (ReplayFast.packedGroup 6 0x6b44a241538dfe1c4206bc32309b503160ee84a48013054c2cb8097001215d402480d7167a41dc431880d018a16ca06bc0d7012e2dca087c57506bd03ae29f83f926f6208c0a680c105aa334430680ea81ef03dc2cb8575142235042d988271052405c3bc88050fa64dea07bc57500922b0c4fb8ac9159a0e3c1e581f7222500260048575004e025c0878ad08013002415880f682a7025c0138ad0812f025c0a981f10aea165c41f85b310521de462487c685ab14fc66890bb093e1b2204bc15303e215d407b8009076226b404b938727261ddc80b8cef1b562e6204bc5750b2e290c52582c5012e444a0a9c00901ee14fc05381f107620d3c0a942b192ea14fc39a835904db05a494842058a7e3e920fbcd25105107c600480f7004e14fc0f88975164107c6258840d160503de07b8b6501ee02540248b3c821f18b450840f7804e043c07b81f103ee15d413641f7821e03dc52341f194024e1c58341d5937207620b4c0a7137222520a9c5750b2e07540eb814d03024ec4107410f82a6043c00440f78a4e03da0a9c4f701ed043e1a7819b12d903de02480d70aea009c07b83550b2e16c404a8829203a413c61a40f78aea2bb42cb83930b6220a480e8bdd25c62f3a06bc745001103460cd898e801f1644290897c8017193c3458439109500262ba800f001203b400580d10dce22c2068c00b001e16542ba804916962edc5f782c526a2083c83480c1029a0c645fb400b801e002a031c5711201003e00785750b2e002407683a903e2405c3e492810f0a1de47ff8eeb0a320cf40a68ffa801f003c2ba802700c627dc06887cf101a133a068c16900c7003c0138049021d003e0048063001d03165aa848516b9018e2cb80ed075207c42ba8eeb0712165c2ec400f8012009c031800f018a2b1c01380f71581031601380630012003c0a98cc50409003e0138101020a003c5638ac9124220bc3e88168801f009c00785750092035c068809513060bc457f8b01160a05bc08883ff0059003e024800f211a03120b4c02700921e9c5614111832605a2031c575004e012457683ab232e1f2c3bc8fff258e41a40a680c106322c4a020d0250d02138a004c041004e002403187970b2a15d40fb85b310521de418882d50221018e0048041004e012403183a911b60ac451d8a0d240a3102158c02700120104031859711b60d5c2ba82b10b910d5e0248a07144a12142f340638aea16540318307258e1de441483cb0fb216ca031c5950aea01244fc89f71a2a018a19bc04908a10b562ba878284ef09dc158c23f07b909de2ba8062821f15d413b89ff021e2b9213bd38714050106004804116962fbc9c38a3683ef2b14578938713f5010600481f711b615d402080491456146c1ab813083ef15d401380490ec62bb42ca85b3105220bc3bc87d11ffe4b1c16a8ad08083009c0fb88db1486284402084bf143d010646d85750092291c515906902c61ddc02089b483ef15d4024876315da16540fb85b2847f405c80885fc840b2b043c98ad882a72b5c57e86f5158d03de47a8ac881af15d496387790f9620a43d380c595c6248457240638b6620a441787d10ef24b1c16a8ffe801f2b0c6248ae28013003c06b8009047e2e1a007c0d70b2e00241028575001e2d2c1ae8519017e14842398bfc801f046410284ab0012035c14f85750b2e16c44148779104e405c0248bb712e62d2c411937b02be05441d890cf0fb6382c62180c500c601140078477274613c434e87b881af009c0048af88017009c57c4009885200240058b2f08f62d72005c20504ee10a400480490016035c662833681af2e643c98b90801714642c48521001611cc1fc80d7087a1182005cba301ee2f52004c42904ee11f4004852116d6066c4b440098a4214640058575053e04640d687a702a612ec00487c8801701245df800b056111f62148277040a02fc23e83890752120605383411a7511f628c80490a422f54239c0a707f2444c215841102dd10a613b8205004e01245768ad108522c0c624877910520ba2214c521163215d41abc3410fa626d213bc3570aea0ea42cb85b1105e1f448cb804904ee2cf21abc027009210a457643198a7e4682162c7770ef2405c80888290bfa16ca102c20517ee149c1028bf7040a15d4024802715f2165c2d888290ef241a45db40f7871215d41d4859711ee0b1426b87c910ea079c80b90110412057c0a880c51ffa07c438f84ed01ee0c648dd40098752165c80b901103e21c8423883a90b2e3ff400481f0856324845e34205856208141ab8473012a2d92239c20505620d5c04a8c1b0752237c25f8b9f1ffa06044b4400980c612443fc875d0ed200221abc35700920f662938bce80170e242ba8827105220bc80b87790fa23ff40f293c50302053419e800a86af0e242ba83a90b2e22b493a85b1067a0604414877923e20792174cb0d12422c0a158c2b1004e0ba41aac09516250ba6024852715cd0ac60138357004e15d415882e883ef20a441787d103ed0ba62d88593012a2c1a158c8290ef241a458942778b2e15d41d4927503020d544b48706840b14640138205056215d42ca85b1104e20a480b90110ef20ba413b9025188611c48348be885d3404480b804915c240946218471175d0ac628c84290a32009c15885970aea0ba2158c0490aea2b0c2ca83ab06aa) (q (ReplayFast.packedGroup 6 0x246878575004e20cc414877910464dec0a88039104e16ac07784af01861cbc00493a5000e099c1d181ad0772162c38b90950d76047412282c30176065441f8f1d1f9201a4103818c817702ec57740ef898e009a058c6d30d02090a031c0b10aea001c2ca85b1105220bc3bc87d1071e4da4411937b20d2030403180ef0b96117c8068ca50cbe101c53590810fe9018e2ba80070012026c03180b10aea16542d888290ef241a480e904f17f102c62ca80b10ace009c2ba85b110521de49b4937b20d2172c9c48a6a8163260c0584121800e018e1d58063219d02c605889af07ba25d454740b189ca02c400385ab00124e041ce800920a219cc9cb8121231e0bdc36640b18aea16542d888290ef206844c180b084870d5412283b900121e3c1d182670a9220ec08e8299057e0a52058c5750b2a16c44148779016206860f880270ace0682058c0b1013607c407285ab0a860c447c840b18aea16542d888290ef211f41ee80b0843b0094543410f875603343d38a62819f19442db40bb87fe0eac00390d100c71a045e240078b2a043c031800714fe009e004800f0acd001e0318a7f0136018c53f8007048608742c88063017600249d2802707560a844338575019e2eaa150c063143d009e003824300c6009c50b421d80c6087450f4027843a001c0318027274a1f5c05d4027804e29843528a74843b15d408c859500c6001c05d83f70b6620a43bc848b0911018e0318595021f001c59280ba80c7043c25a8aa90136018a087c10f043a0a842ca867d10d621c43bc880d0aea001c10280bb0b621464411937b018205348d042a1875e15d44f686891a62434210ec0070176043c24240efa0d22aca031c063096a2aa408c80ee80c7001c05d821d1362001c05d821d0542018c38793a5157d0a8600380bb001e00244c18566843b0ebc170810f151a27a43448dcb040a15d4867886b0a321de49bd8823029a18543fa410f875e002400788c0816312bc5f04063875e081407280631495001e003800f021e02c43838d0914a102c608780b115da08741d7810f020622146b6886a843b043c0038197801e297a087c10f0e0e165c592810f000e003c53f410f800e02c4087847b12922f1a087c47b001e2aa2077c9310011018e0f8880913d5001e003857d000e280a010c78b10e24c72003c063000e0eb4434802080c708a403183b1021e159c0048a7f05422e62031c3e7045233bc3c5887100c612d4077821d032e126c08988190a623ada1f3c22919de1e2c43883ad2639065e1f3800880c708a467780ef18fe12d43c28063244e12ec0cb849b8a5a2aa20cbc5970012159c27387c3086a126c3bc819721bd12ee677878b10e212d480b88270b2e12ec343867c897700242b393cb183508a650f847b1485018e3a9806307ee0394114889d171908a6257870680c70394077806318fe1b64609414b873e0d2c0a5816705ae48c48928228894b28b46e88bc0893728ac2909226819f033c2d9449185962b42245cdd1172112261c78b7e890b0254558448193e60b2c538421d8ade306a072c0e5043a002223fc0092712299223ec8c3146511ce0048a73270e2aaa235c267073642049b3866c88c30254559445184ca1dfa21cc071035510a61c78df687ff122c58143eb84162ac21eec4990a4218e21d2c7f502ae23ca198c67324ad090e007824301762a1c10285390091090e31a82428563037433983a320ad090e12182b085d31bd453842b1801e260c54a4243801e25d455f41f9820e07e2117c86b20220faa102c00f01ca07c455b810f001e07c452f8243045e0812121c00f03e2297c007802503e20814543800f03e22a5400780e503e22adc007824303e22a7c007857501ca07c49be88290ef231241584243801e22fc34089a104850ac64c18a6c848715d40f892cf048612144cc8aa084872664555422f801e15d40f882b118d20ed42d58627001e03940f88ab724461b6438e8681048508160078575135207c415880e524460ebc07281f108fe16b4413901111e248ac38f4103925a2b7a050cc1b237e2f1a007c0090142003a067c38f105232ec417409ba7560022007c0092756003c04d8707021e008423d8bc68137003c1d8809b019e16ac3978009076215d41ee87370dce434407ac46b170d033e1c784808137043c007c00f0e0e026c46e80ce81370cc4576400f801e0eac214400f840a003c04d8af90b561cbc3498fb7012a2fdc08187e68137081400791970f961de404a8c2706820b842ba82e901d62c8404d8c2e801f003c8d280f4801f0e3c2ba800e840b0ffc1d2820507560ebc5d1938d15a908161ff80090b561cbc39b852109ca02542d5872f08520e9c102822e87ff16ac39780090e6e0ffc04a857505d2165437385b3104e40443908bf708d61f9c0818ad485d30d048cb87c90f9e404440685950e421f9c04d82e887ff0e3c2ba800f07fd10a61d78b8687ff14842c885750dce1e521eec3dd08f6259408a8bf087bb24a408a8b8881eb413c6024045808a11dc07c80f510021d04278869d09350f2e1a582a28537147414d41678696059a118c03504610d7e072854e86bb0e3c2a6435786861bf21aac3b926d90c662bc88068623152c05642d58b364daa158cd2d015907de0ee87fc812f09cc04b40b185c202c2010c2e10041001e170800683e3) (ReplayFast.packedGroup 6 0x1e2c0504017800e025400b818f17a62fd461c4017a5ee025400b8bd516320d0420387c90162101c3e4898b202e310c0768e0b03020e1c2d189d10d021b4c82d91db202e310c0768c21047e00aa058d0110fce409204ac0070186063c00b872b0162039400383410162063c180835101290396003818f17b605cc1808bcc8163001c0c780b1000e0eac5ed87bf2639030e97b80c281bf160c1b940c3802e260c06140cf80f24862061c3ab0db24c7443888730f161f44576859b075631fc0f788f701da06044b48b7c81771354060899300f5025e2c28d2e802f005c04b809b000e0eac05d8c27187102ee00383ab0b360a6c05891ad060230ca058c00707561b641a091ad13162c7a04dc00717b1025e00b8097013502862cd85170d1203ec241409b8e522f745ea858102e64d145e7886b0a7a160c969855b12c1025e00b80970756260c6138b6c812f0d0497b80a0802f025c04d8007031e161c1d58bd5178e1b6498e88710f160dcc57690dd16fa31fc07680168137026c1a080a193062c64610840708f61f246db8ba28137001c143818e812f2cf44c18b6a808b01141724095800e19fc120407ba49e46e2031c07b0951012600380de808b1f2480b8da4804f147418c40258d1230a2004c00701be28d2003c0090092009400393550b5638a41e5400f8dfe07dc0a540098012081400381f900c62bb400780950aea018c0038847008a445c4ae8b3d004e2f1a022c00f0b2a15d400482050232018c003829f17ba0ac459e8393178e0b141078dcf03ce05540a780450fa90256031800f15da018c4a88bb6801f018c004800f150d009e1ca83b10b2a14b467d89070de21f6c93a882d08be209c34286830daa060c23b86630ba21f04400400980c6025400480970b2a030c0138977109a2cf2013c009018611a404b8027012a12ac031856701d6026c05d8a848137159c29180ea812f026c013c0090ae6018c1788bb68013018c5ee802700c600242968a868013030c004859500c64e2459e4009818600241ce8595004e15d40038567012e19cc29086d920ae16c43ed80c119e9025e2ba806303e24df4542882901961de446889ac804f026c004c063012e00240618977004e2cf42b393a50a462a22013c6a5176d002603180c317ba009c2c880090aea018c9d288d50b660284414409780c6025c2ca80c3271225dc59e93a517b9025e0318027106620a404b8bdd01431de40048063274a2edc6e88bbe812f018c00480271066209c8088575000e288c51683e9075625ac9d2833d0162221204ac06307b202542b9859500c616c44148779221a025c07580090b964e2459b87e314c5025e04a859500c62f3c3f1821d012a15cc2ca85b110521de43a1839708be443480e903100c62f3c25993a30892193435885f9012e0f944ae8bb70142199c96786851029030e0318a2a812b018c1ec8063012a25d45ee4095812a030c0f885750b2a16c4414877900c616ac23e8bb927020cda061c5750b2a16c4414877900c645945e74095812a018c5434095813615d4004806307ca025409080090b564e0460240958aea16542d888290ef2209c8088063000e025425283e925da4b3c19e80b0812b20a43f68779104e018c23e8bb1175a09a45d740638186025410280630a32103406180cf00c602542ba91bf26d203942ca80071a222c4c1628c1a81cb148c8df8c2c819f030c04a820500c6146420680c3237e02540078ab08187025406180630a5a003c55f40bb8a3210342918ab0812b030c03180bb019e14b404a85210ace016c07288a908e627d2072c46113de37c453540cf81ca1312061c06301860814077800701ee16341fc8e170152103c067865c81ef030c007922300c503be2ba800f000e0bfc2ca8d1114b2200c16293690909030e05d80c3000e0ed403185210ace0bec29685950ace488c24e80ef0b1a15d437f8519000e03dc0ed85a90ada34c421d843d0b6620a43bc937b029a129c26e8401038e080408581a5033e18f498740f78b2a27cc2b380ef1a624e1407b40ef83e203941888a4b270a29b2061c0ef0186081400382b100c615d41d581ed001e16540038521021e34445388a5f04ee2aa2087c575075607b40078ab681df030c031852d001e2a52061c0bb0aea165403180c3075607b429085670aea120469893028187148409893990a4204c42b3921f06be0e3c2ba859509e6444c07b814d270e079416289fa8177018c290802680c7018c1028007053e04642ca8575071e16c441388290ef2208c834937b02be0544022936903f2065a022d011202e0ec46218e0b204a286c104804480d3071c897406380d2018c05d80c281d7001c2b3839b0f3620ca061c575018615d400383b90b2a16c4413882920221de49b4882313ea030406480cb14e62a842b3846b103609143d940c38b2a1bda05dc09b00c7001c031857501760eac1f4896b219e0cf4369868126dd02ee2ba85950b6220a43bc9369203a01a483b8a9680c7009c4c180270c6a018c03480bb095e009c41988290ef215d40758be68177009c4c1855880d325d40348595017615d42d88829105e1de43e893690186043c23f40c38aea16542d888290ef24dec4119369105e1f44406838f13c627a41d583e91af20b8c13a8360817701a49d281f1017612bc54f40bb83e227ca034c00700c6))))) (q (q (q (ReplayFast.packedGroup 6 0x24c2778bce8127026c010804315d900c60188a87021e01ee010939915d900c604d802125ee2bb2010c03100f6026c0108bd501264b445e74093812600c40754021812628ac0188bb701be00c45db83a90041043e4ef8bd482130e2469f409380622edc04d8093150e005c29b85c48127026c0498d7d17a9024e01889df176d00c608480311456043c5ea8093153a2a1a084c09b0212083c5ee41098e0a0ec41048b3d1eba04241548b5b17a908263d2821d17ba00c4515820901da04e406087430eee4044087911711ae2f5210ec09b041f24ac4b38bc716fa169439186d917a908260188a2b18861e1480e87790e86030409e89150502197c128923c800f001c84f418f800e063a056c0070159081e00388c4840b001c9ef4201800e37e20fcc007192907c6003848e838f001c4e741a5800e29320d1c007187906860038494833f001c2494197800e30da0cac007163906360038c0082df001c55d415f800e2dba0aac007091905460038c24829f001c5d3414b800e3052090c007186102fe0038b1e8063001c5ec814b150e02fc018853d0b8902fe5e780bf02422df205fc14f17aa02fc0a58a8719de1e143bc8891167a0e6c1e94121979e053c5ea80bf0af60ec49888b3d26f204843bb414f800e2f640a58a870232169429b810f0b8215dc2c28bdd177e032c2f78b7d2622039c33d88b71d09052e1d88bc719ae1e143bc814b02b22f3c0a78109000e2f6439292d0829f2f1c5ea86d90e4636ac5be414b800e2f64886911517ba2efc3928737167a04ae1c987608243405c66b8bc6821f001c5ec87250213001c5ee8bd90b4a03bc5e78de325c22a1c42d853718a2154c9b240ef8762168c284886b0f0a286c0f786d312a5024e0188bcf17aa024c05fc00717b21c948338bdc806300c425581ad017e2bb4077879900f6001c2ce8bd912ba1c945ee83970b020ec436c931d18fe21ac43887790f1614a2077c007017e2bb45ec853d0b0612ac0d6895d0b4a12740778bb70e4a2f741cb85810b460ec44b08c510f0a1ddc28a81ee81df02fc57683bf00f502fe00392f717b100c60038bd90b0600c41b98aec8127005c5db4031800e2f6403d872517ba47dc1cb858117aa050c9d5803080f7024c5e7807b017d024e5db83a9095625fc0498a8681bf36945e340bf976e28ac2d180bf067a0e2465c8b7d17da2cf484887c905c902fe2d18bb7145612e405f8b7d0596037a05fc0070b462edc1d48bd907921f2480b901103de4cfc99981810da62f540918093150e0ec44bf8bce81272f3c3948093017e2f52075cbb70762168c51583890af632e44e38b7d01bf2fb459e40bf800e2f642c3936481270ec498e8093176e28ac05dc57b1911024e5db83b1263a21c43c59339150e139400b407b976e0eac03d8aed01262f5498e88710f164ce400b8a868127001c8fb8bd880f7001c5db8bd900f647dc5ea407b800e2f6406f89df150d00c600386ad17b22f743598bcf23ee2f5436c803110b6404450d807b15d900c60038bd923ee2f5459e8bdd072a253c2c089150cbe02ec5be92d5017e2bb41d8933310e21e2c3f08a870126007401840bb800e2f648fb8bd50b060ebc85e886b10e21de43c5807b15da1f84543853d017501ee0038bd90087169c36540318b0614f40b7807a803f317c45a400984722f14004812101d60e6c1b28bbd003e04240d1891700622f1400480eb047204845de801f0212068c34b863706ca245c12890ad052d007e0048bc501d60e6c1339049047209cc14f810f01de095c12880a9052e47b4306860f0296007c73f8f271e9e3cf494586211b7d007e00f8e771e963c84226823a803f053c021812b083a3a0473d8e87003e39ca0a7ca03149e28ac51e8a370afe26920a5cf2b1ea63e4c74185cd1ee903be0878239178a0024075839b006303bc14682530061006e218801b085900c63948fab1cc63e6c7458f5d1e8e3ecc2f8803108b5048611080a301dd043e11c810f0442028c12c410f877208e40048bc501d60d9419991450736099c824810f01620a5c394825501ee001c05686d1023903ee08080fa823b13847b6410f877208e41b28333228a0e6c133904904be096c05580a904461b448a587291eda3e6c7458f5d1f763ba409582ef145503ee0d48ff881df03bc14b40f7a0de066c8f3404381ee04ac7418e7b1cea39f40218e7281ef3d3479b8f4b1e42010c7a9401b8a764a22004c007177a2f1411c829f00360e6c1cf8291051603ec12e825906a202b400480d90e5241bc48d80f702f21b4434b8ff90a62398c3af8fa481ef456c7dd8fb31e8e398c79a85f9046100260038bbd178a006c1cd839f051608e407d825900120d44056833d0706030407b4009801244cc026805106a241b4394810f074a228c33f8efa821f14ec26f906f0d9103ee05a813320fd03de07b80fb0ef2042e3e585f281f7236425240f78756223200dcbc5177a08e413383b900360414166820d05ba0e0483691ed19a9006e05a801b171e44cc83f829d044203be8f6860504b903ae1338aeb20ad03964228cd6818714d42d29330816705642bd851f09321674160844703c502c630291ec81431c04381812e812b001c131400b8b360eac2c0837f0962405c8088e0b1886286c81286dd09e220040598477001500ae21b8dcb10d621bc43887c30e92) (ReplayFast.packedGroup 6 0x63c4d941fb8e4e265a0f6ca7f155211ec52f41e58ce20fec8ab41d389d20baa0e7cf9f1cbe06dc78841c189ba487411a41a58aa6493a0c5cf8f1e8e3e6c7db846d221105ce78881af1dc5059e0b38f310bfe3c8a0b3c6030c023dea0b0cde31809052e0e08f0a82170a4c08581af037a3c2a085ce59036638fa069c5d32141034604d8c2c80572be45f785a1001e2e1c5f78af917fa15fc015406980d204ba066c55523fd02962c286a72661003e0528be5076640240528be5001e02b40a580d103024f4c581818718260ecc0668c170b0e1c942b2935d0c1a034c29786cd0d3e1a8c1a6833481a7052c0528be501a2060400780ad27a62c0c0c38c13019a305c2d28576819b033401040d1804202945f2814b01a61c9406840d38042003c056814b01a62c0c1d88157071e382c3c287791b9e303c9688c1306864752069c021029602945f28ced01a3305c066c00f190202b2052c0d1182e052c06685a5001e02b41a283ab0be625e43e48c0f202214bc0528b0301a64cfc2a281ed136a0f7c01040d382961b4c0d3812281a3033400780ad0296378c607850902150336609800f13be02b2052c00f015a277c2f98d5d1825003e0a580cd001e2f94069802125ee0d2c58180a5182e1bfc22c83a10136304c29b81d302ce302423d8b90814b03345f2814b25ee2c0c1d480d30042003c3828729014a026c609853701a103360a580d300424bdc9af8b0307c6305a007c01f02c2304c5f280d300420e241d5931d10e61f4406688e516aa2e44007800882c3007c0a58be502c2034c01083890b4632e40cd82d70696245c5c840d385c2052c0698be526be305c97b8b030042263409ac9710229034e01080d3029604d40b0d2f7160504d609a8341003e0e141d483c10f92405c66b8c08826b007c1648b91070a052c3d387c920224bdc0208b0281a70efc0a580170b4a0992052c17105c2052c29e8583071206b4623881d25a62c0c1208c168137034c2ce83a90712026c36c931d153a09dc63f886b10e22ac419e80ed0ef21e2c70580a50302073c6f381348137034c105802102c205cc1f0809a82e705841c480d31a7e1b643918aa882c3034c10580210af60e242ce83a909ca05cc0b0829f0db24c7413b84d718fe00fc439833d03ca20d43e8814d078e134c8e2924882c3034c2bd83890b3a0ea408c86d9263a08ec11485e318fe21ac0c584750ef20f6c0f28161258d05ce0b981a5041600841098baa834b034c0b986d90e4630a2069c0d3034a07ec2d383bf04cb1504128423b84764c72114c51d093217a2069c1a503f62c4c24c851d0af60eac2cd86d9263a21b484382d509ea06042028541014e10ac0e883ed01a507ee0d281fb13be297a0fdc1fb13be2ac20fdc9df0b4e4b541df80ad14fe0e9c36c931d10da421c05482d52642060453888fd03f6099455480ed0d5506960c7812102e6068a0aec39f0b5d011e0c781a2803f08a42cd81a5003e280c0238a4f09ca33b451b83ab02ba291c2c385a70af60e2414d851d04ea0f0c36c931d13be178c01086fb10da27cc21a86ad210e0ddc27c818103fa0ef493388fe8453007c5019399149505760d2801f1406011c527815d045228dc13a827d07560f143e49011263a09a4525427d834a007c5018047149e05741148389146d09d600f8a03034a0d1413a427787562552134c1a5003e280c0238a4f25ee27cc0ae8229146e069c09186d3148617cc2cf92ac8453169c2bb415d834a14f44f9801f1406011c527852f19da08a451b404782ba011c51b81a5003e280c1348a471bc609d697b89f284d3069400f8a03188e4b444f9822993be292a0aec0470e0a1ca2023d2c100421ad402389f30686007c5019399149614944294047834a007c97b8a02803f007c0238a4e803f05740d2801f26be27ca023c581008e292c1c88228808f007c4f981a502ba08a42d282690a6e293c827885b07660d3c0cd81d32022075c0238a1a82bb007c4f98229034a28dc1c285a30682260c487898b119e292c0c086d3148e16948ba401f8452007c6408a4e803f08a413a8a37003e291c295815d0d6e0cfc1d483850b461e9c96e87870f961f3426187750dae06143dd8747006e0bd41ab86031079007e0d282771496169413a8a3704521274297801e84ef09d451b86f9045109d613a8a4b04520d0c1d8815723a909d611481a50e4a09d49688a4684eb0d0c1c781a50b4a1594392858726ba18341ce82e10956264493e86cd272e06040bf84a30a6a144a134c5a50a6e15da114c02107c208a2131c5871301041e6348107076e063c393862713460f5212dc18f0e4d09462e291470b7d09169c680168487014409e42418b0212ac2ad858f09ba0c749a14201831e19ec39682011f6508fe2c18464808f1b4c023878f219108ee40b82d482830d240a041bf9ce23a5c0df8ea4846715ac71f81bb1d8d03f611980fd038206fc71742339c8a3c6c0de8eca846342b413e4223927e2c0a10ec36915b9083e002808106f60da4001865f052a312a104c37904660c3a087c345031903ae0ca81a3038e045401040df829e43740a8409b93be29fa049c6ff07422abc1dd85a703b6161c16b85e50bba195432d86e325e237b442b83490669008604d802115da01ec5ee803119da2eda03dc39700f62f540108aed013600c45db93d30302)) (q (ReplayFast.packedGroup 6 0x1ee00b808100f6075c044802b04f210cc30383a300fa03142f285dd0c564e5406c928e818b10cc06288c709b1031624f85b480fb09e46f686c3043e31d433584d90d52037203dc081011201f40e4807a811300ac8fb818e80fb063c13c8081226a005c8a1807d085500ae00b80810866043c0158d4b027500ae040818f04f216942de80170866043c319841126ca0cc437f802b018a022416e85e504d605e40c68dfe805702040c782790b4a16f489a83a3041a08ac09b802b05be1c34469410f802e10ac040c13b0102041409e81f7041902060c7853b0101035608181870fcd020600b8331031e09e41d186ff0102007408780d5029a1c6c38b865f0cd616e40018441027a15b414489590d5201dc254414d84f2005c040810f01aa045c03c842d0c0e299c017818f029a1b3434f86a3067505362168535240e2172087c10f01ab035409e410f81020074009802f022e299c03c810f06e2063c0a6854102ee08a20a6c18f04f2005c216860706621bfc366927d0d4211042b685b90d26062a087c279002e0dc41b68331031e0e8c139871b0e2e16e409e8153051e09642a08147062e0c8c2a080ad0a6a05340878167007e3b4411b8ece829b05ec3d7401d8046007408b4081831e03fc09e80d907e9005e00b818509a2020200bc017027503762da8260802f005c040c13d04f20e8c06e8612802f005c0408ded0d8619ac63a868f05b616d2040c18f002e053413c91350746020406c802a829b075409e4081831e09e489a8017074604f406a80dd015a16fc44c856108f205d438d801d028a0a3c144811712b20acc12c4017802e04f2015c2212172004a00bc0d90276005c0fb889a802f04ec04083a3030a414406c8279031e06940e082b50e3601dc144861301aa44d432f80030aca045c03c814d02e2005c015414d8d26053419e80ad05f2256419181cf01ea1f9c0e98102830b09e41d1871b0cbe000c38b9051031e16e409e80d50c2613240a9408184f20e8c04084d12642184c09e408184f20e8c09e80dd0c2611e426686bb010206640e84081831a10c40ca82470102083403e81848103480c16e8321010106561d1825d273e01fc18d822a81030634218825d00fa0a140408958831b0e8c12985b50cd640a20c2c0dd0229060e0d881b9036a38ea068c0d117ed05be57c8bfd06b647520b1cf611d5e3d8c0fc8f48812b063c04a415f84f2161c04a41518b1216041cb8779203a25840f389150ac61b020a7c0cb08a9050e392800682430d2439940319306116401840af8b460ec480b90111c161c7c99981810da6048c098403987160eac1e287c9202240942d19017196a243c3e5901d0ef248bc8868581122a40c461387430bf21abc01c898b062a06140c180af0dae192c39f4115821602b2087ce391c5e38cc4108e3c820f04a400f40fb834a001a06fd2d5000d025604a801e80f7041c09e404b87321dca024c1430041011e1df8016800f012c0108007032a01240c68047003e21ec0a84047808e001c0ca8049031a0ea40258c2700410126003819501f6053c0038dab0329001e02483bb0096001c0c68047004226ac122816e800f012c0238021017e4e64109814f000e2e140af83af045e1c82025c095003e4b040c6804705ae037c0908195075201ec08a810f02de168c7058c4314361c840c086d3009649a40a78363054e279c6b74121812a007c31d807b02dd043e04a801f008e21ac808810e80f7025400f818f00f5045604a801f008e1e1480b810f93ce0dfc1cf815e81d70d0c01040498092007a06fc34d06a205bc06f81630319037e1a6818d038e0654024801f008e037c0b7834b0042005c272811481bf0d340c68049003e011c1c5818f032a0cf464b80eb00f7068c03d818d0716012400f8731021e3db40b181950752325c9e2922f032e1f240908225202e08046db80de82c74e644ef819680f7068c0b181fb00f5058e64081a281f711ec0a840f78432003a06bc09d253d02fe05f826925820ed406b83cf06ca0d9c0f989170f6a4d3c07b80fb1ff202b404e91f70a0605e444c41578bbe463a0a1c6b5050d035e13483b5064e050c1cd90711ff241b410e80d682870d3c05f8275076a4d6c0a18b73209e218c3a584cb14e1050e05f8275071a096c0ab858504d20c7c1a78327017e09d496a83b5043a09b415d836707aa1604827816310c647dc3a584cb0286297a0abc27504b61ad41a780ad02ae003a12dc0bf25aa0ed49ad8269064e1b4c590828304b509b61da86371ff241b4837934b01420f34486425b8572261415e41f3817e161413483b515ba0d9c9a780771ff1055e0ab85ea81ef245c07b934e82d3150413685da820f05a409d40bf820e4b040c780bf09ca03aa05fc0bf2582063c393914102de07cc2c08195004214340cb41f3867a096c1eb40bf831e0d3411c82690da60ed456e91ab06ce06043da88ab01da07cc05f42878d6e30d2140c15702b22f4213ecc810041050e55b86b5028509e62c3818e84d30d341344163879a4b04382867f069e05e42c0833d07720a7c08c80210d6a41dc43088630f7a1d2c13e835d1142058c8cc82d11dda338c6708381059e09e4133875914e109f62658ab084eb4b0401042698772449c1b282390665099622690db048347f40d0423b82ae008211ac353061d08a61a484fa8427) (q (ReplayFast.packedGroup 6 0x37443bb8779202e1f2c6218125253504d60a182108013003c0ce819502ca02b4004801f134e30a458685ef026a2e649aa802082cb0654007819d003e30a458683970d221ddc80b81651086016a0b2c00f033a30a40ca8b0d01de05920cac195015a084c1148164804f30a460d869b1266203c0134165801e06744914009833a0654586801f0532067414a873b02ca00245cc419d890e007a0c1c3bb033a07f206bc22504320822069c2130419006e054821d032e05e400d8197013608ec718401b832e026c159821d0306035c0bc81e90036108498680170535006e0cb821d0306035c0bc81e90276034c00d842c81a7065c04d82b30432087420a80790536005c069822c853708ec33f82a7009204b477941e9832e07a404d4183832e026c0c182b103d308ec769418385360ac409e80c1032e026c1598219043a08ec01082b90466005c06880eb0af60e3c0c181e904f64afa15cc1970136087408c867f054e3cc40af80351de6018420a8ef48537086410e80490466008435b80d0806b00d431f8791279d015e225829a8037006c990805685670aa4158823b1dc10ac60cb821d02f10abe030818e8553065c04d4147893a051a0bfc20102fd01f62a8807c83ff2ff40b68020833b0eec0ce81fe805702e40159374854f012411d8ef6822b166408a42a5844a098a150c501003d0a760648b4a852706cc149429b834247f463641df8c1203f20a7c1fb03be414a072c14f0fd61fc480b878101c90a66007801f052f121c5f7429587520e246fb894118510a4e1128250824f176c05a813a800f049c0034291a12e001a0c2c185000d0a3e43b8006851b485c003428b8c22001a03fc07f000d030e0618006815f02bc0034289a422001a143c963000d0a1699180068507173c003416982d2001a052c0a5000d03f607e800684f335f400341e583ca001a066c0cd000d08fe11f80068087010c003425184a2001a136d309000d09ae4e4800681df03bc003401b8036001a134cd91000d025e04b8006823f047c0034263910e001a130c757000d0976185800684b74cc4003407780ee001a127c4d5000d0916152800684874f4c003423d8aca001a11bcc63000d08d69b28006846731740034231a2a6001a117d1f7000d08ae2e3800684531b2c00342258b4a001a110c5b9000d087629d8006843314d400342158b06001a109c5a7000d08462e28006841b170c00342098b7a001a102c5bb000d08062c3800683f7161400341f78dda005c44541f3883a033e067813a83471b640d141f1a39a476c15e41ed800e1614317823083cf143c00340f788c603da039c073243107563ce800683a7476c21641d18766402c99e41c9855e09720e3c13b027a070605a92a6813b027412141778a4a3c2a029c25904be014c986414b810605dc0da814a8373077c0ee802c836714dc00341b18c3606960d087ff0c89068e2cd83ab20064cfa0c5c079085906162a08d4b085504e6356813882cb003c614866516b9049e2d383bb10be07f40ce87aa817b04cc05e4123955a101a07cc5d7027503160ee8b488137026c5548185152a001c05680c50ca6037c3948a7f002e0ba2062c185152a0eac04d80ad071203e455b8983268a0254010886b10e60cf416b87d1047a0f1c06281a50346365c55f40f9803e049c554859f030a2a541d5809b03b6233400380ad0886069c0b287c90f96404480e933f0e42372c36986230daa1a0c53f812301f22ac455f906911221bfc01091eb14e105960c28a9507120eac20387a7078e0cf4010895f0349049e554859f0136061454a87770ef240443e5933f268a372c20386d3156e29fc19e81a726e103e68188915194a085204dc16514e22aa452f809b09ca16840c28a95119a001c0f6818b0f921f2c80b90110ef2382c621933f030203e43698123024e2ac20c5c185152a1e9c484416594be2fb40f6409b956e297c0c28a95000e02b49a2910f10d605943bc809b0d9614ec1c4855c830b06c455b818b000e1c9455f818503662ac20c2c007072e419c277818514bd06ce00381b30086297a0d9c1b1156e07ac88781ed017e05920c5c0070b8a001c0d88ab70a760fac0c541b1800e030c05640f3815a1cdc0798d211a46297c55f88cd026a47ac01040f3822603cc760416594be059400f41a5803e22bc54a41a3977a099c33983a303ee0a720cfcb71078d04b6096815e831f1894236818e816f179405b8cf080730d1401c419997de03c457c41978a82001a0cad2f7000d063e0ca840a80cf019c237818f08110656882819e831f44140f8418d9ed2397c0da8f108317265c010418583024f4a0c1cb4b13be2daa0bdc785202e365c3e4883082ef39447b281b71e0505d62a89317102505ce1c9845082e30d2469a40958b361b6413b4093812602520b3c3990469057e01b820482a7057c108414d8a0e093a09fc36b041104e61318094826f057c97841278af6049a008c397027d0036008800c803b02844974013802600740bb410f85be1b7c875937f087a06a207ec5c700ed037689a800680ff190403f85a5214103162408a94817b0ad444c408991360af2040c1d9113202b203ec07d030608ca03dc1731cbd00ae05e8138802f02a40c78279002e0204015807b24a101f607e8943036606dc71b407b802e09e4040802b086601ec0c686bb197d) (ReplayFast.packedGroup 6 0x3dbc02b826508963c9473e81a102661fec84983f307de056c76c830d060a3e2c3798162811b108c034808d026603da046c61f03f217c408c8eb108960692034c00100aa04647ca8e5d1f4e108c20e8f771f0e09940fc8e8502663aea02ac083009f04f40008015027602d400d819d0472299a000c119084e106c2108007009e000403180551f5a0abc7c34063800e04647b782af1ef1015608c815e8003001c08c8e5d1caa394c0218e5f031e17ec236815500022d42027c427027604f405a841b000e005408c8169009e015472a80691c990156213813b027a02d400a8169009e106c0038421023201540318f6f1e7201a60d092150ff1018e09d813d016a00540b48119025a17ec1f88f3680ab108420d811900a9013e20d8007084e04f409d84210552086408c8043009e01567bb8f411f0e00dc03681b2809f001c023811908963dbc7a58f3900c200d4791804f04a63d7c2b481bb1e0a080c76b40439cba112c729402b84be0d240e44015802a044404f80da802b02a40158243002a080402380ad008604f41228055002e24441a980ab00923b9202ac02b076e005410082050cc2330433d801a8057005410080a9027a044406c867b012a02a409e8111009e04ec01582b50036366404a801b002a155c0ed804301be080410280a9027a04ec07f802b03ea0ad4088804f01b201545578047015a0c0c08e405586ce09c493780b70ba900ae1dd826a802f04ec05e813c802b037406980430426076c0238069003605e4015801500aa018c00b8243011a4b0c27e80ab0092338c2b6406980d2005600a811080d34b04069872900ee4b0403180692522024c453406980ee4b0406980430426076c39486ff026e15b435e84a880c7034c02a80170e51015601580770086084c0ed867b0dfe018c2b64005827601540238005085607548e0889901350156076804701f2051c2eb80bf067a051c0c08126800b04ec02380ad000a10ac02a8899085610c43048147008e03e42a880750356001445e80230c8e0d3408b823100fa01a4137833881f3066c002c43108561824002809d04550016002813b00ee01d4218842b0c12051c02385510356450c11588bd0292481c26e4005828e03e4002813a81f307ec0238077017e03e2002c43108561c4c0ea832907fa051c023832f065a096400282251ff2481c11882030bae41c4269930c800b0cb419786090142053403a800507fa07ec023814f0ada47040d4811708763fe40e6907105760c4c98641478856010c134809d117903162a881ab04560312093cbef024e2c3202ac04700aa051c101419b81f6079a003c0070152395a003cf81010607040e8813d0336071c003842c838f0c941298f3d227e071a0cdc19b1e1107460cd8f090382020c2188f81064a0ca40e88253227d074608c81c71f8622047e341c780c204640d941c1808e026c0cd8f09010604ec09e82b510f9066e0cd81af036a3d8a0d9d2992319066e041819b227e00cc0c9821d008e4a8476d419b833606be023809a833706dc7c881af1f023b6c10e80610232022c3a890b7008e05e41708309060a3c9c2fb821b0c0618047f884211fc906660f48430824f0e24093419384a610c20c5c1310313003404d40e1809a4d4c070406f80de062a0c2c07d0161060e1128219050505f6250828c82df0d142d0812282d30adc5334127a78a0ea46a4410f844a043a088c213030503460688c9327ba05640b74107a04641c2080c00d033102ae11d809a800b0774002827f041d029e78081b71ea10246222904b1819011e0cb800d046205a41a585db0122080411a800d01a2030402381fe8123065c2ed80910ede029c093813b086201e4088802c812b084c12840918122065c4c74091801a0a4c053813b00ea049c0c9802d013a0612032c2130311014e0cb8210801b065c055800d01220d3c0eb84310826476c0e8400d8122019402983b3069e1e3c0b481d9267a4b041cd800d01ce041a006c1d5001a05f2029c34f267a07640eb839b065e4b0402940658c6602441ac806503ad0246055834f0366066c0eb401d9116007433d403981222a944cf8beb184600e45844091812a024452b8011155502565468a9d15e102461a28a9d012a0e2c587407f86de0f4203ec017012201f403f8349003501fe100807700fa18bc12b868d0d26196403f8c83272901fe04e80170f6a040493c407d840201dc3178017012208cc03e813702a60a4436186570152071c12c81c10152094409e807f117507061d080170402088409e813b06ee07020e3c3a1026e005c17e81c680fb05a405680170122080400d80dd03de0954305824b045a014c03e41ef8152462412c4147828e079a003c19703d2108400341e9843a337a0cfc0e9269242fa003c21d000d06761a4825e800f086400d819d00a2100c003834904be08e407c419d8692089a008c581072e167436c83b112e2419c9998c7f10d621c43bc83db0f1600440f740bb81764cca092c3ab0712067a059c5810afe302a004c16500120494056801f001e08042bf80cb0166308406b81431a360a62059c00f0afe05940048125015a007c0ce8b0d01660ec43f08c1b275e1e140108779103a37440a18296833b05940048125015a0b9c4ef8298832b080403b4165833a003a092c009032e04d414c820101ba003c00f8b0d0712)))) (q (q (ReplayFast.packedGroup 6 0x405c3e48785039605ec010400b8002007c00082250262006c109800b0202443a005c001044a006c098800b004e02ec0188c1a801700041128131053e009c614800b17da2d72013c001044a351c098401b8002006c013402b82ea33ca013c001000a089409886d9042600fc7fc8af9024a12445e288a4803708940988a9d013500661108f14802f050c40e401387421bfc0b88aae800f3154260813900410016000801e8007028c04c802c800300040028013053e001c00180a90276395c72f8e5b1a963954236821704723932000c0070002005c0548859003100160008643000a02a400cc13d033210b2002c0070006005c0028e570832006200bc073019d001600391db0026000415e8467002e027420a8419011200140154017800e476c00982bd08ce00fc0f886190006000408c80191c9a397c72985f50c8a06c441b84430d2a005c0868e3e8033004c00391db057a07c4000841d026602940fb40138152000c0008119027604f472b801300f2016472a818f1cbe00ec0cc806e802b11b478884eb1f3d004e00a813b108204f2003c219045e030c0008015008e006c054813b000a004c08a4003800200540238083027604f40018027005e18140038219018601dc13c822f022a080425e801323da041a003c02f010604ec00c8105004e000c6a58f17000e00bc041813b00020064082803b006a0874023809b00060054009807a800f011c04d8007002a04640194035808e026c000802f010604ec00c81050076009c0018d4b1e2e001c00a8119039e00ce06a818f1e0d00660178083027600040138003027a02d400a811700324e5404e845d10b22f1407440198276005409e80b5022e00d409e81e90c0a02e4328801900fa00ca01ac21d077218140238bb505760dd4137833b0cf218c4371827f119610ba019c675012e19da017c0270006020c09e813b016a000400a802f086210cc3b780790c1e03f40168117214600aa017c0270006020c09e813b016a000400a821903d201bc216811721460ee419d83750d7100ae1dc86e4804f020c09e8001004e00ac10c81e903a500ae09e843108661dbc8ed860f01f9009e00180470136009c126814a804f011c04d8001010604f409d80b5002a05a4001811903d2106c126800700c6063401b87a11e0e06d47b04003810604f409d80b5002a00bc11c8083000200ac0418001000a181400b81fb027a02e4023813b00ea005410c81ab0292197c00180b5005e0ee400c82bb06fa15b4110826f06ce07a404b80bf0552087428c81810cee0a1490391f5067a034200cc13d03d208640f981ed0859005e09e800503d2086409d80b5002a00bc00b81f3030a10b200bc015008e0ee42a89071033d001609d813d016a005401782b5042200140618077045e02041008cdf064a10cc05881070cf5001607d8211027604f405a8015005e01d415a939519be02fc8cf828680030004054813b027a001472c801700ba017c0308f0b1e7e3e0c15a832523b6030c0404017800a000400c80a91cb23e7409e813b016a005408c80351e52005c15a802f1dba0a7c01982390116316479f40178152000402380170216026a00bc0050002006401380a91cb23e740968f73013a185c07e8047013604f409d80b5002a052c1238193060a01e490c822d176a045a002c0a90032000408c81af000a005c0db814b1e1e00f42188f0704a6018401a8efc807b001405481af002e06dc00c80271e1e04b47828001021604f409d80b5002a01e420b81171e1a0a7c2f8803d23b6473477f861923ca13fa01ec04d008e030c11780e902f24a246514017815204f40d78001000a042c026813b016a00540238e3f011e394400b8079022e00b40a2803d018608bc0748179060a328a01ec079239a428c1794017815206bc00080051c7e023c7288019004e397409e813b016a03ec00a811908623954147825300d613ac725818f04f6073c7fc81690d262dac34b8c9c800b02a40d78027027a04ec00082b5002e0c942f0803d037a3934021809d009e00142188e5508da077c0368e5f1ff218a401f4043815206bc0008017027a04ec15a85e1007a06f401380cd00860a24007404f815206bc0008017027a04ec15a85e1007a06f4194803f082e1bac72d403d815204ec09e80b5002a00bc000832500ea0ad40138019019a011c08c8cc71c623b44096805f1dae00d404e8ecf0c2e03f406281930a162ed41a4822c804f02a409e813b00023e4472b81af036e06f478482b51db5006e05f825c8033000406681191e9e3d5400c8f530036109420f8f4b0512112c2fd80271d5a04cc73b803d04820fca013c047015a3d347a88f4f02321494033401b80023d4409d813d1c9e06bc05381bd056a3b4a00cc0011ea2011c321801b027604f472780b50ede026c05381bd00323b4a00dcf550be23d3c0008f51019a011c08c801b1e9a10647a58289089602b40d087fb212614ac1f7401b9eaa3d3c0008119040e3ab4099824f1cee113c00740018232000402a808d0036393c7a98423083a3d2c7a68265040e39dc0998eac80370154046800100360aa410e811900d2013c72d8423083a3dd47c28057089617ec79581a10ff6424c1f983ef02b600f476f8e83061a04cc09b8eb908de009c033408d800e107472b404f809e01a42f8801b05520464211841d011a) (ReplayFast.packedGroup 6 0x3633f927d073a050c0bf400b800e2c4c004c001000e378c5904007800a0b9c003802f0029001e13a8005805e00140048345000e002c61a8b650b0201b2005c3450af645943c088650ece01b45b94009800a00bc0b08bf6800f001401781ad000e008433f8179009202ac4d58c350a56082c77c821900f1001e002802f1336048461a4005800200bc003800915f22fdc2bd815900161dc43bc800518fa373c007802106b6414435693370019002e0048007005e2fdc2bd800b10da1dec0f18c7d0182008483e8bef1b962e1a005c001001200bc5fb800715f215ec405800b02ba003603c821f03b60e8c1dd82d7034e232c0098d89111d002e000880b0f7a00bc0048bf702b214ac003827301d600840e281c3071e1c2c10586b70a8e00fc16982f5032249940434009800e00bc1a280090042002c0008021068a080458981db13be0eac616806b03c2003c06090510ce6079410c84630d9a0ff40874009800e00bc4cd8345074617cc1d587c900d640440078673043e32745cf8dcb1835001e000802f000e0e241a280090042266c5898b6500da15144ef8277185a1b4c0d38349193d00261a2800916ca002e3b5897e800f00040178af917ee02bc5a5852b0726001c0058c8b1322020c0c0800d00f6086403281ad011600a40588e92801b00bc5fb81e30eee40440b690bd004205045c3400b805e2fdc05781e30eee20443d490110af60cf407582d7001601e416a90bd0302245c5c3400b80022be41dd8b4b0f4629bc0d3823901da2e1c04583af055a025a003c02f17ee056429580af03c61dec405857b000e126403c81830432010c753400980a2013c30e4001801a002c000802f17ed00060008009006a1ce4002807b0186003a005c001001601340b7400d8012050c006800f002200640128dab17550066005800d001e0e5c1d88072801b0024005804d221e030c03d40098016013400c8eb5001a002200cc00d03d6002c053800f0102011c73f400d83f600ea000c00b001a021480b87c907520e24039804d0136003c45a80210032009c3399015221e1a04000891f003e054a013c00b010a405c3e48389011201143c5887100822cba00cc00b001a021480b87c9003222d40108389075201342d08123067a0224022818910aa026c0cb8073001e1e1480e80310ece009c0a88b6480632dcc1518baa8033014c04d400d8312002c04d8197001a00c4053800f001602a432f84370b4200cc5fb8019180a37b401083b1012500ce023857f001610dc2d0803500b212dc25685ec806300c404d400d8136003400082a5006500d60058777202e01a2019c197001e011c00580a7009a07ac75a80811d010036006800a8023002c02685a100ee017c1ad87f70f1a015a006c04d221d002e0058c29001a00445ae84b10066003a005c00d006a050c005400d806e00d400680111836018c02d805480c729a46f18b5e80b71e044328c29072e4b8c60d4037806a00440ca818900b61ce40ac8037013e2d6202dc03503122a7460c40378b4600d40c48777202e01bc39c8dab172900d6017801116ba2fbc60d8051009e0242008c011006a02b401b83bf07520e241a2806b12fe0f14603809d0f9100de02d81eb00c62dec07a803680c7016c08f8bee80b7004401a80ad01662fbc02d83b504ce445c48e877724a631f45e4405b9852003c0468b98806b00d41c4807500c61ddc808804100b501d6008800e80b701d45cc4035801a2fba008c035032e026c008821900f6087402d873902122fa202dc0110516003404d8c29153a378c02d807a8073087c0b340118e6e30a439b87a503f607ac01c8011000209b4052403983d606b40c1803880b703bc60d403d887e00f200cc57f008e016c3bb877d0f0220043f78865092e114c81883ed0d5a0062002cce500090006000818a8163000407040af853a0012054c0e50009029e00081648013000400440a5800203ca04fc12b0009027600080ae812f05cc0024045808a0012005c00b047d02560058250812710a4002408f860e0012046c5ef0009022e16380048113239400240859b4a0012040c0010f8901f60008dba80f700043cc4079800204c203bc7df000901d639d800480e737dc002406f9ad60012036c94d000901ae667800480d31e240024067800233f2031cdd100090186094800480bf42c4002405d800241fa02dd0f30009016688a800480af335c002405591220012028c0c90009013e1658004809b03c4002404781960012021c00101cd00fe0428004807b002c2b6403b8016083201bc001000a044c34982ed1d7900d6005825a8067087420640318016098a017c00b045100b6005800100a2115c071402b843a046a00fc197018d006e10082aa8033085426c4015802a0b8464082810cfe00340bc89ba802b320461a400b8002002c112801500b60e741d9879907a90056000801f002a088400583d7069a002a00ac00b003206240c38213161a002c11286d9007e3fe40c48019030214947c88f9f002a11c47c184671d6d006600c80010016003411282130d8e22e401540198032002c0bb81888017000401683890016006c11281310426157c00f89830346008424883cb114900b61098af90017000400582250262084c1508c430f1621c40169345170d00b600082250426002c1508c430f1621c485e8130804f)) (q (ReplayFast.packedGroup 3 0x341cc80110432003c00380170286006c58992d90a56040c7fa400d8022003c002800d042a035c0a18001000e09f45904011801e00540ab8011043a04d400240158002004410e8005001e0ecc34f8007035a005c16b86c5068e470c492843918ca008c0ee84a102fa00ac01c813f003a00b4009c08f044606fa008c005001e1a7c006801123862492008c005001e00341cc83b30d3e001c0d684390aa201c41958c650652008c0ee813f122635440a1807e801b4e5c006400f800e00140d6800f076600bc008843918ca0b741a683330492012c596867e802300bc002885112ea19fa007c02f000a0ecc0ca90090cfd) (q (ReplayFast.packedGroup 2 0x2c4c0ac80071da9002600292c101d5001e0d68007005e05e2003d2c10009000e0008007005e2c4c0028003047a0022001c001001a004410c800f0d3e001c0028353002a002c3628003004605ac16c802b00ba00e433d80128007127410a8099014606e400186e1025e028401e400b8002002c00ac001000a) (ReplayFast.packedGroup 1 0x1809500020aa2001c189000300bc0028003000208dc003800900c209840338259047201f2004c34d0009001e45c800480030024002834d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34321 : (runProg 6 (evenMask 217) (s34321,get4 s34321 0) p34321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z4777,Z776,Z776⟩,⟨Z1756,(R (R Z5743 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6640,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z139,Z3991,Z139,Z139⟩,⟨Z1116,Z4977,Z1116,Z1116⟩,⟨Z2002,Z6058,Z2002,Z2002⟩,⟨Z2787,(R (R Z6939 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z329,Z4248,Z329,Z329⟩,⟨Z1345,Z5279,Z1345,Z1345⟩,⟨Z2224,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,(R Z4592 u103 103),Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z5534 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6472 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3458,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4824,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u100 Z1858 100),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4042,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1149,Z5027,Z1149,Z1149⟩,⟨(R u109 Z2116 109),Z6106,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7011 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,(R (R Z4356 u56 56) u120 120),Z359,Z359⟩,⟨(R u91 Z1392 91),(R (R Z5308 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2248 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4627 u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1533 93),Z5572,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),Z6518,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3506,(R (R Z7471 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z972 84),(R Z4876 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1920 u103 103),Z5958,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z6766,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,⟨(R Z1199 u88 88),Z5208,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z6170,Z2159,Z2159⟩,⟨Z2990,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4408 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1426 60),Z5455,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u100 Z2286 100),(R Z6402 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3327,(R (R Z7418 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z585,Z4676,Z585,Z585⟩,⟨(R Z1627 u16 16),Z5623,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2484 u80 80),Z6552,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3591,(R Z7565 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4952,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1972 u104 104),Z6010,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2743,(R (R Z6791 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z294 u78 78),Z4210,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2187,Z6222,Z2187,Z2187⟩,⟨(R u91 Z3045 91),(R (R Z7197 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u14 Z477 14),Z4462,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5488,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7435 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4734,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,(R Z7743 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4802,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1787 u36 36),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2551 113),Z6656,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z163 u36 36),Z4006,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1131,Z4989,Z1131,Z1131⟩,⟨Z2039,(R Z6070 u104 104),Z2039,Z2039⟩,⟨(R u63 Z2807 63),(R (R Z6944 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z340,Z4319,Z340,Z340⟩,⟨Z1349,(R Z5286 u103 103),Z1349,Z1349⟩,⟨Z2232,(R (R Z6312 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z521,Z4602,Z521,Z521⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5540,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2360 109),(R Z6482 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,(R (R Z7457 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4831,Z926,Z926⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2589 49),(R Z6710 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4056,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1164,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1164,Z1164⟩,⟨Z2133,(R Z6122 u88 88),Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R Z7030 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,Z4377,Z366,Z366⟩,⟨(R u91 Z1396 91),Z5424,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2255,Z6358,Z2255,Z2255⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7404 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1556 29),Z5579,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,(R (R Z7477 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),Z4887,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1934,Z5974,Z1934,Z1934⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6772,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨(R u14 Z261 14),Z4102,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1209,(R Z5214 u103 103),Z1209,Z1209⟩,⟨Z2164,Z6178,Z2164,Z2164⟩,⟨(R Z2994 u124 124),(R Z7176 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 (R u84 Z1441 84) 91),Z5459,(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u45 Z2299 45),Z6410,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z594,Z4686,Z594,Z594⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5630 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,(R (R Z7611 u64 64) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z4958 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),Z6022,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2768,Z6832,Z2768,Z2768⟩⟩,⟨⟨(R Z298 u78 78),Z4220,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1317,Z5241,Z1317,Z1317⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨(R u60 Z3056 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z489,(R Z4524 u103 103),Z489,Z489⟩,⟨(R u93 Z1487 93),Z5494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R (R Z7440 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4740,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5725 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3668,(R Z7771 u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4809 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1800 100),Z5802,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4018 u103 103),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1141,Z5006,Z1141,Z1141⟩,⟨(R (R Z2053 u36 36) u56 56),Z6086,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6974 u88 88) u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4336,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨Z2237,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2237,Z2237⟩,⟨Z3198,(R (R Z7303 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z538 u27 27),(R (R Z4608 u56 56) u120 120),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1507 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6496,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z957 u20 20) u27 27),(R Z4851 u103 103),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5843 u56 56) u120 120),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2603 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4072,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R (R Z5038 u56 56) u120 120),Z1174,Z1174⟩,⟨Z2145,(R Z6138 u104 104),Z2145,Z2145⟩,⟨Z2952,(R (R Z7072 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z377 u16 16),Z4388,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1407 91),Z5432,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u100 Z2270 100),Z6374,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7408 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z568,Z4651,Z568,Z568⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5601,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6536,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3545,(R (R Z7481 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1029 84),Z4923,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1943,Z5986,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4108 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1254,(R (R Z5218 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2176,Z6190,Z2176,Z2176⟩,⟨(R Z2998 u124 124),(R (R Z7189 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z465 14),Z4442,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5474,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u109 Z2313 109),(R Z6418 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4694 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1654 u88 88),Z5636,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),(R Z6570 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (R Z7662 u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z4962 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1987,Z6030,Z1987,Z1987⟩,⟨Z2779,Z6912,Z2779,Z2779⟩⟩,⟨⟨Z309,Z4226,Z309,Z309⟩,⟨Z1327,(R Z5260 u103 103),Z1327,Z1327⟩,⟨Z2205,(R Z6262 u104 104),Z2205,Z2205⟩,⟨(R u60 Z3066 60),Z7245,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z501,Z4536,Z501,Z501⟩,⟨(R u93 Z1491 93),Z5501,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R Z6454 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4745,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1734 u36 36),(R Z5730 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2523 49),(R Z6606 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3679,(R Z7805 u104 104),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4817,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1848 100),(R Z5817 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2575,Z6676,Z2575,Z2575⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4024,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1145 u88 88),(R Z5021 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z6094,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z7000 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z353,Z4345,Z353,Z353⟩,⟨Z1359,(R (R Z5299 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2242,(R (R Z6330 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3208,(R Z7336 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z546 91),(R Z4622 u103 103),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1527 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R Z6504 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R u84 Z967 84) 91),Z4857,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R u113 Z2613 113),Z6755,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4087,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),Z5045,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,Z6154,Z2152,Z2152⟩,⟨Z2965,(R (R Z7076 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4404,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1411 91),Z5437,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u100 Z2277 100),Z6390,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3320,(R (R Z7413 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z575,(R (R Z4659 u56 56) u120 120),Z575,Z575⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5606,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2467,Z6544,Z2467,Z2467⟩,⟨Z3555,(R (R Z7486 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R (R u84 Z1036 84) u88 88),Z4930,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1960,(R Z5998 u104 104),Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z4196,Z285,Z285⟩,⟨(R u93 Z1286 93),(R Z5227 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z6202 u104 104),Z2183,Z2183⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7193 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z472 14),Z4450,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u84 Z1456 84),(R Z5482 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2317 109),Z6426,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z617 u80 80),Z4704,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5643 u56 56) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7731 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z4971 u103 103),Z1107,Z1107⟩,⟨Z1994,(R (R Z6044 u16 16) u80 80),Z1994,Z1994⟩,⟨(R Z2783 u120 120),(R (R Z6935 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z318,(R (R Z4239 u56 56) u120 120),Z318,Z318⟩,⟨Z1336,(R (R Z5264 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2212,Z6282,Z2212,Z2212⟩,⟨(R (R u60 Z3073 60) u64 64),Z7275,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4540 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1495 93),Z5515,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,(R (R Z7449 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z771 u80 80),Z4771,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1749 100),Z5736,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2527 49),(R Z6622 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z830,(R (R Z4780 u56 56) u120 120),Z830,Z830⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6644,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z141,Z3992,Z141,Z141⟩,⟨Z1119,Z4980,Z1119,Z1119⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨(R u63 Z2801 63),(R (R Z6940 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z331,Z4314,Z331,Z331⟩,⟨Z1346,(R (R Z5281 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2225,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z513,Z4596,Z513,Z513⟩,⟨Z1500,Z5536,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z6474 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R Z7454 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4827,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u100 Z1859 100),(R Z5826 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2586 49),(R Z6698 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4043,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1154,(R Z5029 u103 103),Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z7012 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4362,Z360,Z360⟩,⟨(R u91 Z1393 91),Z5418,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2249,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2249,Z2249⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4628 u103 103),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1535 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6520,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3527,(R (R Z7472 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨Z2628,(R Z6767 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z249 14),Z4095,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z2160,Z6172,Z2160,Z2160⟩,⟨Z2991,(R (R Z7110 u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),Z4414,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1429 60),(R Z5456 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2291 u124 124),(R Z6404 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3328,(R (R Z7419 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4677 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1628 u64 64),(R Z5626 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6554,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3595,(R Z7605 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨(R Z1973 u104 104),Z6014,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2752,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R Z295 u78 78),Z4211,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1310,Z5238,Z1310,Z1310⟩,⟨Z2188,Z6224,Z2188,Z2188⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7198 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),Z4464,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1484 93),Z5489,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6438,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4736,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5720,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6590,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3645,(R Z7744 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4804,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5794 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2552 113),Z6658,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4007,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1138,Z5003,Z1138,Z1138⟩,⟨Z2045,Z6074,Z2045,Z2045⟩,⟨(R Z2810 u56 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z343,Z4326,Z343,Z343⟩,⟨Z1352,(R Z5287 u103 103),Z1352,Z1352⟩,⟨Z2233,(R (R Z6314 u16 16) u80 80),Z2233,Z2233⟩,⟨(R Z3183 u61 61),(R (R Z7300 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z525,Z4604,Z525,Z525⟩,⟨(R u29 Z1504 29),Z5552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R Z6484 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3465,(R (R Z7458 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R (R Z4834 u56 56) u120 120),Z928,Z928⟩,⟨(R (R u100 Z1866 100) u104 104),Z5838,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2590 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4062,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1167,(R Z5034 u103 103),Z1167,Z1167⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨Z2942,(R (R Z7069 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z369,Z4378,Z369,Z369⟩,⟨(R u91 Z1402 91),Z5425,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u60 Z2258 60),Z6362,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7405 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R (R (R Z4636 u56 56) u103 103) u120 120),Z560,Z560⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5582 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,(R Z6530 u64 64),Z2435,Z2435⟩,⟨Z3538,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),(R (R Z4890 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1936,Z5978,Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4104,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1215,Z5215,Z1215,Z1215⟩,⟨Z2166,Z6182,Z2166,Z2166⟩,⟨(R Z2995 u124 124),Z7177,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z455,Z4428,Z455,Z455⟩,⟨(R u91 Z1442 91),(R (R Z5460 u56 56) u120 120),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2302 45),Z6412,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z595,Z4687,Z595,Z595⟩,⟨(R (R Z1632 u16 16) u64 64),Z5632,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6562,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3615,(R (R Z7652 u88 88) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4959,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1978,Z6024,Z1978,Z1978⟩,⟨Z2769,(R (R Z6886 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z299 u78 78),(R Z4222 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u60 Z3060 60),(R Z7231 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨(R u93 Z1488 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z6446 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,(R (R Z7442 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z724,Z4742,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5726 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6598 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,(R Z7798 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4811,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5803 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6666,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,(R Z4019 u103 103),Z172,Z172⟩,⟨(R Z1142 u88 88),Z5007,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6088,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6975 u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4338 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,(R (R Z5294 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2238,(R (R Z6322 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3199,(R (R Z7305 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z541 91),Z4614,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5559 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2384 45),Z6498,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3491,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z958 u20 20) u27 27),Z4852,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5845,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2604 113),Z6751,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4078,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1191,Z5040,Z1191,Z1191⟩,⟨Z2146,Z6142,Z2146,Z2146⟩,⟨(R u60 Z2958 60),(R (R Z7073 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z380,(R Z4390 u103 103),Z380,Z380⟩,⟨(R u91 Z1408 91),Z5434,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2272,Z6378,Z2272,Z2272⟩,⟨Z3317,(R (R Z7409 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z569,Z4652,Z569,Z569⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5602,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6538 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3546,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1030 84),Z4924,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1946,Z5990,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z4114,Z270,Z270⟩,⟨(R u29 Z1260 29),Z5220,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2177,Z6194,Z2177,Z2177⟩,⟨Z2999,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z466 14),Z4446,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u84 Z1450 84),Z5475,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),(R Z6420 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4695 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1655 u80 80),Z5638,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),(R Z6572 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R (R Z7663 u88 88) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z4964,Z1095,Z1095⟩,⟨Z1989,Z6034,Z1989,Z1989⟩,⟨Z2780,(R (R Z6932 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z310,Z4227,Z310,Z310⟩,⟨Z1330,Z5261,Z1330,Z1330⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z7254,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z505,(R (R Z4537 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1492 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z6456 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,(R (R Z7446 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4747 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1735 u36 36),Z5732,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2524 49),(R Z6612 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R Z7808 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R Z4818 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1852 100),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2576 49),Z6680,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z178,Z4032,Z178,Z178⟩,⟨Z1146,Z5023,Z1146,Z1146⟩,⟨Z2107,Z6096,Z2107,Z2107⟩,⟨(R u49 Z2895 49),(R Z7001 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4350,Z354,Z354⟩,⟨(R u91 Z1388 91),Z5301,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2243,(R (R Z6334 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3209,Z7346,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z548 91),(R Z4623 u103 103),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1528 93),Z5566,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6506,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z968 84),(R Z4868 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z1905 109),(R (R Z5858 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6757,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R (R Z5047 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨Z2978,(R (R Z7077 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4405 u56 56) u120 120),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1412 91),Z5438,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u100 Z2279 100),Z6392,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3321,(R (R Z7414 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z579,(R (R Z4660 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5617 u103 103),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2473,Z6546,Z2473,Z2473⟩,⟨Z3564,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4931,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1968,Z6002,Z1968,Z1968⟩,⟨(R u113 Z2726 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z4200,Z286,Z286⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,Z6206,Z2184,Z2184⟩,⟨(R u60 Z3007 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z474,Z4452,Z474,Z474⟩,⟨(R u29 Z1468 29),(R Z5483 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6428,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4714 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z4973,Z1108,Z1108⟩,⟨Z1996,Z6046,Z1996,Z1996⟩,⟨(R Z2784 u120 120),(R (R Z6936 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z320,(R (R Z4240 u56 56) u120 120),Z320,Z320⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2214,(R (R Z6294 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z509,Z4545,Z509,Z509⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6464 u88 88) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3454,(R (R Z7450 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z772 u80 80),Z4773,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1750 100),Z5738,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2528 49),Z6632,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R (R Z5748 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6648,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z146,Z3994,Z146,Z146⟩,⟨Z1127,Z4982,Z1127,Z1127⟩,⟨Z2032,Z6064,Z2032,Z2032⟩,⟨(R u63 Z2804 63),(R (R Z6941 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z332,Z4316,Z332,Z332⟩,⟨Z1347,Z5283,Z1347,Z1347⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3158,(R (R Z7297 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z517,Z4599,Z517,Z517⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z6478 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7455 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4829,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u100 Z1860 100),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2587 49),Z6704,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4054,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1155,(R Z5030 u103 103),Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7017,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z363,Z4364,Z363,Z363⟩,⟨(R u91 Z1394 91),Z5422,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2252 60),Z6350,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3306,(R (R Z7402 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z556,(R Z4632 u103 103),Z556,Z556⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6522,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R Z4881 u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6768,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u14 Z255 14),Z4096,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1203,Z5211,Z1203,Z1203⟩,⟨Z2161,(R (R Z6174 u16 16) u80 80),Z2161,Z2161⟩,⟨Z2992,(R Z7114 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),Z4415,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1432 60),Z5457,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),Z6406,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R (R Z7421 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4679 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5627 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6556,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3596,(R Z7607 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4955,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1974 u104 104),Z6018,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2754,Z6809,Z2754,Z2754⟩⟩,⟨⟨Z296,Z4212,Z296,Z296⟩,⟨Z1311,(R Z5239 u103 103),Z1311,Z1311⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z483,(R Z4521 u103 103),Z483,Z483⟩,⟨(R u93 Z1485 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R Z7437 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4737,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5721 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R Z7745 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1789 u36 36),Z5797,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2553 113),Z6660,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4008,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1139,(R Z5004 u103 103),Z1139,Z1139⟩,⟨(R (R Z2051 u36 36) u56 56),Z6078,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6956,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z347,Z4328,Z347,Z347⟩,⟨Z1353,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨Z2235,(R (R Z6316 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3195,(R (R Z7301 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z533 u27 27),(R (R Z4605 u56 56) u120 120),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u29 Z1505 29),Z5553,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z6488 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,(R (R Z7459 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z4836,Z934,Z934⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5839 u56 56) u120 120),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2591 49),Z6729,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z4065,Z194,Z194⟩,⟨Z1169,Z5036,Z1169,Z1169⟩,⟨Z2140,Z6130,Z2140,Z2140⟩,⟨Z2946,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z372,Z4379,Z372,Z372⟩,⟨(R u91 Z1405 91),Z5426,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u60 Z2261 60),Z6366,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7406 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z565,(R Z4643 u103 103),Z565,Z565⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),(R Z6532 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,(R (R Z7479 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1024 84),(R (R Z4894 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1937,Z5980,Z1937,Z1937⟩,⟨(R u49 Z2687 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z263,(R (R Z4105 u56 56) u120 120),Z263,Z263⟩,⟨(R Z1222 u20 20),Z5216,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2170,(R Z6186 u88 88),Z2170,Z2170⟩,⟨(R Z2996 u124 124),Z7181,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨(R u91 (R u84 Z1444 84) 91),Z5462,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u45 Z2306 45),Z6414,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z605,Z4688,Z605,Z605⟩,⟨Z1645,Z5633,Z1645,Z1645⟩,⟨(R u49 Z2494 49),Z6564,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3616,(R (R Z7660 u88 88) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4960,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R Z6026 u64 64),Z1983,Z1983⟩,⟨Z2770,(R (R Z6902 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z300,(R Z4223 u103 103),Z300,Z300⟩,⟨Z1322,(R (R Z5243 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2199,Z6256,Z2199,Z2199⟩,⟨(R u60 Z3061 60),(R Z7235 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z499,Z4530,Z499,Z499⟩,⟨(R u93 Z1489 93),Z5497,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z6448 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3425,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4743 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1712,(R Z5727 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6602 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,(R Z7799 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4813,Z883,Z883⟩,⟨(R u100 Z1846 100),(R (R Z5807 u56 56) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2557 113),Z6668,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4020 u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1143 u88 88),(R (R Z5008 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6090,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6979 u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4340 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,Z5296,Z1357,Z1357⟩,⟨Z2239,(R (R Z6326 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3206,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z544 91),Z4615,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1509 29),(R Z5560 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6500,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3495,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),Z4854,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1871,(R (R Z5848 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2605 113),(R Z6752 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5042,Z1192,Z1192⟩,⟨Z2150,Z6146,Z2150,Z2150⟩,⟨(R u60 Z2959 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4392 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1409 91),(R Z5435 u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u100 Z2273 100),Z6382,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3318,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z573,Z4656,Z573,Z573⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6540 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3547,(R (R Z7484 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1031 84),Z4928,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1948,Z5994,Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z4115,Z276,Z276⟩,⟨(R Z1278 u27 27),Z5224,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2178,Z6196,Z2178,Z2178⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7191 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u14 Z470 14),Z4447,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1451,(R (R Z5477 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6422,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z4696 u56 56) u120 120),Z615,Z615⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5639 u56 56) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6576,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R (R Z7684 u64 64) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1098,Z4968,Z1098,Z1098⟩,⟨Z1990,Z6038,Z1990,Z1990⟩,⟨(R Z2781 u120 120),(R (R Z6933 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z315,Z4231,Z315,Z315⟩,⟨Z1333,Z5262,Z1333,Z1333⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,⟨(R u60 Z3068 60),Z7262,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4538 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5513 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6458 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3437,(R (R Z7447 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z767,Z4749,Z767,Z767⟩,⟨(R Z1736 u36 36),Z5733,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2525 49),(R Z6614 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3684,(R Z7829 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4819,Z908,Z908⟩,⟨(R u100 Z1853 100),(R Z5821 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2577 49),Z6690,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4034 u56 56) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1147 u88 88),Z5024,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6098 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2907 49),(R Z7009 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z356,Z4352,Z356,Z356⟩,⟨(R u91 Z1389 91),(R (R Z5303 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u60 Z2245 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7376 u64 64) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4624 u103 103),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1530 93),Z5567,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6508,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R (R Z7469 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 (R u84 Z970 84) 91),(R (R Z4872 u56 56) u120 120),(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨(R u109 Z1906 109),(R (R Z5864 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6762,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4091 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z5049,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,Z6158,Z2157,Z2157⟩,⟨Z2979,(R (R Z7078 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4406 u56 56) u120 120),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R (R Z5439 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2281,Z6394,Z2281,Z2281⟩,⟨Z3323,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z580,Z4666,Z580,Z580⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u104 104),Z6548,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3566,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4932,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨Z2731,(R (R Z6788 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z289,Z4202,Z289,Z289⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5230,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2185,Z6212,Z2185,Z2185⟩,⟨(R u63 Z3016 63),(R (R Z7195 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z475,(R (R Z4453 u56 56) u120 120),Z475,Z475⟩,⟨(R u29 Z1473 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4715 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5648 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R Z7741 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z4974,Z1111,Z1111⟩,⟨Z1999,Z6050,Z1999,Z1999⟩,⟨Z2785,(R (R Z6937 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z323,Z4246,Z323,Z323⟩,⟨Z1342,(R Z5277 u103 103),Z1342,Z1342⟩,⟨Z2219,(R (R Z6298 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4546,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R Z6468 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,(R (R Z7451 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z773 u80 80),Z4775,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1751 100),(R (R Z5739 u56 56) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2529 49),Z6636,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4800,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1783,(R Z5789 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2550 113),Z6654,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3996,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1128,(R (R Z4987 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2034,Z6066,Z2034,Z2034⟩,⟨(R u63 Z2805 63),(R (R Z6943 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z334,Z4318,Z334,Z334⟩,⟨Z1348,(R Z5285 u103 103),Z1348,Z1348⟩,⟨Z2231,(R (R Z6310 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4600,Z519,Z519⟩,⟨(R u29 Z1502 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z6480 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,(R (R Z7456 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),(R Z4830 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u100 Z1864 100),(R Z5830 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2588 49),(R Z6708 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4055,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1158,(R Z5031 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2128 109),Z6118,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z7021 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,Z4370,Z365,Z365⟩,⟨(R u91 Z1395 91),(R Z5423 u103 103),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2254 60),(R Z6354 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4633 u56 56) u103 103) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1555 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6524,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,(R (R Z7474 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R (R Z4885 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R (R Z5970 u16 16) u80 80),Z1928,Z1928⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6770,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨(R u14 Z256 14),Z4099,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1204,Z5213,Z1204,Z1204⟩,⟨Z2162,(R (R Z6176 u16 16) u80 80),Z2162,Z2162⟩,⟨(R Z2993 u124 124),(R (R Z7173 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4416,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1440 91),Z5458,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2298 45),Z6408,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z593,(R (R Z4680 u56 56) u120 120),Z593,Z593⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5628 u56 56) u103 103) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6558,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3613,(R Z7610 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z4957,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨(R Z2757 u56 56),(R Z6822 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4219,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,Z5240,Z1315,Z1315⟩,⟨Z2192,Z6238,Z2192,Z2192⟩,⟨(R u60 Z3055 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z488,(R Z4523 u103 103),Z488,Z488⟩,⟨(R u93 Z1486 93),Z5492,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6442,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R (R Z7439 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4738,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5723,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6594,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3651,(R (R Z7747 u64 64) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4806,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1799 100),(R (R Z5798 u56 56) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2554 113),Z6662,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4016,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨(R Z2052 u36 36),Z6082,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6963 u104 104),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),Z4334,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,(R Z5290 u103 103),Z1354,Z1354⟩,⟨Z2236,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2236,Z2236⟩,⟨Z3197,(R (R Z7302 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4607 u56 56) u120 120),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5554,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,Z6494,Z2382,Z2382⟩,⟨Z3488,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z936,Z4850,Z936,Z936⟩,⟨(R u100 Z1868 100),Z5841,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2602 113),Z6748,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z5037,Z1172,Z1172⟩,⟨Z2144,Z6134,Z2144,Z2144⟩,⟨(R u60 Z2947 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4380,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1406 91),(R (R Z5427 u56 56) u120 120),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2269,Z6368,Z2269,Z2269⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7407 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z567,(R Z4644 u103 103),Z567,Z567⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5600 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2457 u16 16),Z6534,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3542,(R (R Z7480 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1025 84),(R (R Z4899 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1940,(R Z5982 u88 88),Z1940,Z1940⟩,⟨(R u49 Z2693 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4106 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5217,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2175,(R Z6188 u88 88),Z2175,Z2175⟩,⟨Z2997,(R (R Z7188 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z460 14),(R Z4439 u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u91 Z1445 91),(R Z5473 u103 103),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6416,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3351,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4693 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5634 u56 56) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),(R Z6566 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,(R (R Z7661 u88 88) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z4961,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,(R Z6028 u64 64),Z1984,Z1984⟩,⟨Z2778,Z6907,Z2778,Z2778⟩⟩,⟨⟨Z308,(R Z4224 u103 103),Z308,Z308⟩,⟨Z1323,Z5259,Z1323,Z1323⟩,⟨Z2204,Z6258,Z2204,Z2204⟩,⟨(R u60 Z3062 60),Z7241,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z500,Z4534,Z500,Z500⟩,⟨(R u93 Z1490 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z6452 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R (R Z7444 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4744,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1733 u36 36),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2521 113),(R Z6604 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R Z7803 u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z4815,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1847 100),(R (R Z5812 u56 56) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2558 113),Z6674,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4023,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1144 u88 88),Z5010,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R (R Z2839 u103 103) u127 127),Z6987,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4342,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2240,(R (R Z6328 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3207,Z7323,Z3207,Z3207⟩⟩,⟨⟨Z545,Z4616,Z545,Z545⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5561 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6502 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z4855 u56 56) u120 120),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u45 Z1873 45),(R (R Z5853 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),Z6753,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4080,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z5043 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨(R u60 Z2962 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4399,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1410 91),Z5436,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2275,Z6386,Z2275,Z2275⟩,⟨Z3319,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z574,(R (R Z4658 u56 56) u120 120),Z574,Z574⟩,⟨(R u93 Z1582 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6542,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3550,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1035 84),(R Z4929 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4116,Z277,Z277⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5226,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7192 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u14 Z471 14),Z4448,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u84 Z1453 84),(R Z5481 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2316 109),Z6424,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z616 u80 80),Z4702,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5641,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6578,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R (R Z7686 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,Z4970,Z1105,Z1105⟩,⟨Z1993,(R (R Z6042 u16 16) u80 80),Z1993,Z1993⟩,⟨(R Z2782 u120 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z317,Z4236,Z317,Z317⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2211,Z6278,Z2211,Z2211⟩,⟨(R u60 Z3072 60),(R Z7269 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4539 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1494 93),Z5514,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z6460 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7448 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z768,Z4769,Z768,Z768⟩,⟨Z1737,(R (R Z5734 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z6618 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3688,(R Z7847 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),(R (R Z4822 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u100 Z1854 100),(R Z5823 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4036 u56 56) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1148,(R (R Z5025 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6102,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z7010 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z357,(R (R Z4354 u56 56) u120 120),Z357,Z357⟩,⟨(R u91 Z1390 91),Z5305,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2246,(R (R Z6342 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R Z4625 u103 103),Z551,Z551⟩,⟨(R u93 Z1531 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6512,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3505,(R (R Z7470 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R u84 Z971 84) 91),Z4874,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u109 Z1917 109),Z5954,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R Z4092 u103 103),Z244,Z244⟩,⟨(R Z1198 u88 88),(R (R Z5052 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,Z6162,Z2158,Z2158⟩,⟨Z2989,(R (R Z7080 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4407 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,Z5441,Z1425,Z1425⟩,⟨(R u100 Z2283 100),(R Z6398 u64 64),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3325,(R (R Z7416 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z581,Z4668,Z581,Z581⟩,⟨Z1606,(R (R Z5621 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u104 104),Z6550,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3589,(R Z7509 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4933 u56 56) u120 120),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1971 u104 104),Z6008,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,(R (R Z6789 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4203,Z292,Z292⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5231 u56 56) u120 120),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2186,Z6218,Z2186,Z2186⟩,⟨(R u91 Z3041 91),(R (R Z7196 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4454 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),(R Z5486 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R (R Z7434 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4716 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,(R Z7742 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z4975 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2001,(R Z6054 u88 88),Z2001,Z2001⟩,⟨(R Z2786 u120 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z328,Z4247,Z328,Z328⟩,⟨Z1344,Z5278,Z1344,Z1344⟩,⟨Z2223,(R (R Z6300 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7294 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4548,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1498 93),Z5533,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6470 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3456,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z774 u80 80),(R Z4776 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1753 100),Z5741,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34321 ok34321)
