import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s39080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 118760409858116) (lf 57349)) (node (lf 1286299) (lf 117660831105108) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 810734799445983262) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 1044920335231418382) (lf 876647) (lf 876647))) (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 783718705347707014) (lf 7379481334988652527632) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 7896107275837910876200) (lf 5973286983) (lf 5973286983)) (node (lf 7047028777) (lf 891820488761327684) (lf 7047028777) (lf 7047028777))) (node (node (lf 774704907479523460) (lf 900827138327379996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510157841) (lf 123156980039726) (lf 6510157841) (lf 6510157841)) (node (lf 140753663541480) (lf 1153030365385375752) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339658901) (lf 95668450983982) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 7084333436405832597532) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288921) (lf 7896107289032050409536) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3391821) (lf 130856380121176) (lf 1335435)) (node (lf 1302559) (lf 684626313834856464) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8855301933377975222302) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 10403102742) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111943) (lf 878294295977984016) (lf 1153029269094957112) (lf 110512261111943)) (node (lf 3825541157) (lf 117657408552976) (lf 3825541157) (lf 3825541157)) (node (lf 119310502125765) (lf 783720898263105580) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960491) (lf 1071975468972752984) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745239183) (lf 864780749256523806) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 864774696439644184) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 963865983540953134) (lf 64327403610133) (lf 64327403610133)) (node (lf 974963) (lf 118756651761676) (lf 974963) (lf 974963))) (node (node (lf 10256777027746147745798) (lf 12886237248) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35737953542169) (lf 10469670940) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1008916274136907848) (lf 680011) (lf 680011)) (node (lf 3162391) (lf 127553416003606) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 17181868148) (lf 9463472261)) (node (lf 1351843) (lf 6346391609265000529936) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 7084324435803647606824) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 14496784472) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399556) (lf 1080953530431176720) (lf 8707908145663846449220) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 963849490866536464) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 11543412780) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 108860778528776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957193) (lf 774711505823563816) (lf 1140957193) (lf 1140957193)) (node (lf 4362444841) (lf 1080947480969510936) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748119) (lf 8855301945472603127860) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 91268994875406) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301653) (lf 16107462768) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716906541208) (lf 1008892084881096732) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321693) (lf 882790748243132424) (lf 6510321693) (lf 6510321693)) (node (lf 3440927) (lf 9076770944255903072278) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 7969876235535350530084) (lf 1543626759)) (node (lf 125905424130181) (lf 7895963147455695224848) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736542807803314182) (lf 810740297540993064) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 140748495478820) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932933) (lf 83568521404440) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772016811) (lf 7895918115857467949080) (lf 15772016811) (lf 15772016811)) (node (lf 14966907023) (lf 1080958476085723180) (lf 14966907023) (lf 14966907023)) (node (lf 7584211053) (lf 8560036922513145774088) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 16308920467) (lf 92369446043676) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 13422395464) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 1153012773601722382) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 101715094462601) (lf 963880284506996808) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 7379472335485979164702) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 891797947766325260) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 107763280150566) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 134153572876356) (lf 155659)) (node (lf 1286173) (lf 131948912214083) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 105563719991326) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1107970730014720014) (lf 1925349) (lf 1925349))) (node (node (lf 40134926016521) (lf 3359103) (lf 8560181054193896308774) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 8264925050528321617936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 963862685006004264) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 1071964473856475204) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961376916589078724614) (lf 963859940924637212) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062944631225090188) (lf 8855220865286147522584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271052548505616) (lf 864786791604420654) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16443662547) (lf 8707908112678497615880) (lf 16443662547) (lf 16443662547))) (node (node (lf 702645114753925252) (lf 1080959575597105187) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973625493) (lf 8264925057125391384604) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 963875879145537600) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 6198808649475800924176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 8855337962174994251806) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 882790749182656534) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325701) (lf 878297594512916496) (lf 1153040264211398712) (lf 92919001325701)) (node (lf 57728185999397) (lf 864770298393133072) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125705) (lf 8855220876281263800364) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 1071986464089030764) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 8855301930079440338968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 105565196386356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577872102) (lf 135249326424076) (lf 16577872102) (lf 16577872102))) (node (node (lf 118208171548823) (lf 13422362691) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 864776895462899740) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 8855446071655795523656) (lf 1810635) (lf 1810635)) (node (lf 3408153) (lf 6125057705276382412822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 8264916056523206393896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 16510050422) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 878288798956634136) (lf 1153040265150922822) (lf 11476770955)) (node (lf 828755251310133384) (lf 6641530511643681980440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663115) (lf 864785691555921964) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 13087604776) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583834157) (lf 6420178592157042720796) (lf 7583834157) (lf 7583834157)) (node (lf 119311441649815) (lf 98961684267060) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 127552879132686) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846103) (lf 105564055633984) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 6420223629252828135454) (lf 516123) (lf 516123)) (node (lf 1843421) (lf 1062934733338279944) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 1153029267752779812) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 6641602564839673528336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 109962437656616) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 972868789379727398) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 1080953530968047640) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (node (lf 122059348295822) (lf 8855446056262632734764) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584194665) (lf 7969822176946659196936) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004465171) (lf 900827139401121836) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 7895963154052764991516) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348761) (lf 131954818023496) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952545) (lf 8560172033800502018062) (lf 17248952545) (lf 17248952545))) (node (node (lf 119307280490633) (lf 5637767235) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1071941932861472780) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 135251071254566) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 127556637229126) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 6198790635077291409424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 117658348077086) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 747682760227078164) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 1153049059096592422) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 7379508356586416799760) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 1008898681950863400) (lf 4899512329) (lf 4899512329)) (node (lf 132506789159081) (lf 972886381565771846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365067) (lf 1080949679992627228) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 900815588086579246) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 81373255860236) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 810733705035423876) (lf 12080930868) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 6936804533563976614036) (lf 7379508363183486566428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687640) (lf 1008911876090396736) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 17181769832) (lf 2483101701)) (node (lf 999886538786652302) (lf 85771570872336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 963857187447930910) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1071941933532561430) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 900809545336029200) (lf 8707755023276515573828) (lf 110511187435657)) (node (lf 7046766601) (lf 900799095412162576) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 810742496027377708) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 140753998405750) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6420178585566483398790) (lf 107212987596830) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485265) (lf 8265042148516679974936) (lf 3154485265) (lf 3154485265)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 8707691942095406694412) (lf 7986913385) (lf 7986913385))) (node (node (lf 711652314142883974) (lf 1597524) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825541145) (lf 8855301932278463594524) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 1008923970718318676) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 7969732112650693017622) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 7231952429390097743908) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 8855148803294062952464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125357748953282) (lf 7379481348182792060968) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449944167) (lf 882795697320525860) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 8707908156658962727000) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 702645110390882328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167947789) (lf 8855301941074556616748) (lf 5167947789) (lf 5167947789)) (node (lf 16175194347) (lf 7231862342004387381256) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731948684) (lf 92369916166184) (lf 9731948684) (lf 9731948684)) (node (lf 7583637521) (lf 7379409283991684235292) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061571270) (lf 1080962874132299828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248919773) (lf 17181032462) (lf 17248919773) (lf 17248919773))) (node (node (lf 10330573011789929414664) (lf 963877535526600768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548467) (lf 756691603917439006) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 698136016963354636) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 118758262374436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 9002902910864219226148) (lf 11208302727)) (node (lf 1368103) (lf 774698305845559312) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 131952670539816) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 1098969578946330662) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 783715955829489692) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020201997) (lf 6420241640352802766872) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770662473870) (lf 7896017207143898185774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 7969876220142187741192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801155093) (lf 1080958479508570156) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 94568469331996) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 16107044940) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303352131776) (lf 82473304375316) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972861642219094152) (lf 123156241842252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 7379481342685233922078) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474265) (lf 698140415144149006) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 118759604551736) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 135253218738246) (lf 1204359)) (node (lf 990878240020267148) (lf 83572547584016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 864777994974527518) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 972862741596012564) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454791) (lf 734172510832263184) (lf 8560172056890246201400) (lf 92918464454791)) (node (lf 7046766631) (lf 105562780467216) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 6641611587432091074604) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 1098987171132375110) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387271) (lf 878297595452440606) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 117657945423896) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089988771729391762) (lf 8855337970971087274030) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662517) (lf 91268860657676) (lf 16443662517) (lf 16443662517))) (node (node (lf 17044108140551) (lf 1008905279020490804) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 8855247889082935050268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 8855446067257749012544) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 90170020102166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 17181802604) (lf 4630618117)) (node (lf 303139) (lf 702640712344371216) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8855401012569777553438) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 11141341222) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 89619862028304) (lf 8560262135479863541828) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 8855337954478412857360) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 8855247897879028072492) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177963) (lf 90169080578056) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973581) (lf 1008893184392585246) (lf 1140973581) (lf 1140973581)) (node (lf 7583686697) (lf 1008889885857775640) (lf 7583686697) (lf 7583686697)) (node (lf 65426780905495) (lf 864790089602433076) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 8707908114877520871436) (lf 7986683961) (lf 7986683961))) (node (node (lf 963857191877664902) (lf 15033720928) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106115288604825) (lf 963856087936237596) (lf 106115288604825) (lf 106115288604825)) (node (lf 999920077649821850) (lf 10402988040) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3490077) (lf 8560117995003019984918) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 8707691955289546227748) (lf 1006706695)) (node (lf 95119098552453) (lf 7084306408210998558736) (lf 95119098552453) (lf 95119098552453)) (node (lf 125357547602052) (lf 8855220874082240544808) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927751) (lf 1062939682415673380) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 900803493190197272) (lf 8781713156148537688168) (lf 24740957921293)) (node (lf 11745468587) (lf 7084261376612771282968) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 8855337969871575646252) (lf 16040681671) (lf 16040681671)) (node (lf 16040911023) (lf 1153011673687425032) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 878297596391964716) (lf 3422740499) (lf 3422740499)) (node (lf 11216124835161132302352) (lf 8264852999531353325596) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9076798002144061472918) (lf 12885590080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753864851644) (lf 7305649321597894688782) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10330573028832560971784) (lf 109964249628744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 738675560435449868) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 134151425392676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 1153040262869221412) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 8855211853688846254096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 7896071247040891846696) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 972878684984377400) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 10469531676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90673421238057828838834188) (lf 7895981166252251250712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7584096333) (lf 109962840309806) (lf 7584096333) (lf 7584096333)) (node (lf 1153054011731837160) (lf 7969885227341442498568) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321931657363) (lf 11678277678) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 774704903452196892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972287513) (lf 131955757547606) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850651272) (lf 131954482479180) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581245) (lf 8855220868584682405918) (lf 1581245) (lf 1581245)) (node (lf 140752589668568) (lf 828747553117241358) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506491) (lf 134152767569976) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 127556503011396) (lf 90117)) (node (lf 1302683) (lf 123156241842260) (lf 1302683) (lf 1302683)) (node (lf 1548461) (lf 810734799982854174) (lf 1548461) (lf 1548461)) (node (lf 843811) (lf 1062934733740933134) (lf 843811) (lf 843811))) (node (node (lf 1122313) (lf 3187075) (lf 8560118003799113007142) (lf 1122313)) (node (lf 1035923583082487970) (lf 783705505100316688) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7047028807) (lf 8265042157312772997160) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 972885282054144068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 107212853313564) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 783709903146827800) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583899665) (lf 131953073193006) (lf 7583899665) (lf 7583899665)) (node (lf 140753663525096) (lf 8560262102494514708488) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99516071190661) (lf 107214061273134) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 7379481341585722294300) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 8265042170506912530496) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 134150351650836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3457357) (lf 134154915053656) (lf 1597579)) (node (lf 34636696838159) (lf 7895891089861657165840) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115624304824) (lf 900806791993557022) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 738675561106538518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 774708755769425936) (lf 8707755016679445807160) (lf 84122371432581)) (node (lf 2751766537) (lf 123154966773776) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147973) (lf 783720898799976492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 140751985139800) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 878307491057238046) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 864774696976515096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1008901980485746734) (lf 64327135043605) (lf 64327135043605)) (node (lf 974951) (lf 127552744914956) (lf 974951) (lf 974951))) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 12765570287955020955674) (lf 1080973869248577608) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211543) (lf 129752439291926) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 17181884534) (lf 10000343173)) (node (lf 1368227) (lf 6420178585559972954128) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 7379472340983537303592) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 15570526312) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 9003056050843736145988) (lf 1138699)) (node (lf 128105521160357) (lf 1008885487811330064) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181279307) (lf 117659287601196) (lf 7181279307) (lf 7181279307)) (node (lf 16175177901) (lf 118756383326216) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 878296496611885096) (lf 1140957193) (lf 1140957193)) (node (lf 3020234769) (lf 8265105198911463276568) (lf 3020234769) (lf 3020234769)) (node (lf 122610110881991) (lf 900818886621462580) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825560) (lf 101164599672846) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945346069) (lf 16107724912) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532782744) (lf 1080949679992766492) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820749) (lf 891797947497889800) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 8707908120375079010326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 8560172045895129923620) (lf 2617368583)) (node (lf 99517413499013) (lf 8264898028930557345808) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 8264952085320225423400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 828753601303609382) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 107212584943640) (lf 42334217805837) (lf 42334217805837)) (node (lf 15771984011) (lf 8855148807692109463576) (lf 15771984011) (lf 15771984011)) (node (lf 16040648847) (lf 963864884029325356) (lf 16040648847) (lf 16040648847)) (node (lf 7584211049) (lf 8707610875103090622472) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 1089970077883973778) (lf 7379454319987958022172) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 48934106603545) (lf 13422461000) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640521278) (lf 8707691943194918322190) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119307280507017) (lf 1080973869248479299) (lf 119307280507017) (lf 119307280507017)) (node (lf 855787295240175770) (lf 774706002426953758) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827031) (lf 972862741059141644) (lf 1827031) (lf 1827031)) (node (lf 3457325) (lf 118758396592166) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 135253084520516) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 1008923970718318659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 109961766567966) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 698140415546802196) (lf 1990885) (lf 1990885))) (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 8560262118987189125158) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 8855220860888101011472) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1008898681950797864) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1098986071620747332) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448974183116652550) (lf 1008895937198424092) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1062952877763674252) (lf 98966247473176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890682896) (lf 7896071250339426730030) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16443662515) (lf 9076842994153359736840) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733705035423890) (lf 1080959579020197934) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025317) (lf 8855220867485170778140) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441666201) (lf 1008911876090331200) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3375445) (lf 130857453863016) (lf 1089541)) (node (lf 10551960982613777399822) (lf 6346382602065745772560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922744) (lf 86867056361502) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 891797948437413910) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 10939924496) (lf 8707908139066776682552) (lf 110511187370117)) (node (lf 57727112224777) (lf 864770298930003984) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1099009161364930670) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 107212987531294) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664227982) (lf 900803493458673688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 109963242962996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577872086) (lf 17181016076) (lf 16577872086) (lf 16577872086))) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 864776895999770652) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 117653516222540) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 6789140491931134230550) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 8855211866882985787432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 2097307) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 756694357796782104) (lf 8707908146763358076998) (lf 13624254603)) (node (lf 1044936279962468516) (lf 85772107743256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167996997) (lf 864785692092792876) (lf 5167996997) (lf 5167996997)) (node (lf 7584210991) (lf 17180983304) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724123619464) (lf 864783498371137576) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583670289) (lf 6641539521041959993372) (lf 7583670289) (lf 7583670289)) (node (lf 135804250415255) (lf 1080962874132234292) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985325) (lf 130851414065166) (lf 17248985325) (lf 17248985325))) (node (node (lf 31337759285257) (lf 107215269232704) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 92369580261406) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 1071941932593037320) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 101166076067876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 7969885242734605287460) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 94567664025616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 11274911784) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1044926383417786406) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 1080947480969371672) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251149) (lf 7084306412609045069848) (lf 3020251149) (lf 3020251149)) (node (lf 130855441318030) (lf 98967723868206) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584194665) (lf 8560117987306438590472) (lf 7584194665) (lf 7584194665))) (node (node (lf 46731190509587) (lf 94568939356204) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 8264898035527627112476) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 688204) (lf 5973401673) (lf 5973401673)) (node (lf 17248952513) (lf 8560181040999756775438) (lf 17248952513) (lf 17248952513))) (node (node (lf 119309428007061) (lf 13086916684) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575901) (lf 8855211861385427648542) (lf 4362575901) (lf 4362575901)) (node (lf 6510338137) (lf 1098963530625744908) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 17181229094) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 129755660517446) (lf 1335429)) (node (lf 103914386137229) (lf 6346364587667236257808) (lf 103914386137229) (lf 103914386137229)) (node (lf 516127) (lf 123155906297886) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 828747553519894548) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209030) (lf 3539327) (lf 1153052357631524902) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 810727102864588816) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1080956277062533160) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 1044943975603830854) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 1080971123422527516) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154436111) (lf 105563317338136) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 900815588623450158) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 82472767504396) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 810733699934355484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 1080969471202066496) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 8560262109091584475156) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 130857722298476) (lf 4630585349)) (node (lf 999903581552459926) (lf 7084252365015470014480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 1008893184392724510) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1098963531296833558) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261177481) (lf 900827137522073616) (lf 9002902928456405270596) (lf 110512261177481)) (node (lf 57728185999369) (lf 900799095949033488) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 810742496564248620) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429734148749317144652) (lf 76974940848136) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1187857) (lf 963859941058854942) (lf 1187857) (lf 1187857)) (node (lf 7583686701) (lf 8855337958876459368472) (lf 7583686701) (lf 7583686701)) (node (lf 65426915254343) (lf 123157382692916) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913337) (lf 7305793435686459179020) (lf 7986913337) (lf 7986913337))) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703145) (lf 900805692481929244) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 1080981565829988436) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 8560027923010472411158) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 7305739405685070168100) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 6346436645261274316816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 109964384813188) (lf 783718699239850024) (lf 109964384813188) (lf 109964384813188)) (node (lf 7986815079) (lf 891802896575283236) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 10201096216) (lf 1153049062452035672) (lf 1155085)) (node (lf 1044936279962452104) (lf 8855139800492854706200) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7315496973) (lf 900814488574951468) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 7969732104954111623176) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731948680) (lf 963877533915988008) (lf 9731948680) (lf 9731948680)) (node (lf 7583834129) (lf 711654508132024348) (lf 7583834129) (lf 7583834129)) (node (lf 8191327264458147414166) (lf 8855401024664405458996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248919741) (lf 6125057700878335901710) (lf 17248919741) (lf 17248919741))) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 7895963155152276619294) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 698139315498287116) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 127554355527716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 9076689887159191650340) (lf 13355786375)) (node (lf 10846892702916925472774) (lf 774698306382430224) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503777927) (lf 7379562412976084877352) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1107976778201088038) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 878297595318222876) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315234853) (lf 6641602569237720039448) (lf 7315234853) (lf 7315234853)) (node (lf 6510190665) (lf 8264952088618760306734) (lf 6510190665) (lf 6510190665)) (node (lf 141303419363565) (lf 8707745983091911983112) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46731190509573) (lf 1080958476085649452) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864341) (lf 7084324429206577840156) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 15033172052) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 123151745384515) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 783713201681711134) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 10403037198) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 127555697705016) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 17181491270) (lf 1335431)) (node (lf 990895282651873428) (lf 7084234350616960499728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105565935485086) (lf 864777995511398430) (lf 105565935485086) (lf 105565935485086)) (node (lf 1925315) (lf 1044920335634071572) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 878287698908119056) (lf 8707746009480191049784) (lf 110510650499207)) (node (lf 31338833174537) (lf 109960827043856) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973286921) (lf 95669054717996) (lf 5973286921) (lf 5973286921)) (node (lf 1080992019110232232) (lf 1107994370387132486) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956871) (lf 10940039198) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 123155503644696) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 95663149383726) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 101164465455116) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836387863) (lf 1080962874132037667) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 105563585773596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 109956800544840) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 101165136543766) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 135255903092846) (lf 2483200005)) (node (lf 319523) (lf 8264843985735028801552) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 6420241649148895789096) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 12349300792) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 107212048072720) (lf 8707836088069808390212) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 79170474967056) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 105564659515436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 91268592222216) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973577) (lf 1080953531370700830) (lf 1140973577) (lf 1140973577)) (node (lf 4362461201) (lf 1080947480969445400) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151174) (lf 864790090139303988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597337) (lf 6051198666989325418510) (lf 7852597337) (lf 7852597337))) (node (node (lf 963857191810515078) (lf 15033172035) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864792845361676440) (lf 1008892084881031196) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 738675560167014408) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 7305793441184017317910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 9076626836764408348708) (lf 1543577607)) (node (lf 125905692598437) (lf 7379454313390888255504) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 98967321215016) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1071946881670430756) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 900827138058944536) (lf 1153051262549065832) (lf 42333143965709)) (node (lf 11611234443) (lf 7379409281792660979736) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 94563637755948) (lf 13624729743) (lf 13624729743)) (node (lf 1080995317913796782) (lf 6789149491433807593480) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 810742495423397932) (lf 10134659219) (lf 10134659219)) (node (lf 11289920812058490978322) (lf 8855148809891132719132) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798001593970114710) (lf 117660629778496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864720572) (lf 7969732108252646506510) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 84122774184073) (lf 109962102210632) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 747682759690207244) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 135250937036836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 8781695104366632828964) (lf 11208417415)) (node (lf 96218610196615) (lf 6641611572038928285712) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 8265006128515753967656) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161895) (lf 1044936279022436408) (lf 7584161895) (lf 7584161895))) (node (node (lf 774698310208405636) (lf 13087506460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 6641611576436974796824) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510190609) (lf 11677564974) (lf 6510190609) (lf 6510190609)) (node (lf 1153054011731837160) (lf 8560181037701221892104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516071190675) (lf 864786796906020910) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 7895981168451274506268) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385241) (lf 131956428636256) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 108861583835156) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 117653516222499) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 98966650126366) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652184) (lf 882790748645785614) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522875) (lf 135252279214136) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 129755526299716) (lf 90119)) (node (lf 1269907) (lf 123151745450051) (lf 1269907) (lf 1269907)) (node (lf 1548445) (lf 7896017198347805163550) (lf 1548445) (lf 1548445)) (node (lf 106994141370981130044981282) (lf 1071941932995690510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 22541666230281) (lf 3219847) (lf 1153022670817132582) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 783705505637187600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528713) (lf 8855337967672552390696) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 1044942876092203076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603766799) (lf 89620667334684) (lf 25840603766799) (lf 25840603766799)) (node (lf 846771849111306380) (lf 783709903683698712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7584096273) (lf 7379562416274619760686) (lf 7584096273) (lf 7584096273)) (node (lf 1990771) (lf 8707836055084459556872) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 963877534318641198) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 783712102170083356) (lf 103916265447589) (lf 103916265447589)) (node (lf 103971162662587912732344344) (lf 8855337980866691924032) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3514795) (lf 135249863294996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3178833) (lf 135254426697816) (lf 1335443)) (node (lf 52228882882575) (lf 8855121781696298680336) (lf 52228882882575) (lf 52228882882575)) (node (lf 1153027620231151800) (lf 900806792530427934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 747682760361295894) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 878296495001272336) (lf 8560262128882793775160) (lf 92918464454789)) (node (lf 7046766629) (lf 131951059927056) (lf 7046766629) (lf 7046766629)) (node (lf 110514274869385) (lf 7895990184446622285868) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480971) (lf 900806791724818462) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664260774) (lf 7896071238244798824472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 1080959575597416494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974935) (lf 129751768203276) (lf 974935) (lf 974935))) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638497305) (lf 123155772080156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 8265105225299742343240) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 135249997512726) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 6789149506826970382372) (lf 11074084997)) (node (lf 1400995) (lf 6641539514444890226704) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 774711499985092648) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 15838961772) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 734172511369134104) (lf 9076843027138708570180) (lf 1006739467)) (node (lf 128104447385737) (lf 1080943082922999824) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 123156845821996) (lf 5167996939) (lf 5167996939)) (node (lf 15906676909) (lf 127552476479496) (lf 15906676909) (lf 15906676909))) (node (node (lf 139277) (lf 783718705078321192) (lf 139277) (lf 139277)) (node (lf 7583670313) (lf 8855401009271242670104) (lf 7583670313) (lf 7583670313)) (node (lf 135804653084887) (lf 900818887158333492) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862694456) (lf 107761669537806) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301641) (lf 900825489529700416) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845361676440) (lf 8855401011470265925660) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820701) (lf 972862740790706184) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 1153049058022850582) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 8707745998485074772004) (lf 4764852231)) (node (lf 125906229502117) (lf 8855193839290336739344) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8855247895680004816936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 882796796832153638) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 963877532842246168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 6346436649659320827928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845455) (lf 1080958476085788716) (lf 16040845455) (lf 16040845455)) (node (lf 7584211049) (lf 1153012773199069192) (lf 7584211049) (lf 7584211049))) (node (node (lf 7748434236364146507923) (lf 900814494413422636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 756690504405811228) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 117661166649416) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014103650366) (lf 1153022669206519822) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119309428007063) (lf 1080973874818842696) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 774706002963824670) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1044920335097200652) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 127554489745446) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 17181474884) (lf 1106053)) (node (lf 10478164998020038606868) (lf 1080981571400237142) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532543) (lf 10603823134) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 10403086356) (lf 1876163) (lf 1876163))) (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 1153040263003439142) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 98965710602256) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1080956277062467624) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388457) (lf 1107993270875504708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448981879765196810) (lf 1008892084880957468) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473472743178256) (lf 8265006131814288850990) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16577880243) (lf 1153049057083326472) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 1080959575597277230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 98966515908636) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622395033) (lf 1080969471202000960) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3391829) (lf 134155988795496) (lf 872488965)) (node (lf 105014031999119) (lf 6420169578360718196752) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 963857187447865374) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258149) (lf 972862741730230294) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 864780748316999696) (lf 8781713129760258621496) (lf 110512261111941)) (node (lf 3825541129) (lf 8265006115321614434320) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906181) (lf 7084360466799689891884) (lf 128107668906181) (lf 128107668906181)) (node (lf 1071986469458493610) (lf 1108016360619688046) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11745222791) (lf 89620801552414) (lf 11745222791) (lf 11745222791)) (node (lf 3154485289) (lf 900803493995544600) (lf 3154485289) (lf 3154485289)) (node (lf 102762974726246480931749908) (lf 12080218164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928259798) (lf 7231862344203410636812) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532435) (lf 622659) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543145) (lf 7896071240443822080028) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 123151745450060) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 7231862349700968775702) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 711647911062257680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 95668786282536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 747687708499165220) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 9003056051943247773766) (lf 11476787339)) (node (lf 1044928033423917192) (lf 7379400274593406222360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6241755205) (lf 7896071249239915102252) (lf 6241755205) (lf 6241755205)) (node (lf 7449927727) (lf 6125057697579801018376) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724123619464) (lf 900827139132686376) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362412049) (lf 86871887822876) (lf 4362412049) (lf 4362412049)) (node (lf 118211661586583) (lf 963869282075836468) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985309) (lf 134149948997646) (lf 17248985309) (lf 17248985309))) (node (node (lf 48929945329673) (lf 105564055699520) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455200006170) (lf 7084306415907579953182) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810589) (lf 1098963530357309448) (lf 1810589) (lf 1810589)) (node (lf 3260709) (lf 107763145932836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 7084324422609508073488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 117659019165736) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1062940781927301158) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 1080971123154092056) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315234859) (lf 7379454317788934766616) (lf 7315234859) (lf 7315234859)) (node (lf 130856783528078) (lf 7084360467899201519662) (lf 130856783528078) (lf 130856783528078)) (node (lf 925805) (lf 1153022668803866632) (lf 925805) (lf 925805))) (node (node (lf 29139004497941) (lf 107213927055404) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 6420241642551826022428) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106505241) (lf 14362001484) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248821441) (lf 1153040261392826382) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007049) (lf 117653516156963) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 95668115193886) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1107970729880502284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195187) (lf 107764488110136) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 130855172161606) (lf 1597573)) (node (lf 121506572181645) (lf 6420151563962208682000) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 131951999451166) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 734170311808974864) (lf 7305793459875714990136) (lf 79791760605869320014209028)) (node (lf 3825541159) (lf 810727103401459728) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 8855401018067335692328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 1062958374113345606) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956875) (lf 878294296917508126) (lf 9731956875) (lf 9731956875)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7896107279136445759534) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 6051207673089068548108) (lf 7852679253) (lf 7852679253))) (node (node (lf 17044108140563) (lf 864790095440904244) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 7896017197248293535772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905540248) (lf 8265105220901695832128) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 8707908119275567382548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 134156257230956) (lf 1409392645)) (node (lf 999903581552459918) (lf 7379400270195359711248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 1080950779504394270) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 140747891458070) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 89619861962768) (lf 9076689904751377694788) (lf 110512261243017)) (node (lf 101716168335525) (lf 7896107262643771342864) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874296258756) (lf 7896017206044386557996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429734148749317144620) (lf 7969624018563054534664) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 963877533244899358) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461225) (lf 83568521478168) (lf 4362461225) (lf 4362461225)) (node (lf 48934106488855) (lf 131953475846196) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 8560172032700990390284) (lf 7986815065) (lf 7986815065))) (node (node (lf 963857191877664914) (lf 14362894422) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106115288703129) (lf 900805693018800156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 698134917183275016) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 8781388851895389683734) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7969822192339821985828) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 6420223621556246741008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 783718699776720936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 972867689868099620) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 864780748853870616) (lf 1153052360986968152) (lf 24740957888523)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 900814489111822380) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 8560027915313891016712) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731932296) (lf 1080956280485314600) (lf 9731932296) (lf 9731932296)) (node (lf 11216124835161132335144) (lf 711654508668895260) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 9076798002144061571222) (lf 109964048269376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443613405) (lf 6789140487533087719438) (lf 16443613405) (lf 16443613405))) (node (node (lf 84628054252196339615170568) (lf 1080969474624847936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548443) (lf 8264898036627138740254) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 698140415009931276) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 8560262117887677497380) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 7895981161854204739600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 864783492532666408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 140748629696550) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 810737553593761820) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 94568200896536) (lf 7315234829) (lf 7315234829)) (node (lf 7583932489) (lf 8855247898978539700270) (lf 7583932489) (lf 7583932489)) (node (lf 141303419363561) (lf 9076680864566774104072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801187861) (lf 810743601377476654) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 7379472334386467536924) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332377) (lf 16107044948) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075))) (node (node (lf 7969822186296669536392) (lf 123158389325900) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 783713202218582046) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 738675560569667598) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 129754720993336) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 127557845188696) (lf 1597575)) (node (lf 990895282651873420) (lf 7379382255796850196496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 7896071241543333707806) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1071941933398343700) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 734173610343907344) (lf 8781532985775163473976) (lf 92919001325703)) (node (lf 57728185999399) (lf 9664299024) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028745) (lf 7084333445201925619756) (lf 7047028745) (lf 7047028745)) (node (lf 1080992018976014504) (lf 140750777180230) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 131951596797976) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1008901980485681198) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 107761535320076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830433718279) (lf 1080962877555081268) (lf 47830433718279) (lf 47830433718279)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1080973869248512072) (lf 761931) (lf 761931)) (node (lf 3326223) (lf 108861718052886) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 17181818990) (lf 4630683653)) (node (lf 352291) (lf 8855139796094808195088) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 6641602578033813061672) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 13154607172) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 963877532305375248) (lf 8781623064364780814404) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 1008885487811264528) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 109962706092076) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726061) (lf 101164197019656) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973577) (lf 1080950779504255006) (lf 1140973577) (lf 1140973577)) (node (lf 7583834159) (lf 963853888913047576) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151126) (lf 7896071253637961613364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 6051207674188580175886) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 105565532881064) (lf 1080949679992700956) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321749) (lf 747682759421771784) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 8560172038198548529174) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1153022670682914852) (lf 2617319431)) (node (lf 99517145063557) (lf 756683907336044560) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504451858498) (lf 7084360464600666636328) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 1098968479434702884) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 89620398833688) (lf 9003083094431732973676) (lf 42334217707533)) (node (lf 15772000427) (lf 711652309108768792) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 963864884029259820) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 11543085091) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 6420223628153316507676) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 123158187999296) (lf 1777753) (lf 1777753)) (node (lf 140753327849660) (lf 8560027918612425900046) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 101715094462613) (lf 109964249694280) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 94568603549726) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 828747552983023628) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 17181212708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 9076843009546522525732) (lf 13355901063)) (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 900812289551695912) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1071957876786708536) (lf 7584161865) (lf 7584161865))) (node (node (lf 774704907479523466) (lf 864780749122306076) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739125925) (lf 95667712540696) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583932433) (lf 11677630510) (lf 7583932433) (lf 7583932433)) (node (lf 132507124990184) (lf 8707754990291166740488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339626131) (lf 900815593925050414) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 8264916049926136627228) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288969) (lf 900825483691229248) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 118757188632596) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 117658683621460) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 891797947900542990) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 17181376568) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548871) (lf 3522881) (lf 130855037943876) (lf 548871)) (node (lf 1269899) (lf 131948912214051) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 8855247890182446678046) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1098963530759962638) (lf 1892581) (lf 1892581))) (node (node (lf 40133852274697) (lf 3416479) (lf 7969876236634862157862) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 7895990169053459496976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57730333745223) (lf 92364614500392) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 1062957274601717828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 25840603750407) (lf 85767544659996) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763674276) (lf 7895990173451506008088) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271053890715720) (lf 864786791067549742) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 16577896691) (lf 1153040260990173192) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 1008901984982138926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 7895990175650529263644) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 105558754033728) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 17181081620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3211601) (lf 17181638744) (lf 1597587)) (node (lf 10551960965571011592206) (lf 5829873768000938803216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 7896107270340352737310) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 828747553654112278) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 783715955024183312) (lf 9002983986652628320312) (lf 110510650499205)) (node (lf 31338833158153) (lf 7379562399781945344016) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906183) (lf 8264925065921484406828) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 1071984265065775208) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 900806791725080606) (lf 11745222795) (lf 11745222795)) (node (lf 1071952929991475342) (lf 8265006119719660945432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 8855446057362144362542) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259798) (lf 134149814779916) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 87421443301511) (lf 13423108168) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639465) (lf 131951865233436) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 8855401035659521736776) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 17181098006) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 7895981175048344272936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 15973179502) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 734173610880778264) (lf 1153049061109858372) (lf 9597722763)) (node (lf 128105521160329) (lf 8855401004873196158992) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 131952938975276) (lf 1925323) (lf 1925323)) (node (lf 1080994218402152620) (lf 129751499767816) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 139273) (lf 11275624488) (lf 139273) (lf 139273)) (node (lf 4362444817) (lf 6346391615862070296604) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415303) (lf 8855337974269622157364) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 118756785979406) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346057) (lf 900827140743299136) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 6346436652957855711262) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1044920334828765192) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 8781713111068560949270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 9002893903664964468772) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 6420241635954756255760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 105564391079976) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 891803996086911014) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 1008889885857701912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 6641584554839210524696) (lf 1417261) (lf 1417261)) (node (lf 130856783528134) (lf 8855401020266358947884) (lf 130856783528134) (lf 130856783528134)) (node (lf 925807) (lf 7231952413996934955016) (lf 925807) (lf 925807))) (node (node (lf 1220629) (lf 900814488306475052) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 756690504942682140) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288983) (lf 123158724870216) (lf 6510288983) (lf 6510288983)) (node (lf 1720439936224313406) (lf 7305793436785970806798) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101715094446217) (lf 10939433036) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 1062934733606715404) (lf 1826975) (lf 1826975)) (node (lf 3211569) (lf 130853024677926) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 118760544075846) (lf 1138821)) (node (lf 10478164998020038606860) (lf 5756068777307456864272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 10603888670) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 738675560972320788) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 8707908129171172032550) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 7084360451406527102992) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028805) (lf 963862685006069800) (lf 7047028805) (lf 7047028805)) (node (lf 128108474212521) (lf 140750642962500) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961448981879765196806) (lf 1080953531236483100) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1062952877763625100) (lf 7379508360984463310872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 78074720927756) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 1080971124630487086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 7084360458003596869660) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687688) (lf 963875879145603136) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293449) (lf 8560172037099036901396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 135255500439656) (lf 1409359877)) (node (lf 855771350710796430) (lf 6641530507245635469328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1080950779504328734) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1044920335768289302) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 878307490117713936) (lf 7969885260326791331908) (lf 92919001391241)) (node (lf 7046897705) (lf 8855301925681393827856) (lf 7046897705) (lf 7046897705)) (node (lf 119310502109321) (lf 7379508371979579588652) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 140753461534830) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 86867056287774) (lf 11745353871) (lf 11745353871)) (node (lf 4362461229) (lf 7896107267041817853976) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400518164) (lf 12080283700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577773782) (lf 7231952416195958210572) (lf 16577773782) (lf 16577773782))) (node (node (lf 118208171532423) (lf 688195) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 8265006121918684200988) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 131948912214092) (lf 1827019) (lf 1827019)) (node (lf 3522841) (lf 7305649325995941199894) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 1153012775078117412) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 711647911599128592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907571875973) (lf 7084333443002902364200) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 828752501791981604) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 783715955561054232) (lf 1153049061244076102) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 702645109854011416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315497029) (lf 8265006130714777223212) (lf 7315497029) (lf 7315497029)) (node (lf 13503521126143666995246) (lf 6789140484234552836104) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724123619464) (lf 107213658619944) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583834153) (lf 7084261378811794538524) (lf 7583834153) (lf 7583834153)) (node (lf 135804116066455) (lf 1008905279020630068) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985277) (lf 135249460641806) (lf 17248985277) (lf 17248985277))) (node (node (lf 48932092846089) (lf 963875884313002048) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 140747891343368) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 8707755005684329529380) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 7379472327789397770256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 123156577386536) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1071947981182058534) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720901) (lf 774708756574732316) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094009381) (lf 8264898033328603856920) (lf 4094009381) (lf 4094009381)) (node (lf 130856783495310) (lf 810743595539005486) (lf 130856783495310) (lf 130856783495310)) (node (lf 925801) (lf 7305793433487435923464) (lf 925801) (lf 925801))) (node (node (lf 46731190542357) (lf 1008900885470511148) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 6641602571436743295004) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 15033172044) (lf 5973401625) (lf 5973401625)) (node (lf 141303419248833) (lf 1153052356020912142) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 828746454143238280) (lf 117660831105100) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 7084333437505344225310) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 140747891376140) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 108863999754296) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 134153707094086) (lf 1138823)) (node (lf 846763051944411276) (lf 6641512492847125954576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 878285499884830736) (lf 7969876246530466807864) (lf 84122371432583)) (node (lf 2751782921) (lf 8264952072126085890064) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 8855446054063609479208) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 1071965573368102982) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87420906365063) (lf 774708756708950046) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449468943) (lf 10201169944) (lf 7449468943) (lf 7449468943)) (node (lf 16309182611) (lf 8265042160611307880494) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830433718291) (lf 1008905279020367907) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866572952) (lf 8855401031261475225664) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162383) (lf 1153049057888632852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 135255768875116) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 702640711807500304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 8265105202209998159902) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 11007123492) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 107212048007184) (lf 1153030369411907652) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 8265042144118633463824) (lf 92919941079177) (lf 92919941079177)) (node (lf 972888033719779464) (lf 8264952087519248678956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016382146554406048989228) (lf 78074452492296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973581) (lf 1008895937332641822) (lf 1140973581) (lf 1140973581)) (node (lf 3154452497) (lf 963853888912982040) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254295) (lf 7379562419573154644020) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 8707745985290935238668) (lf 7986815033) (lf 7986815033))) (node (node (lf 963853893275631750) (lf 15033172003) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973658265) (lf 85767544733724) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 698139315229851656) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 7231952421693516349462) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8560118002699601379364) (lf 1105927)) (node (lf 99517413531813) (lf 92368640737296) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 8264925063722461151272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 1044925283906158628) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 878307490654584856) (lf 1153056759033544792) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 86871619387416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 8265042159511796252716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 8707601867903835865096) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 11216124825265393434640) (lf 7895918118056491204636) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9076770979996205891734) (lf 12885524544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753864851676) (lf 7231862345302922264590) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10330573028832560988168) (lf 109956263641123) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 8855193846986918133790) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 10403020812) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 130852890460196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 9076770951952484466724) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 8264916043329066860560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 864783493069537320) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 882806692436803640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 10940022812) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 774702703892070424) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167980561) (lf 105564793733166) (lf 5167980561) (lf 5167980561)) (node (lf 141303419347177) (lf 1153029265873731592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 11677319203) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 774704902915325980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385289) (lf 123159664394326) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667656) (lf 131952334995532) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 7895990176750040891422) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 747682759824424974) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 130854232637496) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 129756868477016) (lf 1204363)) (node (lf 8117414155484147122316) (lf 684626313297985552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 8265006123018195828766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 140747891441684) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 878288798419763216) (lf 9002893914660080746552) (lf 110511187370119)) (node (lf 57727112241161) (lf 9664364560) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 7379481350381815316524) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1044953871208480856) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 864777994168983582) (lf 10671497359) (lf 10671497359)) (node (lf 105015105872015) (lf 7379562404179991855128) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1080959575597350958) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 1080962874132160564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542185) (lf 10469605404) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 963880277192114248) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 118757322850326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 135256305746036) (lf 4630814725)) (node (lf 417827) (lf 6198817656675055681552) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 94569274638376) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 13288824902) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399558) (lf 1080943082922598416) (lf 1153040265016705092) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 1080943082922934288) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 11543347244) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177957) (lf 107761266884616) (lf 16175177957) (lf 16175177957))) (node (node (lf 139279) (lf 1080971123556745246) (lf 139279) (lf 139279)) (node (lf 7583686673) (lf 1008889885857841176) (lf 7583686673) (lf 7583686673)) (node (lf 119311441748167) (lf 8265006135112823734324) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 90169483231246) (lf 7852466233) (lf 7852466233))) (node (node (lf 13745439023113) (lf 16107044899) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532881048) (lf 963856087936303132) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321741) (lf 828747552714588168) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 8560181045397803286550) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 7305793448880598712356) (lf 4764803079)) (node (lf 125906229469349) (lf 756683907872915472) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664485213765386246) (lf 810740297004122152) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 1107975678689460260) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888517) (lf 107212584878104) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452171) (lf 711652309645639704) (lf 11745452171) (lf 11745452171)) (node (lf 16040845511) (lf 1008900880974053420) (lf 16040845511) (lf 16040845511)) (node (lf 7584211053) (lf 7969741112153366380552) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 6641584557038233780252) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 131954281152576) (lf 53332287348821) (lf 53332287348821)) (node (lf 134156258083004) (lf 9002749776382260445198) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 119307280507029) (lf 963880277192015939) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466523) (lf 7084324430306089467934) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 882790748511567884) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 101166210285606) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1153049058962374692) (lf 13356032135)) (node (lf 127004935774343) (lf 7084333429808762830864) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 900812290088566824) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 140749837656120) (lf 7584161833) (lf 7584161833))) (node (node (lf 774704907278172292) (lf 878307490923020316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125901) (lf 7084333434206809341976) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096329) (lf 117659421818926) (lf 7584096329) (lf 7584096329)) (node (lf 140753663541484) (lf 9076689871766028861448) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321931657349) (lf 900827139535339566) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 95667980976156) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287234073) (lf 900825484228100160) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 127553281785876) (lf 3293443) (lf 3293443))) (node (node (lf 253979) (lf 117653516222531) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 7379508364282998194206) (lf 1548469) (lf 1548469)) (node (lf 876645) (lf 972862741193359374) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p39080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495e32c8460a4ab17248c352538e160f8a928c5fd2355493e1218286a49b199c251924b8c7a1a62924c38d0e39491e00f80fe812b1a8c36340938126000404a524589461a4a921c42f0066112a919c4372465490633091aaa47f04840a9523d8f661efa91dc2e107c546d62718152901b46d440652398426063a91bc23b0cbe09da919c051246548d611d866104ed45ce3349172a46712b422b51c1847607148e08092a4630c4c13a522f8f2248b63fe881f238d48ae89f8818a347468c3ee5229871a0632913c8490fb51dd63ba880aa44b19ac89092238c321b6a910d19b10b5487e18a8274a43b10bc319851d0895468e3fe881f08c1156621c84a52345155e2ab85ad0ab1486e28f844aa433165c2338590a42f191c8d25103886e440a90ac65d0a72118a909c0910f1f21243c7521183c6483e03780bca41b19c40398474a41701040a4872ea41318ec34c51838472460a8ffc23b23fd481e0db81b50022047c05c52058fae1e6e43d879aa407152423a5201802200340d851ff8cae019c13b487383421f643d2c8730f490e6e16384b3017d0e5e1cd83d1072d47f60ff85d308261d8c87a8228a3f7178c2338550a27b01fc89e41b98bbe17da0dac1b9003206d28fcd1f923f63f4c1538ff2a3f70aac1598fcaa3f33b1475e82a91d7147de120804b04cd47d61d2839f16252c361d883ad161947ce2e487690bed1f8e43c87e2a3e313bc27380cf026147be06380f6846b0f541e785e1046947b60928028a3d71b24273428988320a228f4c6210051479e30386090db5218e3fe886285ef0e0c0c34251847200dc17b8250a3cb1c1c89051e382b606328f0c0c702611cbe06380fa8e571cac309872ea2d310dc8b451df848619cc14451dd882a453a8edc5a50b52139a22cc43708b117ee1e983d9085117e62fd85a50bf11fee1e688090ff5476621b864708b1475e183830f05b603e28a5c41922950876100821ca3ab17842f951d3818e03e28e8c207040203e28e7c24505b600a28e6c65d00be11848d48092a357017c8d551cb882a108a40bc11b02a51dd63ba881708c1472600d8622a38f1984230c43108c1114621b8450a38b16c427451c387aa0f841825089848619bc3114efba1123bec0358ee0a113017402f9088a38309dc8dfd0ff0f1115060b185410a3146f62ef84e8a3770aec3378071050946e60369180a36f023c3e4c7c9236b22143c547e990f61fa28d9c68304ea46c687f885aa35f220c3f251ada33620928d5c43108c2023c8d4c81711061e22444c889111620aa8d3c2d9064520be43f882ea34b10dc25791a3808e115a8d0c6630d29467e1d78d54a33b21342f6487d87d6107a3c1c78310f91126217844888bb10c422e519b9106205a8ccd1991fca0a347e95199854a0a647e45197847209428cac06f0171464e036807309d146463318692a31f090c3378623003a0a1a8c6ce491c821cd4721518b885e18ac2478448a3131e543e551878bbe17ca8c2c7090b71460e1b7862d0076094a8c0c2d9019a04c28bfc145027e3c3a080c15b031103f607e800f020145f63928760a2f7214442988048467080c119442d8a7a44e43e041918eb61d7438386410c45062e0c58011032110ae12080450c920e2c160826c818310b41e7842a817f030400680be8ef30144229477780161de43bb51798eca45de879884a8f5721fc3d551758c7a11428b9c243057a0a1a8b8c62d04a10c6e066831b026145be31d8694a2db10dc1208053005145ae3218450a2d3190c22c516785b20c12437c88310dd381670285b8a2cb192c0298454902721244095163910a1f228b0c7070e59457e1b283be8fa305741f147818f021f42068c20701a1454612c80288f7b45443de515d8d920ca28adc673050d45661218288a2af05840d8515582b606c23dcc5cb0f71454e0978328a2a3222c425514f85b20ca28a6c3b9223d452e2f38203025e08d28a4c2430cea0a228a3c3f708514516407879590f61e5289bc3f9085121a61009136902320443cfc8730f3d1fce43d88688f0f1e1c3f951438b9245061ff875ca27f2214406513d8cea0a1a003c007000218bc35b844910d221ec4074835911620d289dc7b310991f8644387e09073214c41c51398f0620da894c201225144de1fb821ca26b204c42487cea2670fd488b5131901a221441e512f8fe221fc3da51298b9a44a2896c80d110a2172895c353067a2a02894c4050439449e20684111a09449616c8324a247199434950238c0e1ca234ec69d0e761cf47f8469d9fe61cfc80e469b8d36181c34e4ff99ff2408c3a0902ca24319ac394511f87ea108a88ec3b90845446e1da90eea233091412383e2a22f0b64185511590021ece44387b2a227095c1fd83048fdf221c3f75111887610f42dc510f8ac21444294510d8a2214f2885c37b22130b641fd83e2a20f0ff40c0821aa20b087410c83fd0319440e3238456a2031f1c87fc8830fa5201e3c3880690af1dd442b8604a1fb056c01450fb840608d287cc7ff21ef222c3de50f591221f0e42987c2a1e7222c44450f1876643be1f98422a1db0fec18350eb9112222c3ff47b9880208723c2c7850f7143a630c8609080a173410d875f03021c7210dc2010435439e0fe85c107d60832872c1ff0baa102c11450e3816a07e2870c6ad07c216e286fc4c709cd) (ReplayFast.packedGroup 6 0x18c189865704e94bae3158682a5bb19b423a51b3a5ba0dcc03792eb23664bb28d6c6550dde11848d6850aa36746cc1458fcb05764ba2976c0bd03c23f2a975c54f25c73f4c7e887351fb54816031831304ea4814087507b8dde1b9c83d505ba0aa416c39a9056a5af0da41e652d589a2462a908c48308f2418a1b9c06f25aa02f490881db25be45c427592d70cc60dcc34b86f51fb90dce7b98fd1073a18f431d8fcd072e3f6428f83731a894b56037828b25aa4b8c15f917125d14b3e9678f5b257e4122974cf3f1f9e3f24973c065257d498e93191c6a5c74b5403792df03c602e409992e324294b963218456a42b3cfc7e98fcf00ca19543779214a5c7153c970cfd30e6e3f6a96fcfd10e823f4a96ad2d525bb078c2c952db8b5a16cc27452d9899200a296ac39d00de4b548b892d79fa212047e752d5859645f48d952d381d200a295fd1c70cc20c4c93152b18bc243ea7afc4570c8e3d7a954c5cb04314a6e085920504e946ce8d9906b090641d2948d1c70cc20c4c14a9263903e1f7413a525b8dea1a6a918c2af052a412a914d1870bbe4b2a90dc66f0509418690d906b08f2418290dc48d0902417a7fcd049053a3fe290ac46110361fdc903c50b0bd2165283bc6ef20d93fe67ad9075209241dc0318ff9246d47062f390fa9ff3195c03187db103a3fe4835848308c146ce24c848120d945f633a8474a2e3199c23a5105a30e177c95f4ff98a9e1cdc83b488ba2224aa2443c6730e51221603a920691070a6c8e0487f8402441243dc657236521e6313929090b3080c958469d8d3a3fe2429c1eb2451214602c929a90931b84931484780ba48c2422c06b24b52106218921485ef057417b483f847245c2418c5d722f908360fe820c845707fc115424f8472093a12ac23904a9093611c824c84a708e4129420f83fa083a108c1fd0421082e0fe820a888f10bc223444d885e1132114c1ff0451089e0ff822684f308ec13c4273847609ca231c43108c509d611d827488cb10c423248098926486a3e2c8090f891eee40487ba8f5f20243d747df90a61f7a414c85310a11ff642988308f5b214c3d6479d8ffa1e723c8c7fd0f211dfe424877e903b212440e482390f2208a3f8c87f0fe11df6443877c879b221c1e64821910e20823f6c88b0fd90b5e43d82d68fef21ec414435b910a0d6a3c9c8850f251dce44187728c0b216430245a3908e168a3f6c83f0b451f7e42285a28efb21042d143cd8fee0f321adc7ed06b50b5e3ef82d680171df4005477b8ef6002a3b9c77300151dfe3bf800aa4af019492b52d18b9647521cdc1ed073548d60359234a41b10e4906428984860a228ddc2432375094631882508a8310f42a051c780d6471a8c1c2a923051de621b8778a23f105488f516b886e45aa8bac43722e90c6e03b831a8f7308043dc4165840a0592172c24505c90a1612182848507090c14142178402085a10cc2010431087e100821e84df0904137426d848209b2134c24104d109ae120826a8503090c1404453886e114a23ac43908e90d8e12383628a3310f428c42678482099a118c203046108de1018236845f080c117454f8ce2153a8b9c07b22e5452603f9148a2cb10dc8b252cf80ca01ac7a952cd8052185414245ff834600a2187c5ff0d9d0c2618483d3061d4b2e2d484eca593191c2ac52c78daa1bf23fcc5a3079a1fe4422521b807a486a8d9c29923654b1625484390a8e4832961c04709694b062d292bf8b5213a222ac64308a91fe642987f8a57b0aec0388287848619bc14352bb86ca063295cc0710576456a3eec7fd0fb94a461579290a54f0a7495352b78cd61c9a8d9c23b062a1b948d952b5a3621a0a959c6a321bd4ac61218289045d4abe9108682a55b16cc2ad52ab848619cc141515b8486456a416c8871059486e217862b243545863399160a55346142dc81630a31112e217844a84ef08ec13b52a78476195c13b52a5826a023a951c07b23bd4a8632a8460a53f17fc341529d805e0734048521f824e00a2421c23b243d20de29d85a3106e21fc421529b8cae48c294cc62b0ca21b9434152978282023a94ac7070c8e4922431c79110c61a0a949c8630f214a463758682a51f055c0e181a0a50f079c943528da37e022a901c07d2405219e27085b88a9f10e403e854f08e90026004810a89df221443344eb89d616bc277479791061e5a438c87b10e1498e17a862f09aa498a945c7d306ad0e1e0f28386a50b1984035823b062a4a128d7c23b235d4a260f49287808602f2942c69f04ea4a0e36787dd0ffa21da919c63d24654a06061810aa4ff0bd426a80e68feb222c3fa83cca4fb06f42c952458cce4912918c23b052e48c293dc69f0d6949e631c86a30de21b1a93bc3730a4605da93ac5fd08c149ce3c887fd103e117e218845ea4e307a4937c043017148b6035922d246944f6121913ca45b48b43ee526d8c761bd48d04457886e115a935c46124d3042c3cd881aa4cf16cc2d78550a35f09d41ac87d3a35e1f4a8d1c66100d6468a925c669057e12c492547a191061e82932c5b30aa1115621b804d08a90e1e2a581b486fb0e1c1be83e2a45f48bc04852638d3e1ada930c38d0315480e3338439094e480a92fc5150aa9497630a86170051496e2189215246a489e913881ca4b310e431c804d09461152922c63d2489)) (q (ReplayFast.packedGroup 6 0x498a7ccc03d1f3141ce33a8121050941c6190866f22b141b6190921aa0ab04bc0da4f3fa366277a084c1091e7d1a9e17f80c98d4e0322613c03909a21f7246cc5ed0efa21323eec509104e209489f919b1ff11cde0329257062e49a2087c5ad0b6613b2086c10f000a0432084c7dd00e204246138737057623647d9c669249d236603284771fa641547e881ed027e3ecc8d64737984e116c3ee81091f961cdc2598fd10e7e1ce446c47379f963f4c39b873d1fb645847ec506b8b6216dc2745067a456495a829c45b09d5309e3ee810920ce41ac6139053257a13aa829d0530e6e1cf4839916120e141a635580c981920b92833d06720d23f3a835d10520da12cc8355105895212ac83a4c27984e042282ad0551fa541de4ef84d11f5141a608484ab1fa5419e3ee867920ab4bd439a92b91fb53ed61b992ea965f105c21447dd9e7e3f24597810908ee1f727d7c62f018a00e417a80e7228a1122597cfc902123ed40848b2f1f5d309e2548fd0965f042423b8c2723323f4c32b8b2ea08f105c8e04fd78cc618e437886949583159c2b98ac09f6b12ac7e74fb38bd216427d8c4cf23153ebe7e884a91f9d3eae8c58fa9a60a142246cc8d909d5309e08484a520da1cd439d8c2720e53e6628f84469ebb18e434a48d99fb623647ec4f3b80ce4a9a6d3c415084d309e83888d909d52cbe39d86ef25de43fc42d92eb0d06419c83486270e964192511c5810ace288a3bad2ef0dde46c2312c4610dc64aba1b9c85b0393466c8e341099e7e0424038862503920afc1b941c9821201c431281c906e702fc05e804102a107261b98625261204243ba807122fa0aec7e7813f165e48547e581c91fa12cbe09f8b2f0a6a48547e849df80724b5246cc707256d1dd6038917d11b202f402380410ee923667d9807122fa3ebc32a806508c2206c3fb82bb1b4e04fc377920682133cfc7e4810926121f768e3881f0fba198403288d8924f18cc22548d9862609e2084c10925da3f3a0cacd650336302a084cf3f261204248cc8c6882130424984828b25d10426984862506e601cc96e8f3b017e02f4099802b008e010402190611f32018446c8195184e249c0cb8109018a3c5a0cac0611fa63f240ca819b1e2e3f3411d89df018a484246cc06111b23f2478b8fd725fe031418c879902152f3e5768c8103362f3a79dc373261201cc96e84750c9e0a2c7ae8f3b1f9201847e98fd71f9a18ac43d4f3b9e764b8a7afc31304e93d767d98fa91f6a018c18c86e304ea1f5c87f887110b64a7c3674f5b857e02f27acd30702153d5e36a84ea9eab16bc2fb4f3d86264a6a79dc07308ea181c8d24d158cca1a62312cf3f1a2a07b4970930920ee01043128f3b015e025c79e8fcb1f920a549744f3b83da4c347e78fcb1f920a54916462583da01047e78f3b00e218940578fcb09d619bc7e982850daa4c0a7a9c6d505091896038806501760a2c7e986550dde11848cd885b25d61a0c3128fcc9e7707b497c4da587ee086a68acf3f1b4a4b8498483731a2a02bc04b8f3b1e7b19a4142930b09d53cee1b9930925c234540578da51e76079c7e78f991fa214d427586631b3e48247b985211fb13cee7e78f3b20aa412414a92ce9e773f3c79d853519023f2414a8fca9e7701947d592911f5136966d28f3e8c4b189422b4da79f623eac3a08fb29b4b36941b9930925c201c468a80af050e13aa6d2d2e1261241dc0208373262a079c6d28f3d1e763d747a98f5b1eb2195c035853508c6206489f88091ebe3d5a6d2d2e1261241dc1b98d15015e369c7e48da51eaa41d414c92ce9eab14d48cc8c809b4f411c7aa4da580c63ebc7d98299257d3456275910520c24bf4988810525f634546d286d50a0a369a98ad2e126124be2988d2fb184d4b86039920d22e24c440f692e11f954c4e1ae8164a62301cc8b892e3a41a4b8a985c6d50d354c269859308a61f1bd4349530d857e01c405d530ba0ee01042295231a462415c14c9044a0ef3c5c97b93091f9a134483b5211a4224b5283bd07702a22ac2492c5fd089104260848925260d4c269848fcf08f23f32984c07322e23f342478fd2a60f1e6c3bd4fada456118a78ac5af0be51dd678a8fb31f5e3eb432a806500721dd496a53058fee203a7afc73b1ebd4c0e15786ef19094c062f08230a5ff018c11d8f731e2e3e640ab8035018a1dda97ecab525f73f3c7e885351f314be67e48fcb25f20a747e952f9a45a3f3a97bc04708a54bd67e987411f954bb60399170a5bf011c97952759ca616e2830c5e70461416e26884489ff349d4224437386e6416a55bc6390de21a5a1b9d06100de3fe48b8837300822ada830c06f1ff245c41b98047002241840f181b6a4231dcc4054ff99ff2416e0378373002206da823d06d0532411a7fcd05b06e6004402380411ff22ade0f180a3156e41de79f81391e2d2ade55a9105156e2acc2af8fd0a0b70dcc008806f036e153c0f081e325be416a7fcc06f20ee417c2a7917d036e07840f190551ff241d28d9d12d25d546c68d892eaa0bf4844836848f20bd41de24c848d20c541be975862b007a217489f844a9eab41b47ac904720ee195c97790ff10b61a0c975862720be1154837437386e601bc976806f236645c41b9828b057e0b1c8228f5520a6018c95f847920a24bce31e8456a5e3159c2c08b2ea5df) (q (ReplayFast.packedGroup 6 0x51d2a4fc2df0651527635f86b90c45526e38c871b0c45526630986070e39525e89485cd080a086c024845923b21afc3af54958bca06a411854938bca06a411954918b825212a47c5c1290a523689d85eca91716cc2d78554a91308ac3dec7bd0bd9521e87990f70826514411586c9020613c2956c5e3255a13c28fec71f032647f2a42c3f101b2083aa41c11b08e213aaa40c0d302060542a3fc09902a551f63778748a8f710143ad54798a22158c294542b8b9a50aaa30c5cd28c151de0578154a8eb192413754738b9a441aa38c27b05910cae2d084cb0a4d0c9e19583d9064d51261fe9448a8df048436a8328a8db461428c4d2b874634aaa35c589287d51a60d581f6a8cf18fc13753e78ec64f141d193e6a8cb1c9429e54638b96441aa30c405043550862e49420a8831724a20545f82f2517628a8164a23b105488e545b87f21d72a2cc0770501515e2e481b8a8ab44f427554538d96514620985db0ec9513e0bd8183005151361f6824b074e0de2a25c4c901a151260c08216a88f105488d54458eda1d6c3ae94438c824e169c286c6a8831db43ae52238c26488aa1fc5cb230d50f62b98b2ca87701ec8aa54398e1a4e42a1bc5c90eda06e28aec10322b950d63228268a867172c0dc54318cd61b6aa17c76b018150b632486450ebd50ae202875ca85304640a954278daa04842765425832614f628885610a79508e2ee85f6812b190404a54218ed206e2a0fc78711015036264940c8d771b0435d8622a83b028c0aa53fd8bae4ff2a0dc725283310343b1541784ae0d741c853f7880203cc10b817902fe025c05791cf27ed505628885610e4a14a44448762a803100ca00540f81e2503aa09c6690d2550463658764a81f03ac014540d822a0342a05c5cb0f72086c02480ed02f200a2a00c5c9280150263378282a7f710049fd54078daa0c92a02c8330f0e0de2a01c7bb106550063b493dca7ff1da42fc53fd8e4a1d8a9fdc5cb27614fde079821706160c140bf93f6a7f30c149fbc64504d94fd61dc809d03ed4fce0c08394a7e3095c9f693ef8e960c1a9f6c25707254fae1fa93c2a7d303cc89453e78e2e1d129f2c46f0c454f8e2d39186a7c316248c353df8b1211c40d585568edf172c3b753dd8d861d723b7c76f03714f6e208841317e14f661fc93c2a77b10649de53d788261d8c9ead0f504554f4e8c2871ca7a305b410653cf833635e29e6c39927970f7418353c987b20c1a9e3c745278b1e0c44753c3882a10a29e0c3ed0b86038c9dfc17504214ef608e92b0a7770ee406053b9823a0ca29dbc669050520e641c8890a76b192413453b38f061d229d8c0f304394ebe3d987a8a75b44bc1bc53ab809e099a9d4cbeb01c62d6a9d3c63f04d121a62e58868a74b172c10e51a980ba122433080912352118a9d1c63726414e8631f939f808a09aa976c4ab25d94e7602c813b01154e6e0e5931f0f92024a9ccc049031e080410a85b8a1fb01d487e5397828e024a9cac66104e914b6415852ca7274c840a091b6a72305741b1538f80ee41c29c6c031028246dc9b6538b8bca08ca9c4c143012509de32b805d04ed4e1e32b862d0dde1a0a493c523124d41b603b906ca70b186438e5383a1fe09da9c0c02f092a4ba29bfc36f04994df6151863506ea022c9bdc7c904a54d2e027934aa36318dc8d853798bca43ea9bbc70b06c548e60249238a6eb01ec9275373809e19241c7826c906f17442888836a6e30134229536f8942115a9b6c62d26414dae325805308b14da632a848b006218b4431536785ca0f8a355c6ab05c94d9601980908c131864304871ca6c718b432886e525fa4c82952c02d00b24a929b0c2b522794d7e2a484a122f94d76016865102861b8c431c863011d150e2a1853f0b7105de0bb82528c4b1944312535b8c6e4ba29acc637232e0b9c397535780a2440a9aac2f106ad4d4e31a9320a6a30ae47d9534f8c7a4cc2433c4db10cd210e32d8842a69b14243fb878ca6970b0c31f838904d94d161b89344a69318ec34953478c6e11229a2c63504a5416e31b905a8f3f19640168143235505de3cf8176a687056c11953418c7a12b434c533f8cce128c904533d811e46fc13a533b8cce4ce62538698a66f1b7434a53358cd21a62999c07b1f654cc62518456a65f19d4142532d8cb2017c016814308c246a4046532b80e202f2994c6ef09061a0a993c1e323294c962688c7ca64711248968682a64300dc1789196a63f00f498ec36f04a54c6e0338276a63319241365317a422217298ac5a50aa94c461fd9116a61f18fc255930d8cce1a62985c1a502c94c2603781e101794c1e0388fb2a60718fc13552ff882a43c297ed16310ba1a0a97dc63d0ab14be601f863725d20dbc97ac8150f02094a974c51f08954b8e0e487c6a5c30dcc34152d5807e18b4953844b101644fc87f885d04ea0ccc34152a7854a124c95352cf80c60c4c32b91aea577198c98752af808a0c22953c637232e44d4225529f8c9609b255acab5143a066c525529b865e284a948c3f508460f6418552698c9609aa915c04504cd48562f18550a423458c12947cd80e612ac05d479f8f3e1f32903c047096202ea8e0c03f0c5a1a0c42e9163232e46ce173920aa36300fc95d82528eeb195c3ba5055a0aa45228c5c657053e09d28a2c5e90ee14416330806b062a) (ReplayFast.packedGroup 6 0x371a11cc86d1b7208e43128e47257e1b8412887cb0fd205041ab83151c7216dc2d8914909cd1b362ea9488847321b41ea83e1061609843128e470dc24afc2d585b10b6e16d4870802b1bb236d431882a3232e1f1c87f897f0472376c02e884284731a7c3708dd90c6200ac15191970f961fcc35b916310ba1f1c4c78de50cd20af4a5e8ddd1bb208e4009801507aa0f7c028863d1ba60e44311836f0e0a256c64c86cd10ad263e3288683091645246f0497f87aa0f84185897f1896379c6ed486d9bae098402383d507c20c2c3128e470dc21a7c95f886d131e18c412887cb0fe6380ea5e86b6931f011c10382031ca213546508c45062e02940988df490db011c370828b10da394426a8ca119c20c546f38e4c90db0a2c02382a5051a21b426a8e8510d63992436c28d0c620a2c02186e10d3e00ac1008ca116ee1adc670833710da29c43c080a31bce095457b816d1c2123ce0548e1d114b05bc57b46258c4a391a435c66905091896103820522da0984022802b07aa0f84185869f0dc223cc4358ddf1b6a18bc4528ddb050a19d43348de11bca11fc02f82b10c49229614b88a490d71b8417a898f09aa18bc4248ca119c221ac18a88130892379c2488dbc9bcf0a1433486fc931f0bd46e0897f1cca0a1433a86691d023a1402f848b0c4e0ac49ae497f862a0a5c61d48f38dc2013c0228207040a45b4015828b04ba23cc17a897f1b8238540a0898f1cca372618a865b00ba0d5c3e98274931f0a2c103820522da0ad415c8e771d0a072c328849d10f24a4c9c4497f85ea080426a862f109232845bb8cb110d60c544098449089a05d47088db70572125c70d48f385161b8434f8045040e08148b6802b1bbe36d44528ddb056a0ae46ee8de5092e194443c885d227e3ec2452c3150cb60174941827484c30f541f0830b040a0f6c1038261114a0904124916d29aa00a421c8e0311e60bd4a5c8de91bbe37846ed94b7064a1b8418a8de5131e0b143488db508fe25fa479c43907c208041ed8de71d523a1c74a8dc9064a39b418a898301c623ca6e4c65900720a2c15b82b91b923a940a0847f00be023c372929325d5380e72283d507c20c2c1038205114a53441208029049209841ed94b9064a5364a5a48a584c20f541f0830b040a0f6c10392bf29a222941928243005210dca5e84371bce134474348a5a57e5344102820704062564a5a94d91d52396418a8317006e39b47018243026200a40998615114a0a14752828b297552fe21c84f0a96b256410282071bce37a418a8ddb048600a421b94bca57f4afca5a8de6a57f0bc417a8e589c0b381418b83131cdd38162db85b10b5616d46fb83151c0909861ea83e1061608141ed8207297e530c130832329b6532c120916d29aa00a421c94e11bb637446ef8de100c64afc23e847f1bca0b146da54e185ea53944ac54cb87b60f541f0830b297e098419194c3040a081ca7082f529962564014843729cb534426a94e39cca0c4c6fd54e19bb637446ec831305e62562a65d4c305ea0f541f0830b29860984a5f94db1282183c2db85b109d25344a6594bca9b752fca6d54df887213a2a6ac205040e5352a6ec28b29b90986a6183d507c20c2ca5f826129b70a2ca6d94dd9bb60a3414c8dd926063792130c26129b70bd4a6cc4d329a10986102820704061bb4a6c8dd905e65344a5e84370052188430786170c3a25044b884570daa09840598130a9b3138c6f08205040e080c120916d0052377ca5e8479129e27e44ec86d50d2204c405984b8a9af1a4425c54d584d609043068028a9a7102c20f54d1840a081c4b5896d0051533ea6484b1299b533414682a31b79533672682971b755326a6482a505323932a64ce57051a39aaa61c3d507c20c2ca5f8205040e379c73694c3005209043078e5905e20a344a094c91d0e532c74a86611bce090472c82f11282080447780370c1e25ac22b80db08ee228c8d580b31b91532e22b84a509460b32a64c3d507c20c2c1208e591bce0bc4268896aa9870f541f0830b297e379c21b8e872992530c72c54c99cda10e474a8661086e3a1c01c860d04d60a2ca648ea5058a37240a0847f235553261458e6d08723a540358661086e3a1c23e862b2992207423054c98cc2218499454c5a27e249aa5fc205040e090c014843708721834a5f8de71d0e3a5401c94c51cb209ac14582b7057237247528141092e531e32a91aaa98b10dc74394c385e213444b654bb886e3a1c31b82f1007210e474a8943057e372423f94ba914b229421c8e95086e3a1c23e82a5107e25a44a187cf01661e3c6e4805f011d52fea5f94b8a9830a9497e883ea97f10dc179896d297b134c2678ddea977017c9c954b98c1a10e421b94b905ea134c4b654b9840a08046ef8de11bb218bc135828b056a0adc15c8ddd1b6a3794019849700be1bac32a868310c21e3c04881bd039606246e954b79bd2379c31383d507c20c2c10283db040e376c192831512b20bcc6ec824122da00a46ef84391bc201ac23e887a92b30814103895912ae00a2a5ac2f31bb109a61c58268a967038c10742618d220b34120802904c2188aa58c573158952be542857115013d5e233812f1ead52b635485b8a95709141218322a95317049e854a7a2520124a3054a5835a06bc01454a38ba607f42e0877ca943165c2ab5475871e)))) (q (q (ReplayFast.packedGroup 6 0xcc38292ea91e700b4479543b9bb237849b4c05f26d14cfe047805f1c7d49fe2db85b109cd4986035887a8e6f031409b8736a2c3138c0a74eb180ca49aa719c2a526d9381e2a391608cf7001c33d8e070e7638ca703c2b1000e0814103873b0e6a38d48b68e091d6237ac72e938d26c6017402c8eab1ce241c47034e09856237b472f938d26c6017c02c8ead1d36138c7044eb1840e08148b6843705621d2c6f78e61271a4d8c02e933e9c6b3a2c3a58e8e8cf7001c39d8e33056219ea719cdcd0e96373a33dc0070e8250ec719913f10ba49fc0038741287638cc89f885d2532203c3fb87350e7610fc33c86550cf6001c93092b91c6a138c0a3814f2962142a71ac55d0de612fc758854f1c6950ee39a873b0f161e3c89f8861253250ec32a8657257210e4a5a89df1bd550ee3c7886124ff1bbc97552619d5e1d2c755446380be118a71ace3524fe37ba719c2b1006610fc404921d1c7652f40a09389011e06f4719805d040239c49308e109c6752f40a0808f00be4e240e381bd040a081c121943b056a38cc70b8055297138ce10082031c6552f61008dd31bd60e340c581bd03ba024402d8dd4a877080410181412712023c0de81c700be52f4719d43b03160e3471954bda27a385aa5dc2050402013c0c454b9887200a2a5bc1cf272d52d699f874b1d614cfe32087070e963abc73a92bf8d46422295cce9d0e963a62941c2050402062293fc1c72711497610282030a9206ca8f4c205040e187c8f450e188ee115a7d4c05f054e3ea27d7c29b1f53073c0484f53840a081c92e4ea98b6e16c4752c6630cce139a74ac51f190d3a1e31c8e6d8de21a4a72cc7db103a1192701c7c9011529d60a284d114e123ce15894c6800f001c72248a580b606fc04547eb87aa08041ef8b7719b631140ba87eb19620edc1c847eb914a2dda130c0c5026e039a003c3d507c20c2c130800711e636e43f580471c7a010c02282f50c5e13544368e0f0dda05146708a71014a31141468e110cde3d4a436ce0310da029c53a4e03814a29d60a28a7090db21b4669804504022ddc0158c45299241b453a8af702da05bc22688150f021a0412a8e5694eb028c8bf8a7090db0114021886d0cc629d4904486d84022ddc1ea83df073221b46584a7584022ddc021804507aa0f7c05482c715ee0e440b68cb08fd700ac1ea83df1b6a011c02280431bbe4afc6ec8a751bca198c3f594bd1c0612cc90480a9058e2bdc6ee8391075232c2701cdd31bbe378c28f8cda8fd7374c6ec8ddf07aa0f7c3f54a75854a20fc3e788131f61263e7d4844891e723cc6eb495b893a138c74948f382820bd404183d507c20c2c269815514e121b60ba8cda84a31124406808e847313547d7400784c2004c00a83d507c20c2c2db85b107b616ac1ef85b521c208e419280070516094415182b1055a256c4368e5b1d4e23cc73e495b87be16d46ec8de51bba23ce31f866922b623ca436c5ab0b6e09842d885b521c20f841ed8239064a001c145825105460ac4436832907aa0c2c0a094bd05ea048453848f38c4609a4388486d802600541ef85b500a601446ec8e571c1e19a431e915b0c4a188c3889209267e11dc9968e5284a3001c14583e107b608e419285ab0b6216dc2da90e104c2004c00a83df04a221b421f8857054a371c334863d22b6188c388933f09cd21b61288db505ea0f541f0830b07b608e41948dc109aa04844798a7084a30f841ed8239065204841308045257e011c1ea83e106160f6c11c8325000e391c10085b10b6a094442b8ddf054a0a847428e77257245cc1cd8e8d1c523a0c2aa853716f6337406d8a7484a30f841ed823904c2011495f8047000e0c9418886e1051652f412847eb9bd60e64291837519650946317869f0d6e219443786cf0c9e493a003c3e104720c44130802b07aa0c2c00382510fd6215c1798631232e1f2c3f9886d1b96011c744486d90ae18c4179869f0dc21adc479804729791fae1ea83e106160c4412887eb10da23ce0a28db490db011471b47eb8c5e00ac10082f3232e1f2c3e787f310261fac6f48dcb09aa010c5bb8c4511e611323f5c62f087e1a7c3708e0284a300ac3f586e104a236d402380451bbe4afc6ec862f06ae465c424d1630fcd094637082f506ae1f9c27791631092094442bc85700a6011c6dd48579b82011472847eb9bd2372c17a80471d12135462280a514e1001e11c831104c200ac00392bf10ae18c48cb87cb0fd2051c3768356800f0f841ed8239064a09841ea830b028e013c103820522da0c440158203000e21b4370898f12b60bd41ab87e70fd613bc3c78849011638540de81bf1bcf4804714498f8dc2081c102916d011e1e2c3c6913f0fd2263a436cde91d120bd426a8cbe800f081c102916d000a21b400380930f161e3489f87930fd2379c6f4927f1d11379e370898f86ae0bd46ef862f297a1122003c05b040e08148b68203037a263c0d886e10d3e375471482f509aa001a4c7c05f1c3a3a5c0e593611cf921b6002895b10da25fe2488e8892b712446ef486d8dc20bd41ab87e70f2652f4073485780564afc6ec8e5b02821b841ab87e70fd613bc3c9878f109239440288e0f0c4a022c00284d301cd18961028203037a06fc0d88e228473189411c8e368e0b4a4c047423990da189411c828b299a0a8c15282850cd2) (q (ReplayFast.packedGroup 6 0x45b46dd803705e20d5c3f387e522c621bc187919699eb36d46e084d119f52dd674a847719ea199c21c8b749d2b259c4798db519ea199c00386390872081410391610d461bc4a6c824122da00a46e0804f16ea1b1c2688db7094e096474a8dc4a9b3001c67a91610de21a8c31c83e107aa52e618286c6a2c3259c4798dbd1b6a33d41f0820507aa0f6c10383251b960c54373916122da128c1828dbb05e2327a8b0cdb51b8213446298d110d22347a4b3c8f31b7a36d467a80070c720f8410283db040e0a2c14a94cd1b7e45b49a5933b1b8236dc6e284d10a3e3f5c1928dcb062a346a479c00719ea18e41028207028e23cc1458297055a53346ed8e6322da4d2c99d8e651c2239a4268851f02aa2aea479c14719ea001c31c843907c208141ea820711e6376c02e896722c24e14047878921fe210ca5c8de8a2c3259c4798ddb00ba051c102820722da458470c8de92997023c8df884292cf23cc6ed814719ea081410384910936377c6f1916d22c248cc9018e191bd2374c6ea81bf251923ce4b3843919ea199c479516199ea458400348f388ee16dc1f085b107b6081c1018b75064a23cc27653559ca21b9c9aa54c389223992946c05d251a210a5bac0070c720f8410283d5040e1a8c37886c70d2e0c1412c82410051259e0a38cf5000e18e421c83e1040a0f54103896716ea52e635186f10d8e0c14120802904b23f5a5bac02d0cce10e4102820716ea0904014804f29720174047878b0f121e3489f90ff0fee210c7448e1d09a2249c7cc8eab1d42129c9a486dd0a1152e65ba8207040a10e41208029009e00b47378e651c221b9c268934d012622940e68e25240639a25bac02d16ea399472693a31ceb44d482d4b75805a0174047878b0f12458c87f88431cb64e8c7444967828e33d43338439000e0f8410283d5040e45b4251830522c2259c02e8b7492cf081c102916d0c72259c5bace6f1c9a1b9c1788cd90dee39d24b3c02d011e1e343fb878921fe1e2c8b18207040a45b4100823b1086396c178824d12ce25945ba802900a2387434981690dba1ddc06b8508a2c31bc49224cf583f60f8410283d5040e37946e38e6b02820a5ca5c8ea719ea3a148b683051cae0b34178916114a533d6a5c8ea700ba0a5c0a0802d09a21244047878b0f1244fc87f84490bfa211c67a54b980ba0a5c0a0802d040a081c373831510861f5c3ed87e90f1e0d5c04782f10922395c8b68e84a96b052c52a4187840a0804027838903d6061a73dc2ad1cf552c69008e2ea8eb376c7378e670e6e37da9c2c02d0066377a8c4c66923112abe9c2943b14da0ccc557543b865e0cf453c538594ce2a2c1a48a7ea6db19648d553638f16458c7048e8ea4d70a8c1568e4ea3130af434a5071a312039a70cc031005a3762704c2a3274533d62718e0098b3013ca3a4b8b85161a52563c0c524d5263623b898d08fe4644749498d88ee464474241fb800e07ec23b916b131312742478dc091e70554098483781c6299a382c04f1c2a05040168e8907c208041ed83291bf6031402c8317131a31645c5898904ba33d40b4816d0eee1e2c045467b9d424a6474141fb9c3236e4158867b000e07ec0a388f31bc61bbc382943b08b63764316803129621e2c3c6878f227e1fdc43086830ca2194c6f48e090a8e4b7425084e31bbe142c284814f089616f42658837158d23ce6dc88f320e21bbc9b65071840e081447980070c8a09046dc81471c320ac421c802920e21a8c36382590dde45845325071840e0814479916d1c3219ec33c86ef20e23a0c25f84d11b3941c66dc814711e61bbc1038205048210e4014804f22da092470c82b1000e41dc70a8e892972194434186291d1641c40aa8a64a0e3191412e8259270938c692e8e2891e736e40a3867b11e641c471b8e31298538666dc82b10cf6001c36e8147296a00b470c936d298e41c615885b70b6216ac2da9275271a4d8c02e80591d2e399c8388dfca7133a049b48e50a6db00b40a382b10cf20814103916d09724db4a638e80a6db09041028201040e277c2688f3f102a276463e8bb30caa1e44014825d2712013c6a1816d1c2d38666dc80070cf652d41588679040a0804103843926da530c72a824122da00a474184bf009e277c2688e19102a2ecc6cd816f0f224e22a61c2b1271a4d8c02c8ea109c637fa9b6c0070cf636e4a5a8e3126da38daa5ec0d50ee54db633c80071b7219eca5a936d0e021b740a38e3108720ac41028207048245b4014804f20ee3a2470a865129721a0c3148e8b0e96001aa5cc02d10ba218489f878f271222940de925d29714db60a38e310562081410386f326da1e2c89f8e6122da277c74754b9840a081c711916d13be38a29b6c02d27124a9404781bd00b64974a5c4e3185624db49c693630f9e016402d878f271206f492e8e312973138c6f854b5828e1b741588de30e0a10e4a1d8dd90c5a00c4a58878f10c24e1c6ed8243296a1a0c6ef86510ca612846f48e090a8e4b72a5ac6dd05620f542d5929925d637a432786530d461bcc0c88e08a9634e5c04781bd00b652c2a1dc2b10e0a10e41028207048219148b680291bbe00ac0278dd328764e5c45281bd296349746ea543b8f161e3c89f8861124e4a649758deb1bd2194c32b86a31bda376c38390888e0b08141038de12876195402f916d1bbe) (ReplayFast.packedGroup 6 0x2634073884109a23a047328925852e4902420cde11bb6198442048f3840a081c70c916d2709210602f91ab08c20a5c15182ad103e376c6ec8ddd0f224d2c8b9808d1ba606fc6ea47dd836607ec1878857000e16dc1f0820507aa16c41038db509a237048b6830511e506ce00381fb061e215c2db82050b62081c0d98db51b861f746dd916d1b8200e423c927f09d2373c3a58dcd0c661124405919b238e36f4073c2b920d9001623c80390a12309c41380050f26039a3f5c3b705911f7618785b70b62139c1ea83e104920c1400381fb061e49e442b47058c721f720d9c00703f60c3c42b8639036611dc24287051d2e1f7637891908e0b16dc2d891ea8367051c00381fb061e215c31c8205040e06cc6f0805f0e0a0a2c14b82a31bb637648b68795270a377c36e87dc8e0b017c10282070e0a37648b693851bbe023c3c5913f24a21122382c05f000e0f841ea824900620c14047878d0fee2e2c93c8de8836707ec1878857000e0f841ea802d03660924151836f060a1c1474092790f3e3a22382c96703660a8c1ea83e104920c140a3830f29a201443f58e17054600b402f87048367259c0fd830f10ae001c2db83e107aa16c42d585b503660c1493a884105165334935917322b6388c2ad8e5f0a723372420c79f13ad06ce4b3802d028e001c0fd830f10ae0814103916d03663a04420828b0572399c02e808f0f1644fc2248633257121061038205048208044208c4516ca253c014804f04c6385c62f8175190d210614b8fb31ccd06ce016814703f60c3c42b800700be06cc40f8791011e111e145844684c33a241308dfa888f16dc2d883879fae139a0d9c05f040e08148b68967005a051c0fd830f10ae001c0d982ad011e1e2c89f83870572111a1c3c30f14ba053c2db85b1238e11842fe84e7089209868368e648367017c103820522da00b46df826103660e1c223d1c708c224947324387a696017c103820522da18e48b987950dba1bc46138e891c2a38a40df932c83674d2c6df805f040e08148b688150f22023c0468297036645cc8ad84471c52210474641b3837a08141018e11037e07347128e69070e06cc73985310cba118a223c05f1b7e18e433484468f2b19a434a4447a66e1f72130c05f040e08148b6802d1cee111c14b8e631b8a1e2c413808d1b8e203c3ca82611bf241b45c58e7c9b8f06f4103820522da39dc10184490bfa118ca5d85311c2606cc0df8e269b8b44fc7fc4447840e08148b68e77048208040478c4516ca253c3c58029227e013c13184471c2605d462f4dbf85720b0c8e38e6297171b9c2844967800e07ec187896710ad275e93c8e5a92cf0b9c2db85b111e749e42734857840a080410382031bca371c749802d028e1214218805f11e6215c1788e57048245b425c8e851766275c4ec80d50052013c70d89670f1602340de81bf2961259e89f877702d6111a42bcde51b8e3a4c0a388f300be121401682050402081c42b8e57048245b425c8e851766334c4ec8029009e098c70d8d4302da05d4046880d088d215e02f8485005a215a479c05f090a00b4102820709a23a148b68e5710af0a8c382d25127250c3e0fd830f1c850dbe2488e751c110c3e187800707c20f5431c836f0d461bc47eb82b929710dbe1878db7000e18e418786750e0a11dc42b836f0e0a373c2488e8e90df126c2488e828e0b0dbc103820508720c3c1218029000e21bc25388f30e0a1bdc6f78e7f1d460ab40e793970f164d8c89f8e8f1cc213440278f991c3d1c16479814710de129c1b7830f0e0a37bc73f82ad12ce024c0e78e4092cf259c3738eae92cf1e2c8b182ad1d1e13447048c8d05723982382c8f310de129c1b78207040a10e41878243005200ac00387051bba377c6f182ad296e1e2c89f921d0e9637aa382c8f3028e21bc253836f040e081421c830f048600a40158675000e259c7448e7722c21b9c15693970f16458c5c582b90e0a41cc5324b8b9ca24d143a58e8a92cf001c31c83e107aa13444b38ea117161b9c64682b9060a39541788ce092cf134401589670dce39f415694b70f1644fc82d8f991cb6013c70e4967800e18e41f083d50d2a0ae41828ce105e21d2c727873f1cb923ce43784a7000e36fc6e28dcf0e7e1d2c6e6486f86de001c4798db51b96370437384d110de3672479c5b10b6e13b4187814711e60ae474a82ad1c7523ce101830f06de08141f083d5060a49ac4798dd712ce06f40d851619cee073c7414967a72e1e2c8b18e3d1c1238da479c1470b6216dc27689671bae0bc4479496792ce29ba67ac5db27ad23ce93581471cb6393c7118e510dce0714268934d272d0dbe0038207040a0c3c2db83e107aa16c48b684a3060a13b41b7814711e633d48a44e95a65e048452d4db7857a44f268acd150aa933d60908a9a91e7001c18783d507c2081c102916d060a0dbc0a384a322fa14c421c82430052014401588f31bb2374c24d82a31bc6480c6ea805b02ae06fc4528b758f121e840d048f38b6216dc47984ec92cf04848a448f3a29204842518207040a45b431c867514d60bc473088578dee1a4a1b7c207040a10e4121802900a245b421f8db51b96215c37382f1249a36dc1ea83df057a36fc1c8836f197221be37b8dce861f0f8410283db040e23cc6da8dbd028a259c5ba83251b960c5432d86e719ea))) (q (ReplayFast.packedGroup 6 0x9ca709c47f08c138261028207048601fc0144def8c6e00fc6efd1b7232d3766148808e9b9b43fc1394dcb86262a0a6e3c5db0455256e242895a9b8b189c14f86829b8743e420f4dbf80fe4cba2b6c56d033638b26dec4832359312e72182991c71310e14b82b11cd52e2e3798e4a958f16dc2d884ec94530c4c52a4a139c662126424835690f34a4c43c498d890a1e7a4a1c3152516210a436c1c70a6a46a242bc0071bae04dc0a08df300da36e2130c03f0c6e21b49d141fb8c1a183c01440e780c63cf2003c0e703f6090c4eb83e1040a0f5410083df040e375c0a2800705160afc15d82b7060a098421c80290086029405680a9072231144a1848f10ae38545158a1302da29a24a1ce851cae0bc453a426184c23a1472b8e9309a200e41788637232e11e4436d135089109862db85b10b5616d4377826110da277c79f88150caa1e04719927490db3a0472886551c6618b497e400781ce07ec12189d710da263400382618906123c7404007931a21b40fd89430cde0a141888dd7028a1b24073824313ae09c40038e8104c219540328ac6800f081c10281fb0486001c014894320da375c0a284d102a222da003c86d0dde001c0fd80e70486275c4a18fd71bae05141f083d5008a0c1483b8a28931b21b400381fb01ce090c4eb89430cde3f5c1428dd7028a0f8410283d5040e10e40148045060a263451489df102a1e047198e369453011410088571b8628a4621498d8dde123c36a88571b86312a436c00703f6039c12189d712863f5c8368dd707c208141ea82071d0a134483584390052011402183051cae386c178863710d92566a6f80289287039c0fd824313ae0814100894312b20a2c15d82b7131a37646f28de91bbe377401f862d091e4a6442e916304a6460c1b28dd30086063a4c6c0e703f6250c4ac82b707aa0f8418285b70b62139c0a282b70486275c2db8205040216c41038203087200a405280ad188a13b409883111b8a29d42478b8a92b3039c0fd82430b6e08142d8820712b201146de495981ce07ec4a1898d0486275c1f083d507b60c146df802b008649fc9978311065225640a28dc5024229d26e2ce851ca23a246e19355109238ca4accde51bbe123c4ac4dc39d0a0a947284dbf8b6e08142d882071b7b00a46ddc43909cd2636173898d1b6b0114a6a498d8486275c42b898d091e37945c5c2f11cad263612189d710ae081410381b31b7a10e4014802b008625640a282f109a2395c83d8faa92b308046ec8de51bd2374c31b82a50dde194483792990a3e21746f191630952094c0ba8b62928716dc07381fb000e16c431c82bf0cd2256427348579286377a002c4d10009210637b86948fbb38dc1508e3a83f7039c00383e107aa0f6c103820310820c140fd8dbb0fba0c9493f813110ae0a2ca6486391d522566255869890af04cc42b8b8b1bad215e6da89588fbb07ec00380e710820f541f0830510ae26343ee4dbd8b6e16c42d585b51bc20bc493a4dbb83f6215c1ea83e110820c1407380071b7626344534dbb8fba229e71c83151c8d1f762db85b10b5616d42718de124ea3a4c1788e330dde1f3c40989df1d023a744eb86f312e107ee1ea83e110820c140738007114e1f747029279299223cc1788c5f1c661f3c40981fb13be538a0fdc1450c86011c4eb88a303f602cc22b4c5f9c020c4c73548f39c9a0c4c6fa47dd914e0f6c1f0832307aa210418282010fba255c47880e313011f76453814507b60f84191885707aa210418280e7000e081410389d711e61f740148c5f299236d41788e51091e395a6daca67014a30ea62fc5b70b6225924ebc205040e10dc023802891e7229c0a283db07c20c8c42b83d510820c1407380070b6e081410085b1040e1f7401488f32992259693c84ec91e728a462280a518a1229e1f0885707aa210418280e7000e16dc10285b1040e37846ed8dd11bb210e414684ed114e00a40238ddf11e649e43ba8de4914f0f6c1f083231bb6374409f831302a2229a479cddf24f2123c6f2485790ae116c1ea83e110820c14073800711e649fc4c689d712ca120c23c8e8492cb53240a2820112ca28a462280a5264a38f2622cab1146a038c5374a29815a029c5148a5d01c6294a4b2d4c9028a081410389650051275ea648145040a081c023802913ae25964b28e3705e207ec05988a292cb25945c5c2f11c6d275e23b92e4931b001c1ea83e110820c1493c48f39bb6376414688f292cf0dcc9c348f3840a081c4798ddf0c86011c22b802908ee187488286c71bd21bcc6f748f38cc211e48828de924f237943778fb490af0f541f08841060a001c21b80150c1a186c36386dd10ae377c6ed94dd08f219848828de924f23ed46f2485790ae186c1ea83e110820c14003860d0d8e039c1ed940711e5250e1788e5091e7186c30686c7086e116c2db85b1040e080c09884e724f21bcca648e8f09a211e44ec80b3129d215e2db845b2389210610382050482039c02280290fba375c103820504820114014916d1c7a05142688479116e2764059894f1c720a6414a8e431c7612cc9a58e411c1a147c4f547dd887238fa187c3e107b6081c101813109c60c920fdc205040e25044a180288367116c93f40e7800e07ec18788570c7216dc1f0820507aa16c410381b30fba051c47984e709d21bc493c830522da) (q (ReplayFast.packedGroup 6 0x42472288bf1ca238546fd862d00b2023c3c5878f22c62184129868306ea194c3288e8b1d1a1f7474448bf8dde051c02580490872020c0848e45040229940a980fd05ce2e2c3c5878f22c6218441f929925d6383c3298927117d2e2e04780591be5299610188150f22023c049805900b606f49008df092b705c412948bf9cb6397c72e87dd8d461c1c320908884ef051c0c38629009200344418845021209dc047809300ba016c0de8e111c4a49740e68e6884ef061c3148049009a004c441884504ee1e3c430878b227e10e40848e451cca1f7470886ef0d4619b449392eb1ce2194c3208e730e0e188a13bc1090f1243fc13b4629908a10e47048883030e0424100820701fe474417381330c5220fc3e7878f011e214602e8e388c5347440998e45040e080407f830105ce10e470481091c9a1bbc02e8943011e396c3c490ff10a218a2441c8450872061c0418e45005600cc018802f1c1245a4441462989c618a2441ce511c2a19141c3830104de0e241684845830e391493f8845005600cc0188201040e03fc18091691ca121164418109028e21143c5933e908b051c0848e450b6e08042d885ab0b6a081c8b180ff05ce0c0441f884524e9220e72286a31106012c006810905ce03c445f9163107e38da45fc8bf10324a8471f48bf840e080c02f805d00b2399c6fe83210261220e0258049009a0424100820301fa04cc441878b011e024c02f805b037a48047154883821239148b188831c2a4e2472886dd0c5a094c36383750c823a2a441d163227e0424722862b0896211470b8e53124e094c74c836502e21904049871d0d8e1e3c38386dd10c23a6c32992ea908b0424a63479f85ce03fa314c201040e37d4301c30101fd061e08480070c062e2c03b8187189618a46ed8e670f3e39ba314c109000e2e2c03b81870c06312c45f807500ae215c32b895b270a00b40178de11baa21146f48dd324c2220c3148ddd252a37aa4adc00700ae215c084808f0f1243fc8c583150212195c42b91ab1d2d22fe003805710ae37947358ea7005a532a0c3c007171601dc301885712b6061c7498de51cd600b449241879716256c0038057001a215c08481870fb61e3c0478093005a00bc0de92831ba5061e08486031716373c4ad81871c8a1a8c003807500ee006c00e885707aa16ac45f8655235600b4422866b1a2a064245fc1090c062e2c003807500ee399c8ff8e2a830f001c03a807700ae0c4408c81871d26399c6eb918a830f001c02b88570862061c6f28e6b005a198499e4187800e015c42b80830402375c8c58ddb1c4a4e34377802d1c9a299445f8a3d1572023c16884bd0f121e340c387e91c220d5c0ab94bc9baf001c02b88570fb61e3c6eb808e908b37946ea8ddb1bda122c4224dcf9b9e375e0168dd69b9f215c0038603171601dc72286f31d3a373c24289251cd5373e32a848b10ae04248d54dcd8c56112268ac6a30de61b6a625c485093a3a4a621cdf524ae396a5c5d06b0c07215c0038083021239141f083db00fe01e4191860323860b340a78ac714aa2e2c529833314c91f767358e6f25323992301c083000e01fc30182d100f201f402b800d10ae1f7423b80830212391462192e51311310e6f28e2f1cd6317c016849b1b9a3a7c3c48187114a386a3eec07900fe015c08487dd1bca38047358c5f1c3d1f7603c807d00fe015c0848c431bee37c46e8802d0fba023a621c07f0212310c3c490ff25de38e2621d2a51bad1f763c490ff23fd180e003807900fe215c04181090c06317c24e807908d6053c52d460387b6001c03c83e100fe0c8c42b808329690426722828b0212312c62187dd070e001c03f828b0212312c3ee8387000e310c03b8c4b0b6e16c427886a302120a2c1ef85b5188619bc68a937505620a8c7498e011c5e395c218805f027619141c380071bca0074006802d018a422413683890716386c38881bf02ae4aac188810b0f321e6c3bb881b0f1a180c709808d1d0a36d623b91649a2b0ac473d41098b6e16c47528db51a2a0a2c1c380070c72042434c936b08d612da6dac28b0c7216dc2d88fd70d32129c273438780960e1a68ac109051653343348d151082373a68ac109299a0a2c15186691cc2210631c8840801300240d04c4b821236e23eece370556390a223c1db016d0e1e322830104d504261c38e3900e2042414580071b6a1f721c3c109052a38ea084c28b021207b4725844722b646340f685b103c216d48ad85550b6e4bb41c34447821207840f6828b0b6216d42238c4b0c7212ac68a92ec888f111c6254e758292001a725c28b00da01c40398c4b0b6216dc7254109851616dc2d881091cfe01b4038807300de389414c8e749cff04241028203036238826dac3011b6939d67178e4b9fae13c2084c1091c5b0034020800683f7081410381fa93af0814103861b0c3a00a2084ce7513ae392c0c9828b0b6216d405e80b7000e052473f94c9095612cc2a992831c5a0a340844e7f8b6e08142d88207048625624ebce4b051639d405e89d70486533a73ac5b70b62464a725c28b0b6e16c4322826b0602392a731c5b70b62392e8c980069c5b16d42d881930aa639a47338e651c2214d428f81c316791fe6406929c844b088c11287f882ef18d41ba81769c3f387c9524e2785864cea711c297062607149ce8e1fa37e) (ReplayFast.packedGroup 6 0x16c42da807300e2028404f806d00de154c2b691d110ad15b61ed83e10646080c52a8a11147e29840cd8814830f042413b8603000e215c1ed807107c201b4191856d030e01cc2d885b500de154c1018c5f0e0a205452d809d1569205671283131be11c1624184991d2115b603985b10b6a01bc2a98203150229545438a43013a15b450a41878c06001c722870500e6061a301ce2d23a10dd631b8602861f18dc01f837484ef0c3c13b8e2d00e6001c8e88277061e01cc25484391c5a081c1028029000e391422a88150b6e16c40a484ed0e0a390a40ace3d091e269a3cfc0b9017607b4165430f84ee38b4731830f23a1180e01f886e861f16dc2d8830e86eb249c1ba92f4861f0524274427780ae36e20d9c03f0c6e465a0c3c5b70b6201b427840579c8a061c02b84770e0a49fc0c38e450b6e16c40d9800700f2285c27641b380ae11dc7228455087209dc70483e1040a0f6c10381b300f2138ca61897f00520c9418a89788367015c23b8e45030e199c31c8e6d158d015e02b81b31c7d015e40a8277030e042472284391c12496402b879f061e04cc4288e3d087238241038205005209043018033011e1e2487f884309c62592301c6031cc91e7e21c82771c121e7c02e80591bed1e7e1ed843904ee38241f08323028e081c1028057005209048f48815030e391492c810911061bc43cf8dfb1cca3944189803112fa023c233878921fe4adc7af865f1d191e7e0848277087238240c38e450482180c019808f0f1243fc33386390402081c07f82e70d2637bc23388f304ea197c3968e5e8c070804103879f1c99015e40a81871c8a496421c82771c120424100820700ae285c3018882942f199c31c86f108d61a4a441c1471106259610082071cb63a243cfc79f1bdd220e10082070dce1e7c4a18e4d1bde399240ace45030e16dc2d88007102a01e444191c312c9205608481b3000e215c02b8e45030e3784016808f0f1243fc83580771cce210c40a8e96910709dc003885700ae007472281870c72020c1f083db1c1201f403c93310646053c9c28b8b1106376c6ea8dd11c463772441ca171106399250bcb75142e38a45328df0971739141618fd7158d2dd673b8df914cb13446e54a179c4637ec441c4d1153906ce13b8187040a08040d9802d005e220c9c28e191ba648cc9a58de31bba063c1c7873f1bd5220e722818704ee06cc01880330c72220c22c8e509107391413b8201040e180a0d9c8830365262615c8386910709dc4418e45030e1bc433191d11c8a1a8c22d85b70b621b6c09084e8914f00748e4488388b639140c380071106205635186f10cc62052441c05f0212215c0478789233643fc72281870c72220c4538669235617f432c8de92726310c15c86950dee3aba453c45b28ea38149ca488380be215c047878921fe001c03b8e47108638e240ac5b70b62205436d486f889244d48cb4815825a13a23c0c8830396484c3e7427784ee49fc0c387810cd209dc72285b70b62205419084e88f031e0413b800d000e012c0268e45030e04241f0820107b639947268e6700be11fc93f8663102a0c8c09081471bde0b9c07e478180ba09dc0158e45030e04243c0927f0cc62054188886f114e3a6c32f81472679229e330926290df39140848277030e1e0493f8663002618e400a86a30c4600340038049009a00ac383814700ba023c492878b1d02385ca628e988f030034003804d092212147404277801a001c02681871c8a0f841ed866704ee09c43c084a71d0e0c9443784911c7921be13888a719f11e0602e866700960124026802b0026003400a8e450c72042443787811312383c0a3808f1bde1e2417390ff108649e470e4989809a21bc02e804b0056042472289890f161e2489f90ff1086051c50b93811caa3a846f782e724f1285e02581091c8a17f431b82751cb60c4440a4989828e023a40ac6a30fbb1bc436d478190de01740848e451c2a39447418781028e4a74946937d0f123a2474590ff0d46188c3838e8d0cbe211c2718dfa84ef051c7228187001a001c0698049009609dc71c87dd009a00ac08488151b6e26240e680930f1644fc8b18a171cee4d6c7274a17801a001c026804b0056391450b8e51124e39743a58e60942f04247228883268a38d24c4ce831caa39e445fc6372735220e31b931e908b211450b816f145d21160ba8171141d20560068007009238323eec6670c7216dc1ea85b107be129c74387dd09da0e4408191490242051c1018201146a292c54885db08260fbc11587bf0f66083c2e28ab284ef124413b47dd857a4cea13bc00d000e01240268e150f02051c13b4781839a1e047414277801a001c02680491c2a061c23b802b021221bc8b88531240638a402d88a502ae2dd20c3c0831c8a061c13b847708aa26247214781837a06fc718427784ee390a33dc6430c53013422c46258276023a13bc845030e04244418629001a0134024804b04ee051c37787dd09c622fc315862525324bac72d8e1d0ca64e6c7568e7d23be0c4433d880f102a1fa43c8878106b2024c129841d037a457a33dd299124e20247558e070cf51896006820310ba218489f91630f1e112c047809300b606f431292011c1518964ad8624917f080c7288e150c5a3a24328868310c21e3c04988a5037a379a3eec6ef009a051c02580490872))))) (q (q (q (ReplayFast.packedGroup 6 0x498468052a78a3216e2930cd7b24c2304a952d2a5054e0a6c7e452a59d760a3c75c5295a52a0a7414d8ec4a52b3f941598ebaa51b10449fe528ba10a3b94153904ea36f179c11991b721f549862079260a5071464a56527f80820c123b3c71f0ecd49d61328964a4d720b43d45269882e108a931c071249d43d687a8e14a3bf0b4c165807123bd49863658e7721ea514292ecd7b0cfa359a71bc2d922a51b063608e36a2a710648a952598b06076291cd4092471495e955940922920a04a2c807b255949460068280a48f4b6c2a95241a5564524140807b0aad48e68a4945909d5487e1e18ffca43b0f741cc4e6da8e639b2909c38b060d39b673691ff868e33128a9c6d522a5457e38f8dca9cdb10341a6915f073a0edc5b583eb083e20043d98e6ca2bf0d4c6bd834d081a04cc8af8b6b19160fac47987b310023cfc20f51ed87ae0d748f5cfb321f547a63b88ffca3a31b0c4be51c9841e17146b951c58b6e1ab2723c3fb1c8e0e428e1c257061146de0d18fb2a35b1d7ca4d91a985c23a42746ce8d0aa5464e2c5919188ce12da8c6c3ff27e1462e02680f6a2fb1d34888949aa2db44440c851618b8a39d28afc3ff04ae1b0c8aed1d712fa456e0c18390a2770fac47951379ca6224a89ac46709d544360d5846d0aad442e87a8228a1f3091c747507ba8a245746e35073835221ba82dc2dd07c539de2ed8e769ff31b2437e45ff834e17fa7dac06d01753ece09591ec9f5f103c1154fad825a487a094c20506ba4422091c12902453eae1318183072d3ea6165807105a53d7e7a194591fbd16be2d78e4e9e7f0eb46374f3d974a23cc6b74eaf84c6474a756cea51ff93aae8f0800d0e5d3aa603d82849d4f05f40c280289d4b0ebc58d4ea38e261d12577c3ad075e2bba750c6a3060d3a7e19d83531a4d275e337824310ae188c16e83e3061a01244eb4e9d87ba0f4c1c94123824600a212fc25f016a0b4a74dc17b00513a6621d94be9d2f2c6c6bb819b18253a561af87109d270e4c1ca804f04d51eb63d688049d23131c3564e8f86ba00a2746c5b309cd3a2e1928e8106513a262058c129d0b0cec1a38ca69d0710246804e8180ee493a73fc21d043601243974e7d8786095c1664e7b88b212fa73cc35f07c539de082822a9ceb2f044798dac8e5b182c303872c9ce70d7c1cc4e719c8e0e62737c3e322320b743114dbb887636ea72fc3fb1cbd39b664588f316d539ae00f81b69cd30d3419d8c569ccf01c41404e6585b20fec02b910b0609398e06682e49cc3098c1844e5f860e39761bd83e29cb70fec19d83531cae349c12b8e349caf0d341a98c969cab0ebc7fe4e53900e107a728c25712fa0e42727c2dd0d59393612f82d29c9737a41358045097d391e1ee830c9c871b4436986229c7f09241694e3d87fa086a71dc25705a538e62f184ec9c6f0fec1328e3585b20c1a718cc4327ed38be24e935c984f11e4613485188fa2142711c2972519371602e8e229b7b04fc6de459d8cae3712195c59d065538b602e8fae9c5712247d44e29854a4e32712c03f254d387e14c92ce9c3b19549944e1b85724cca70cc48f1e7d1dd624787749c2f191c2284e15882250424bfc5d112fd384e19d943a86df00c41b74e1180be384a707c11928fd229601788a49c170ff49f94e0987de4f42703c3fb27d9381601d937e9c030aac9b44dff806e416a6fec03d25d137ee2be92f09bf3018c7af435b847e0d6a16bc23d05ad375e1f88dd69b97176c6e54df7807e4d1a68ac66b1a2937d603e925c84d319241344927807a249a6f9c401276137c6028936e9bdb01f49af4deb85324bba67cc41725611b863708659062e1a7c367486f8bce33e240ac64510dd0e0e1c188148b63191c2d84de980a649a26f3c3f9288137962e6947a9bc70b149d04de180fe45f26edc41321ee43cc6ed4ddd882e524a6edc5db1b9608a438f81930aa9375e2e394b29bab171c20f91152965374e2e083ef0b0217b489d94a89ba3459422a83049b9f0874a5380fa9b97104c3b14db78b8a5212479c5c711e533e620c812f046d317e2e985ec98971004a054c4381e651225e7c84b0bd92e2e2e885c10bd910b6216822896eb0f6455ac3cf060d2a1e2ec819b0451053608f814c94cb1dac89b4a618bce285e08f90fa934f17b48bb876292ff157c886497d87ba0f4412b830692cb0fec9e5839292b301dc8ef48f381b6083a441c5731afd21be025830104dd215e32092be90a300cc315865510a202443c58789227e466c225856108c5214632a80330c5615ec2b78fad08950a261448232842701241099247247120560ae93768e0b01748c54603a2c646c22d8c05108b115b6037815b03b606da23dc5470e55028695a827480af015c0508db884ef0ee416440a1814209dc1edc06d1ce909de72282770ada0f6c039906a87b711dc71685b7040a16c42d58207000e11542f9847b0872382401484ed1c7a0f6c1f08323091e123474f8dff1cd21bc4189898709fe262a23dce3d1c8211ec71f456d814238b413b81090b6e08142d882070ada180c4ac8df307b6090ca55897d062638e2301ce2d0b6e08142d88207016625641ed82432956251471c83131be515b61f085b107b616d41018073013601c40378099012e0c8c2a98c51179e2052050ce2d0142061e8e880068143061c71682770212) (q (ReplayFast.packedGroup 6 0x3cf283dd0f721e641ea437c19310dd2fa60848b7d1cea0fd4101841505b20f8ca3d83f50d861dac71a875904b62fa273ace75174947261f394d09ceb34048e484111cee1efc3d981091cea34ca8e4d1c9182539d61f794b51ce94726a6c91c91ab953ae40087b329d32e94a5a8d72a9cf119c25e54e58d860c1aa71c7b329692f060b88bc0a9c30e8488a8e08a9bf090412182caa9b32df468094d90ed60cfc6bd54dd831605bc7bb54db808203e2a6cc41729ab0fd421454d1881a0c72a67c7ff299743cc9fe4b7d998a2df41a38d5c9a9f05bc6a74d278d221c0a65bc88d27f92df65be876b069635ea653c7070e512df69ec8b7c99231c5c6484be98e161c725becd2729922df45f48ca7081e042465b83ef1cee1efc3d988f319bd53261988d00a98f14442934d279d0a349c66254c58e0e52643944d279a4e530e20b8a649a4f0cc41a58d26a71b4e343da431d8746107a066c31d019952e632294b8a97f1b2441854bd8c7e09b2a5dd0f71b8d52e6022826ca96f18fc18454b587de17140ba820ca0f7104c83d54b38f66083294fc053253d0e7e699839f1ab952c6185830726bb012c98c5325a64a4d7462b53f3809601241c84b3981fa3caa084cb39021247fe8ff8d5ca2bb3a248ae8ba496732ce408494a927e60ecc90954a9882a2992a3dcd7b09fa35baa3ac1bb03e151562f39110a8831a4416946a58d4a13c2a1dc00d0311504602182c8a817005c00680faa2b709748ad54078bb6104c1144dc78826371a9fbc68508d212e26d0d389008a0e4259fc4771bed2cc659885830af63682598cb3f0aee2cc28cad20123293a967528d5ca7e72ce49f8c3f323954fb673c8622a7cb03ec10f53d78c7e18ec1cb53d188ce491e2f19246a7971b240818326a76351541935137a26e1d929d7c2df28950c96122824306494e261c8938904d51b6636b86d90c454e8e3649450910f221c19353a1a31e01ec191539b8092012c1cb5213a42631241a58c96a4270d0c1a88ce8a31f484c1944db78b5213246e74b399b6e042459c46aba31e3792066c0cd0d55141e982850696732ce41d98e849b6315ec6d853958d221c026dbcdb7272920e641c853aa70b14542dc4db79b6e4e128f5c5e7222247aa9c2d385272b04247425385a70a1dac93053938f824e363d581d2a4d313b427584c727c927d64f889f5005136de6db83fd24d14e261c8864907294e1e38f855aa70b04240608e84a3db179c8f645a18b421492742ce85270a34322b1c16728c110b62ec856308593a4e1c986451d2536de0848db716fa0cc45c4538586760cc4667536791221f0c54352e9a1e6372a94ac691097d477603a81b0810b0ec404281d89d1701b405b4db79b6e042494a8e8b23ba357420480d91d4a457294ac1091d0a333a8eece851a193ea62e28fa8a1df133c6fb4fa982de15ec2974ee1882e43ea0e8c08303a13ab620b90ee9b6f0fcc9348ee11a022e942088db70f623ab46094db787e236dc73a4ee1821233123c2c78511213b3620b911a819f033c263936685533b6c76682a91dc13ab687b8e769b334a5475e8fdf053e3fca59ccb3906620cdc6244b3998ae0d0c6534109967236646f2810907f617343af8e6d8d861dc272dc0ed1f5200a26cccb39231e0fec8ee82571b3238d43a581091aba39b47564d999b32396c8e4c33b1a01396e59c8e5b231f0e34a304e5b8d86396a59ccb39231e1b0c74fc3531af536660848e9f1b3145761f5841f10021ecc8e44b3987f6477412b8e351671396e1fd91dd04ae0c1c1ec92e89673463c72d8e83073a45745d283eb1672445688a841e9cb7463c09991dd1cb6095c1fd91d123860e4402491d6a2bb0424736915d0d8636666cc84fd1b1545768ee8133076e095c1fd915ca66f4ebc0ec51618b8a4cda59cc3eb22c22ce272bd1e1001a474a63dce5718f60d446cc537f8b9a51841c6875ea6c7069c8304b3987d639d410688f302de2ce299ec5c507d64cde0b7820ca4271b649278322a3bb463c1a68c6ea31f04246ae4e8b9cda3572593c3dd07020c1a577caef18f60ec45934e699cd231ec19b8d0c82130fec08483b31d16108a884c8a722b13a2e1d983fb07ae0f649f880c0821331bc9b19213082a0b6472f86bd0d8a1abc9f5876b021244241bd835f1d1646848c791989d174d8c909841505b2397c35781091cca4fac3b583b502660c948ee8e8b00ee4ca499e80851635397e1fd8e5f060e16ac1c5875ea42731bc909935c86f70fec1bd9336a42729949b183d90842484c361935ca6fb11649b5804d0609484e1fd92130eb14d8e88f93629d170b64334937d1d1549fe1fd826324fd4df61fd91a11fae0994183536f802a009c0c4536387f649a49b1536987f61c6c3628758a6c750bc930535f802e0a029aec33706a2349a9adc0ed01a14d5614a8edca69b3ecc83053478e4a33d299fc46909d51aee35d877b9d22188a16bc2d70ef510b6288842ca217104c2ed910b28a14cf67629109054a0dec75c533b8e4a35da99bc2fd07c54cce07c8304a66308cc03a90faa65f0fec0c280f5042d4cb605b93290086085a994c041016d4c9619f8337192d4c7e3438622a5fb46048f0830aa5eb119c978c5e309cd4bbe1ee8304a5d30fec2118d5ca59f010405c4e8d8bc63a3295cc06d256a02da95bc06d01764ad60078130a4c3) (ReplayFast.packedGroup 6 0x4084aa28491062a2fc2aadd01d2ab6194481052a5a54a3af41518fcaaaeb07e40fb817b037555ce7f1901d1e8e1dd480049db8afa15cc4ed53638afa159c2b98d9ea39b02cc0a94e9b80923a6a3f5d3630fd603fa0cacdfb036a403c800901d1f3e4094761847d032a4732ab8c243059155be90c81550cf612e2ab2c7b31bad54fe348953f229212f29e6c3fb2799499693284e6a7af18ec31f860f27ae5594ab58154aadb057c433556b80863a6c05e556986ba0e62aa4cfe3201e400476184912a91559e0218398aacb4e6c4b280fe8c53055431484b6aac740847f18fd1201e0a34882554980660a5c8d5554398120eb45e54c27a0023f8c8078f2100d6309aa8cd5452a8552bea8c9540a86b548480f82f31fa1415e36695429d67220caa494af0ae60cd452f41438272050a59ec581167904e609c813d1d65412e03980450175050e78781431d6d3ed607e917f2a5a29d276ac5d50f7a08a211cc6f70cce1a6423b84a71e8e407c79082392001397606e80d916a52cf62b38b3c9bd301147da4385870a3972465c1f1071207da154c58111950a766f49435097d0a4e76a829d20960a4c15582a8853b3b54159829d0551412e767829f20893b5676a904b051e0a9c154504ba1060a447754ed5a0ae412c14d8ed4aac3060c0bd8fb2aabf14042798a5ca0eb41d4aaf829305563b7aaafced3053e412283ad0751e060a44845555d8b0215f45764e7187f601340288e70aa1f290ca87555ba03a400470c8f20aab305140a38eb2aaaf0edc15d8591097d55561ee83d30731554e2b385731b1d554623a86130a31553e0bd81831f5948768eb8309060e012490e554d8352162c2a94a75a03e3c8480082f514e954e6a8b9538978f0d1c5e3554b95060cbc538550daa1a0cbca57550d8afa29ba61dcc3b2a193a3e88c8e8f07c53f9e18b83131fcd552619d834d0ae63152a96cac108ce2ace2b9857d1565543e5ef8bef06622922a86d50f2a1a54b4620550f993a313c1a18a7e987730eca8755478d16116256fc5810ae62b7aaa2d5450d991fae12b87eaaa8b545c2078cf6aa87546caa0cbcd17de0cb45ef553f8d220b349b584be9487290c5ec833b1481290e1978347148554f62b98a4eaa772f345ef8343149154e65208341147d54de54c953589f6355aa8fc5812a3d2bc664f857f15e154ce6e1822aaa63103c366552f8a0213ec68848838afa220a63ec4fb18f954b6196833114b154ae2b98a72aa5315cc6155527aa2e0d1c51f5525aa4a32eca8b834d148154961a083431531548e0798154aa433f8c7619001203e3f4414b8491099e0dd2a8fc573164554762b38af8aa37545ca8cd51917920cbc5e35519866a0d045ec55178baa102ca4455158b6613c2a89c3ab14ad2cf62b98b3caa1f543c533834114a930ee1a3833b069a30eaa88c69122e9535e23394d69cd7005c735550f865e0cd4529550d866e0cb4536550b823e5252a84c61f0c1a1c72a83c0af02a502566f280952855484e6bd92132a0e4fac19c8d00aa0f484c6bd83451989484e9098c6ea9d3526436d525d8ade066c9c98a86a42734cc06095091af6484c6f2942b27d2510a909ca1724260ee45d28c1316360fbc2099507024253a420a93671aee176c1ce87b10f6a43dc879907b0f0608a4a288dcb05aa064c364871f0fea0c9c95682b5057a119c6b3925d0b0641fc1b68748aa0f176c6808e15111a1ecca834a178bce105c50b550985c22a8aa83cba5163635bc2e38e08aa0b1ec470453aba3ee4eac10b516d840217348b6478180661e02a81c0910f92465a453d4f1114e188a95ac06d256a02e28eed3c523b90e7e1cf8c6eaa0303d40bf8216a9ff0efc7fe5319a63209b43228758a86b011405b53c5803e006409848a7914e008c09853bf89c612d29dac2cb059202d4349470d82c21c329b1c3b704ba02a4164470d8e1a0d8a096c12d064d4c961f785c5277d484e0fe81ff16b131ee9e2874685c3484c1708c7aa427484c17093eb264949860bc9460a4b3087c9b983049cef104473b4bc182da2f0291dc24b1fb9484e17092129d3f4ed4a1a875896fb3c6c8fb8fca8fc3186436342e185163a7c170436b88e20202170c2e106d635721e5cfb326c600a21bbc17128f10dae0848d3316fa0fdca7b8de528561b0ca6492611b4e304c1ce86af0d8649843898cc5163635bc1f694ff0f7e1f043f087ef0f561b541b5837702e235ca1b5c0dd07da0f2c17c836b272a2c6c6b3923b24b153fe6e381030daa53e619382bd0e0153261dc942ea4c35324662523b9636021c6b342e1a9f20b846ae4f3d820613aa170cb7d28563794202810905c21af493086410402105416c91191e7a0f8c385862304fa1b6489242e19bca50ac20285cd24c2105408481330c82080436386a305c248ec194838326ee087c008872ea9fb131c363536788264d9c9fe54fba8c2529c0c654f996fa3574a7bc3f7165d3cf679e94f588060f8aa79c6470e394c7e346931ea9e3008400d8130a9df19e404182cc8e1f1c3c28a836296fb2df463754eb8d8652c43ac4b7d82122df4a768d5d1a6610341f394eb083d53b669983a31ab94b2e2d292caa26f103489b54d98a2e1c42a3dc1451e353cf630f802706c539d600f801101f12fa600f80f896fb39d45be8be9174a10540848d3305b20fbc609907b0f62))) (q (ReplayFast.packedGroup 6 0x560e18d9582ab370fac10795998f662004acbc40d083d564631386b4ab0717a42cb86fd22ea55e476181472a9d55e6aaf8ab2aa7716fc2de8d86978f16fc2de8d1a917354ec45c834d2af122e65e38a3e916322c42b888b88b3b3b0c80e849d0b3954e6acb9538aa9f4004761901f0922133c5585539ab3213cc5259517154d2b06357805694a74bac8968dcc948717a418d8a532a722da4a39876b076e556c07e94550206556452195830aba2b040fc843b2a9d560e2e995829487290c20986cd2a1b54344414b69876e556c2f38dbb2b222da40f781a90b1d4c2e28a930a96e7566c5b9833b16d9566e1a3833117015666abd8a4cab2f140427d957b18452b06a9692f1158156562df85bd15752d8e2be8b6294bf515452f559387fe08042e683e306fe1d7aa9cca530ed60c6ca39945501fa556452fd539110654ac2b9834114bd54e60818c3b025e54e4a9b55918bce36ecab0555f8a0213ec2b98d9a98fb557c63e8a5aab1f459422887790c8e0e5a845d08b055a0abc781508b9dd20ac48524a538636294c2f4859707fe563caab4a53ab22422c2f4831b0b2e040c07e955915661dac7f88ec318760ab40978a52ab230ff4ac7c5cd1cfd5446a88916b0df956362798a9c9d6b051c0a28eb4a11717a4845831b0b2e19dcaabc0fd2aae55645595557988a03f437b951114e95226aa58aa8a62f13ec2808d9b0aea2caa845c76b07852bc614b82b121150cde19b834315e146be76190211fc6051c02e8315052e196c8d74e0b87fe4dfa33bd129294e1cba18dc6770d22562418d4b69aac207e22ced01d1d86407c7f18fd10c4e167401893168ffb1ff4402431b8cee1a4418d84bd0aba12e421b86fd0bd20ffcac2874b002609745b4804d00a20b4c1668399073a0edc1af8591293a178c97a95590ce616cc2ad819328aa174c51885ed109e1eac50c8a9f02de074a18dc6770d2217a4705831aa3df10548a44e0b87660b4c16883f326d612fc90c911d22910c6e2f486770d221bf426d84e108ce47bc21c86af00ae040c1ff95850ea21d2c25f872f254e157490c83b72ab60b4470583952ac2553c18d955907c6101c52185d5291251562e093038b7e16f45db4a43948629228f7c6af00ae097416982cd2aae01441ff87510e964a9c1cc4e7180a639c2725c5670ae630c233bd1ef0cee392c36186fd07f61b0c8ed875f0e321c6c3428b272606474c1fd830b26220f641f082dd1cde5154453530387f6476c3af8b270e321c6c2f4820108b212dc71e9107071e164418385e307b24c0a593c3fb164d562e2df95258b7a27aa981cdbb1cdd47be33b8e4b23b647bc25c83ff2b0a1d7c38d8458a3df19dca928e4b0dee1a14345876b23de55648ed8459096e1574981810307fe1d7cac59577235222aca4d889f117622dc2e984130b865222ac5c12f2aed54961fe86771c96476c397821c93fb159c2b989fc8cef19dca9295898d861bf2aa2c5d3276717b49d9884e8cef392c5b48013001a0054a9284b9009a0144029876b0cee0e5c3a586fc8cef0ffc25e855d0dfa55643a5839907ae0f741af83c3293a162c3958677050204bc51885c10ba617b4425884d20f61eccaa255259c96476c37b86852a4a46a492655838bda212c42690f70f66371caa25525a3b6003c2f390df249b004c00a904987fe3a4ea4d875e96d3476c0c28e3c96bb2d749468b68934f174c4d34e4b8ed6392cac1904908ce138426d83ff249a1bf435786c30d7e1d443a5805704d64a9c7498459073207ac25f524d8dee129c926807923a6001c1ff84392a4a5564a968a7526224bf2a92d1d3025e0494a9288cb2aed54962ff822d2231392eac1846700f200440c18e4b076a446c0f784170375392eac181832092119c27084db02060ffcac486fd0d5e1b0c35f87510e96015c07e92a70732392c2ae8c3b025e556452995252a4f17042de8a3894a729745298a590b7e549aac4d58303060044233846900f210e437b84a703f207c40dd812f045a30ecac3c01304c6397c16e949b27994a9e1ae92a6ab07138426d846708ee17a490c8b3d1d86051cac195812afd561635f8458ab034934ac080332001560e761814707fe390423b80110056560437e84bf0ea21d2c0288053254e0e62ac0c6dd0dee493480f9001131f133c317898ea54f0d7c9535049a8e617a490c9048aafb0ff487c8395072609047535049aafa4124abfc6fd22d212fa824c46709c2136c37b957e9da7412476f828d1da541261518297209155fe1fe946d0b9a05f471e557d8bd248640c283fd2afa1bf425f867b042d55f600883fd08ce138426d86f728db0804ab885cd28da1d7aabdc4130d9955c610085cd0b710b3e1208243059d225645683af11295516aa28a40851319cc9518288aab70904ab85545944e375c5264c4581fa3b0c790901d2ab2127462253f3a7e603faaa0cbdf1bae2d3a7afc3c31b935514aa18ebd1fee3d7c14b8dc8aa3719149cf530b86ba4c2a629d01d1fc60a64aad47bda0423b0c80f8fe320020a5c18a84cf18a5089ea8d95410baa1ef4113498d9fde3af47fb898d1e3555e652083412a75003e007800d026155de1848c3a98e713ec6be4c5198a231cc1a683371a0931ce55383351501314652d8c51067631ca737c3fb1cdd2b46abb857f0ae22b42abbc58115992fc676190011fc6) (q (ReplayFast.packedGroup 6 0x13ac3338143047207dc03e84390dee07e40c0817b03060cdc35684751c721324ac780fd005222c453a46ad88ee1a44a9695811d8516b62d695148c4f01f423a459d8baa1ec487b813f04550a76123859c82870a74abc829d02861bd437982390636422cac786ad05a63114159c5cd28c20e3cad4429d82861b5437a86f304721b741b284bd22920b4414e414385660c6c59e84eb2a5a11bc233814301fa0ff431346ada03a3b0c7a39001092e04ec52d42b384720c6c36e84eb158e0aca313d2cb043a13ac6db940b05c738e423a42b38ef608e418d901d1d863d1c7f8849d027a0acc44a82e3154e0ebc50e42e39e8e3b0c02c901d09d610e4965933f08d612fc171874b11410b8e81083ff2b52407ca4d8627098e1ab471782e31e42290c8c54e1f94b20ebc508477b863613ac11c86dd0dee199c3bd8ac7883a0fcc21191ef235d1dee275843925960ffc7a383371fe2408418b8895235a28541d78a7e8b3b0f741af877a866f04fc0a38eb684730c6c11c833725821dac36a86f50de60ffcad4937f07161c6c38c91092b450cde11c86d50dea1bcc18d86dd06ca2b1c20e83b50766502414e8337203a3d1c7f1813f1c3d0cdea9683372ab90a76233846b053a2cf42ce4ac78472136426f86d10da61b5437a86f307fe27f49bf80fd188a5564a9649fd88ce12fca3680fd2a7e4dacabb4239863613ac11c86f708720c6c3a588a12af24074761849d028e2a6a450d33f1ce612fa11cc23906361bf41ff937f22ea3ed211cc31b0dfa128c450838d0472169471e8fb484731bf4251868b0d220c6c99f8467158e13b42d484c725fa3abc4fe8eb50471228618d88a11c9b1694ad448a189da16a4ad4454f9c9a153c18d8e9511412596a4d83fb184e25941ca826521113a561fd86f3184e1b4436985e704064bf48be85a70b9a4b0490e843904ca390c23dc47b1d2922864508e4d0a9e0fec3798c270da21b4c2f3820306364bf48be85a70b9a4b0490e843904ca390cad58e949143393437a854f0de61b4c36884bf097a136476f85e704060fec613917d11413b7e1fd8c270bce3a4cac34e719ce2114a35dc62305ba1aea726c31b1c9a13aa74cc6c307f6199c2768c270b52131c97e4af195e23c0c14c8ede9c9b153c361831b0bce080c27685a9098e56a436183fb0dfa309c333917c98a7181c23a454f863617a472692a3236e17a418d8e4d25461bcc2f384ed0b663a64275874b18a6090c33a807f10b252742a78e9498a7314c2f4831b1c9a4a8c37b82d12b49314e18d85e71dc2393437985e9254645ac27684c90b5213ac37b86dd0e96454c8a580fd22925564a968c52a2a70ffc2f38e9928e64f948a98327083252ac1ee936100fe3a9c1cc53e5a2920f0c166838904ba4f92951c6f30bce3a6437b933f2b0a56b425f86f309d611ec2f384ed0b663a643a58e95293a43ec12092a2ab5b1d2c73955858bce1bcc99f8e9909d61bdc3a58e73097e48640f290609ce70ffcac2936b00260144739949cab57153c11855a987fe1d7a884c6fd258e1b4c3689108aaaf174ca0c5539899213a2951c3d7079e0e4a844c35f1c853ab60c081f89c9b54e418d8ead2ab6555c37a86d50da61b441688e4d0bce080c8be92fd0b4e4b0421c807f211221649518e94aaaf54e4756955b0bce080c18d84ed09d61bf42d484c70cce4bf61ff92fc9d5b54e475695570daa30eaa36c3ff1d260094a365557aa72179c18d84ed09d61bf42d484c71d5a199c2f3820307fe1d7c8be824522a630eaa9cc5e91c160c6cad49539236e555aa9cce0b0636179cad483b70bd20ffca9c86d10da6452c10180fd2a7e556490c88ab25824bf2ad4c31b0bce3b84aced14b187554e670580fd0bce0c6c87d83d91d220ffc10184ed09d61bf4aac85a90cce22ac97ed17d0ebd46de2cb94950b1d3ace00f801101f53abe27684eb098e1324333924d01f50c6e3b5831a94bf057c0c448a1a6d6259218dc31b11421bd452f8e3b20da366437983fb184e139436886d309c61b54757871b0e3245f410188a69d5f38ec4b2936b097231f2613c2412b39228652f83fb0636139436886d309c61b5437a86f302061b749bf95870972515445092fd1cae55640818eb32b0654e2450c3fb0bd24dfc45783d9025608cc45081e50b2d22be1fd83071d5e0c2a450c20307f64dfc72f911922fa4874131825705f6556461391b7115e228419a88a8a43b0fec90e4c2784ae0bec9279559184d561e21b83fb26d60c1c8eb83d900a2561aad3c5cd0ebd56966cc8c7c94bf1dac52f831b0daa1bd49c782d118753a4eab885cd087a3a4a52fc76b0636138c36a86f50de61b742f483ff26fe03f49c795592b464dac25c8a5f076e165c613d583184d568e07e82cd2aed564e27d85011765563651194e72b0715f42c08a1ca0eb563454d4dd587e237522ced0750b3922ce45b84f311652da621e861f0c2a1ca42a8431b8ed60c6a521cea704351ef620d95928637290c361831b0206560ca3994550f7a2da475992fd8aba54e25b4c3fb024e0b645b493109d670fec97e800f00ea232c8eb47bd8bd2560ca398a430d860fec18d81250f7a163ca4983d906162da6183804b01f11ef652186c30dfa17a418d8a432b062da43619175025e516475987bcab431ca42ad559f87d6083aac1ca430d86560aacec245060d) (ReplayFast.packedGroup 6 0x563c38882b31c7a16ac34c828b2ab63a9c6dd85e31bf6407c7e882f30e991c4607f93f3002a0a748ab864f0cd23a346fd95488b57185430b8ea68ae31604a8e42fb803e0622067c0cf0286089c2f486f72ade165a067c14313ba048408f81030aba089c2f486fd0ed648641ff91db0b2e1644ad486910d0a1a2c2f192f50e3236ec86f85b7053a188c067840720ae16fc2de89e6859f0fc410742278286089c37986f50daa1b4c36882cf158e0ed41db940907fe16ac6138153023e046c08a84e309ca106c25e8e5f07c245f417d8b690ae22bc44a642fb82aa3a6c17d93cc8b57089c3798ac70daa0b3c36886d30dea050c4ee8103023e046c08a84e309ca03341da87bd28aa12f420d83b7073a546438889db06362da401485ab02a92b1e11386f513ba2b1c71d906d1b320fec3798c2702860b3c27184bd022a046c4a6944f12c92b1e1678ead02860b3c4ee811514ea07e40c180fe94eb05540a1496587fe309c36886d312c928a63d9959e929f0ffc9f980ff07ae16aa167c2270da21b4c37a86f30286277408a84dd09ca253c1db82cf1c760b4c12e83ff1d2603fc0aa494f844e27742728143022a047c36886d30daa1bcc4a783b503d60554a30841b07fe28a46138e5f07ba0f8417d917d073128a637986d508361b4436986f5019a193607f85ab87fe0054009804d249a012ca4d85ab0c9a4fb24a7c9dd044e41b40a181150236047c36a86f50de629d41fd8c2718863664081855d02aa51540788a290636162c014894d929a13cc4a74a75844e27740a1811f0daa1b243b5855d28e651542a794ae93bb054c0a145718ae227842af89dc8ae315942b88a0094af090c9664a298ba617b442590f721e636646e38bd3251a2f224fec57316a922c66eb8cba8e9b3f4480790011d860a0e02f84791bdd089e0a18153023605541ff874d0bc60c6c6dd82270d86309ca0742278e9a1daca398227028605540a980c728aa048408f810301a603fc024804d009607e41ce83b724ae22c437b9191286a220c2be828318d122c625f91992a322d8cacd88828fd74454107474d8ed6089c0a1815528e6054c063811f0242106c08d81032aea0e741db87eb0dee22c407f8e5f07c20bec3a683ff184e56a49e685a51b763a6a3a6c15502a6031ca39811f023622c407f82e7024255d41db94590c761d341c6845903e254840dd816310ce18a49b148b180220124a3a47eb8dfa1b0c388d4552a32554c72584131b8e43dc3e187ff1122107c1f58711066a2d72388d553189a0d042b98ca2863705ec9854283866a0d0465084f3193d089e3b59473028651540a98121023e040c0aa80c70aba089c3a586c301fe4e6c1db9518844f1dac0a18153023e048420d947328aa046c0818155018e157437e831b044e07ac14185e3261636eca8c80f1239e397a141c39d0dfa17a4a2a858f0ba6129c8ed95a90e2619e42ae93b2844f050c0aa876b28e6054c063812102361bf418d9455023e157414185e30b1636ec113431b8d0e45643f5422782a6040c0aa80c727ae1a6430b8e9b03de4c2c0c9940f044d0a0e0a186fd0ed6054c08f81210bd251cca2a81030266163c348855d0dba3724173855d0d22129c3bd81032a3109961329081052e3b9a132c2ad26a9050e132828302860c6c2f486d10da61bd437992190b2e4b0425c95a9249a4762132d47304c9153e2ea85ed109643cca28447b820a54c2132c14306360cdc132858b20e909962f4814305061bcc3b5858f0636153c19b86d10da61b5437a855d08361cac45888ab08f60edcac38e5f2812295c25c83dd07c2466421c84df25fa0e2c13285a70e2239ba458c47b1c765024458447baa4e291c51485d529190a0e1418143063617a490c84ea85070a0c18d847b076a0edc37e93b10d8630ea43ec40b10f911ee1418143063627f416782d109d6043c37e84390cea1d2c23d949c945329ac5188dd7153927f6141831b09d60cdc89e88b19b32295a450c1051f5d0a0e0a1831b0bd21dec3339203094e22c445081ef030605ec2c782830c1e556c34c48b182860c6c3bd84a70cce4b2c37b89fd1143050c18d877b094e22562f48596850710e471c847125b1050e3b5828302860c6c44a86f50daa1b4c71d88a103ee0cdc4588ab32a5a12f2458d375145122861418143112a1bd471d831b066e563419b8ff12116387a44ac143063616beac483fb0dee1dec9658c270872199c2d7904907c24712356c41b07c50a0e45886d30daa0c6c450877b112a0cdc35683b705062acc51446ad863622c445088950d5922c618d84eb11430c6c45088b10daa29d41db8dbf066e54b45144a75916229d4356c31b0d5a0cdc36986f30286560cac3954e94eb22c435681430de61b4c4509587097d28a67a38fe315e228a2458c8a12b12050a450c43906361bd437b86672596228445889fd876e4824ad448b18872199c450814307f61bdc613831b066e560c72085af8dea4b2c33386f708723a642d790489143050c1fd86f7184e0c6c37a92cb0d161aec30c9048912b12f43bdc6f509d51ab60a183fb0d864dfa11cc5e30aa5050e3b5889506361dec0a1823903f2060419b86d50d5a543462248958ef61b4436986d50de61ab425e84df09b227f23bdc31b0472050c35681f903021dec27583372a5a31123bdc1f9030655fa356c31b0dea)))) (q (q (ReplayFast.packedGroup 6 0x42f610085cd222125f64be8e0693cb276427c89e4a177141445b48df93d605bc46f50b988221382844c40d134d421e0c9871f0aad415e2af85ec9f6b10e421b8fb4830f007400a81869f3f14cc7cf4ef9882e4de2777c3d9060921de20a91a68fa71f4c2408eee8f3b21dc3ce810a9ddf10dc84484391ffd2fc63188bf08fa73bbc21c8437217a0a2c86490b9057e440484390570fa61b7485c86f50dee3be494290baa20311e48644c4f85e6313a82bd10120ae4072880d0c908fa10dc80050c98872403a85ec439201e11dc30a860d0d3210dc85cc48308f242e277cc47921793bbe7778ef8a15f0e3c1844ef9887210dc8578ef108f23be2857c439086e121424890aea117106487d4dbb8bbe36ea844c439091a11e48075069887210dc8348fff0906400a834c479091e404282bc4770c2a18343494eef893610e421b848d09023bba1e6c23d047e0f327dac0b1096d3e0e21c843b0bce3e0a7d7c7b5105e149a7c1c11f09d13d7e269900491db13e427d8a0d118615a405888ec913f159c2c089ef11ca13ec05888bc8a47227c27d892a889b148c2264ac78c622b1a35bc49d0c5600cc224880d1e05184630386110d8d18066fc86010d6d2d9e0b8816d16cd2d7e6308b5f02de2b9a7a3c071250d04d609a808a9e07016409e849d011d3b7e02d8ede9bbf017c0188dde9dc318b43414edf80620714153809094530174514880d09a93ade1fb93c284c3134413044d58c5e135229aceb7203a120c80745338a663e7429b90188a6714d42998fa48a3b14847bc851d1f051486290851f20113abe3188eae9d6f126424090109b5318b41528e1c8cff19fc64b867d190519fe33f86811b513ad601f844a8fd717243f54eaf85e60a848cb4ead895a4592715c3151a490a7e14f8657028e1bbc7154e9983da02f2223c06f088d1c1618a87049d2b01949504e939f6244b432a86e925d5135601c84d49cfb017c01781cb012139ce27786b29cdf0e3c40a4e41903a4a82717c62b092e490a715c68325262592695cd2b1aa9387e0ad81df036d37ee25091649bb300b494b44d589aa11226e4c49726c936f63928cfe936b1c944da4db78c961562442c4a90a92078c4424c4f8cc20a346fc91010365141e87784cf0a0d1fae1fc87ea988b01c415d80ba97e30bcc8cb40a180c60a6418980a097930fdc10b4b698cc619bc1664b6388f2133c317846100021122050c65701412d760b7938d22c12bc62b985bd18bd2b462f0841704652b1e17982a32a050e2e1c5935c851f4a2c14d828f1db11f4e56390b7091a43221aac7d306a92b1e2408479217d29d603680b8945300b414b929693bb00c46ec496580ba0a5c0474951858a0e1a12ac03f04a9253e4a78ab909e62afa4a7c50109f636724a6c4ff0a0a2ac2428c01928751fae3b6875a8f7b0fe43b684288b57104c9fe431d87ce0c721c4c5d10ace17b2171c3ef0419089e03b886a82870b8c27540cf8822269a064c0c907fa033c0a186f726fd050e064876b0b9a050c1fe80cf044e29d41e180e90436054c1c4811b02420b342d591588eeb017c428474d80ca36f2388c0311c551b5e14c87748d3b18ec8c44673824e4eba1b0c36129b10f8636b91a887ab0f8402b86af07aa0c2a112c1ff044919362e494448c53195c96a4627807e4d622cac5db290d0e162eb9414855310349f34163a432058a064c0c9044e1dac06789dd05521bd49c78e7c855317a40a18227019e1dac06489dd0552048408f81550206034c1ce83c30d8654fca2a86fd2a220af45f88adf2a3e102c0ca8ad085530f0c36182570b2e1a4437e938f059903260a185af019106561f587ea81931dac0ca8143044e054c081815501a6033c1e180c90d22547c56f94551b8e2b4451487be832b17a43b58227019e0f0c06486f7057a0b0c348868d0b2e1144a1a40c98ed6050c0a98121083604540aa80c90dfa1b4c36890690c9903263b580cf044e0f0c14581430bd2054c090841b07fe04540aa81330d5e1ae435f80c900ae03fc73c9119070a005402692010c460b349fb86750ce652842f485950329058e25c8596819f050c067952302c61bcc0a180cf044e055407882a9003a00640c489648553033c0b186f51c761b4c36a8227050a366415480cf02c61bd436a8e3b0da60a146cc876b28aa1b2431345af823e054a154c55d2aba539c59e41638286033ca9180cf07f6089c36186fd184e0aa40b1868723a2381c12b871907224dbc35d4163819e050c36186fd0552089c0aa80f108b20fec61385af023618a42ae8b3d2322058a314c143019e1dac2d78121044e515408f810305ce04cc36e8f5e82c7157434c8dfb0c2a199c33285e31d1a503c0b18550855318ec93a40cf844e050c06786c90de61bd436986d107fe18a4100815309ba139474982432ab644646cc840712a20aa42de84e08c53033c37986d10da61bd40a189dd022a03344a781548c4f13842068411189d13862e991790bd90bee2a4862685670bec07f40cf8286033c159843902aa054c08d811509b613841ff86290b9a529ca3095711486525cabe85ab02fa1c2428c860f2ab61d2c8c886990df918a6314874b273603fa314c4390dfa199c1ff80ff27e64e6c38d829c8567033c113814305661bdc3a5869c85671bf48ed95a90c760ffc0aa84eb022a046c08f81330c52) (q (ReplayFast.packedGroup 6 0x2dc21c8f3c8c3714e480744378e4a0aa2011c6c70ebd00563c088e3002a008c2e98437251617b221bc897002a008c47f861b2179008e44b88fb086e008cac58c5e8047103442590f327fa101485e80230bc62392011c84b21e610349fe83af11360d1c1a9833b069a008c4e189611246252244dc40d10aa201c20f83e7132510de44b8437113642f449f85e3117924fe206872513de269a30dc84b21ee178c2f3861a9247095c8c448df875e22ce2e08c5f22f6187a44bc5c1086e238c48c83eb18be21343d988df1166225a46fc3eb041a23cc46f4919802a269248ac3e71229235e87b90f321ca421ca0c461b802a235c491861b13a124561d0841e922710649dc4901aa2e0c5c27048db8bca422a45dc49108f23b023c0c8a9137910de21b8015115226f43c089c711b616041d7840d13b216fc62f8855100e107c30f83e912024fa44b44781915246a230fc3eb2b2d10de4548436887b13447ff4437886e26f430f92870166005405b843b1176040c7c192f5024210f4abd891912460cd448a461fa252052445d460d81921dc22e7c2a70f0110de05b843b25ea10dc21c84b7016e36ec2c840238bc6261200ac96d002a183401188a9137a02dc21c843b23b6139c27585e3020637cc2e7893f122628346e385c121ee212c1c445cf915226f427c860d087202dc2758121020610ec27385cf12da008c30f898321ea371a4b6ca170c1924ae05b84390876179c27349038ba63852464c4152249230e09f8f4e917702dc21c84ea916f174c00e4023802a02dc36180229167458445d48a787e2458230dc413150d185691882a1054a0a3484145238ace523a272c5d5291d009e21c84370d2202d425c401d8b0217b200ac8a9137a0054013841d1166148c30a801d087602dc0a181030872139c2f181211f064a5c9ed892913c2159c366402789ca2792011c76b0dfd005645489bd016e10e421d84e70bce005401192490c3d008e21c80b709d6476c00a860d020610ec97a80270aba22a44de841d0046148cabd4023915226aa00ac439016e13ac081843b09ce179c013855d115226f400a802301fe4a1c30d957b0c3f24ac27c893e8c37183401388b709660552306c439016e13ac21d84e70bce22a44de861b0c2a183430f88a6916f02dc3b58700804f10dc21c84b7096a378c45489bd016e186c30a860d0876187c27384eb0bce009c453c8c32952229a013c0b7087610e427592f5086e12dc23b88a9137a009c00e8015004604840598a57087a558a454c0b71b75061e0f4821a816f02dc4de81870ed202dca2b89bc913f411414b8ece8fa7134479c4523a50e492494540b7816e3e0c3648523113e276449587d308261574a9284e0913f061c29186d50ba61b2421c85bf09e624a49ed945109c222442ae87c3105208ac11481030326491c1c489e08a4702dc0c386c90daa148c49589190b7e1044270855d1f6a16044644523816e174c36484390876514420988910f8608ac08184e90bc610f4ac584e0887b15747da924c816f174c0c386c90872007421d80230a4622dc2df86d5115210443b28891105202dc09884e90bc60e2445e40b78d92174c2918187116e1b5445484110eca224441485bf18be22cc21c801d002a10dc21e855d096a12dc34880b72202227a291c18709f61b544c185230676272a291c18724921b242e984fb030e1b544c184110eca22443e1888d0f6622cc21c8015086e008c94380f9120652442708e7712da0fe43b5855d0a461b0c1848759096e105c2158424916722cc27d850113b141fe83f8299209d42ee9e494d486eb0bcc1ba508b823a422a834c0d302a1415e26884cf1e4927e61dc92d493df16f445d494f89d21d860818dc68e4f02c40a944e589fe13cc4fc41878c2a061c23b860d0d2641a40c3c61b0c2a061c2ef89bd09ca178c2d286db06221d842ae86c90872187c4a7813313564a1c4f78f5118be406c425806521e61c9c821865d08c2206c3cd9451021927be30d8615030e177c4a786db09ca27bc0a9877110ee4af488f49ef830e177c3b085a50bc6253c4d584e5002a008c4f5c0ff02a126ae30d860d080a4fa4363875f24ea16424a7c1870bbe253a0c3c6150c361b6c21c843b09d204840c391110b92253e46189bc91db10e421b90ba8ec31b2430d86150db6253c8a59255137a10e421d84370ba61d8444887c3105226ac2df85ed118612dc09088ed0bc613a24d5d255137a174c21c843d1256104c1148193047227bc4f585bd20ad1d8692a89bd087a174c3b094510e3e47ec4188934929f1f4c4d548c3929e230c27d89f8a5ab0fdc21150bb896e18543068439086e12d405a8694929f13e485d494d929e13e44a652cda2c205bc99b51a988ee46a2951d17b083d4a5e2c787d2a527164481348e38b0215cc471528b8b7e272a943c5c10b7e240a93ad1072a1149362c0856711c949263b58de50c1a187ca309249018145e69f49178a4870b1434c521d8b8a443e38b910ea35f173420291af28551d6620186c30eb1474620193dca38b566410651b78cf21d228d7c6c31b9d46b6a5a94030a5146a62cb87d2a34f1dac8c5c6c328b546263618e34a2fb0ecc06051798d8e50aa896c40d2259455e7f78ebd09163fca8a9c47f1d8944b61f394cf29a10b863b882e0a2130ed406051018bca5532864c0b103f1) (ReplayFast.packedGroup 6 0xf8a93ac2f505e23f52934cfcb051a3f7a4f0c07500fa4b02194c32913c20c8a464d13d1191493600b800d01f11ef620b87bc9b87370c1144a87802e003454352498b8e036c0ca521188324ac28f6c31728a10c6618c9128a39f066c2b48ed4a10f047c8304d038832047411743199a06305484383191abe0cec1978aa501e6331a681c6cf1af6340c8d48aa49a070c646af80f3198e0cbc68191cf154a1b3c6bd8d710b7e17542798d69024247b42f6855d2492394c90852498d9e35ec23392119af2157c6ba51ed82421b3c6bd85d50632357c205884b21e61d9436491cd2761473e36791cea117106484546cf8d9e50fa885c5770882170c2974e53a48e13ac410c1930d92442a367c6cf154a0c646af89c11042305475384190676340a410c6cf154a208458e93671af2161c8d648218632357ca3185891a6a44b46bc46cf9ae20c646af840d287e15748f68b1d27f6331c1f485cb080a51840b383af0d9e1abc3af87131aea170c1c28d790b0e35a4220852f1ca620ca367cd7123da2c7418c8d5f075e44a4069946102ce1034a1f855d27f6331c1f48133242230542ed908326ce107c0cc8d790ffe20042c390f721e620846b48dc728321d9419787230d9e35d4918c5c30882135a908c3191abe4fec66393bd065e340a8f6cd750b9647b49f08d78a3db51846b885c302ce0c646af840d28c634d4568c71707092a1e2f085ff022e08c218cca8724222b4460a8413063235d48f68aa51ae2170c1fb89c10b9a518489494731bc6059c0bc8d35117a1c5c04b83851af213cc8c98d68a4231db46bd51c58ae6385218cc5cd163a2b4460a83f70436059c8e28d7b23da35c42df92111a06103c2c086cd1daa040c0c989a709c21c7c3648319279e4ab48a492191fc548468e5839d0b0216fc55285d50bda212c42790f70f5607640418dc70206054a8f6d1c5239f46a46bd51c58eda2a1a8d6cd6909ee35c2543c0c107ee2a1c58e83b5077235d469a8c710e2e4104a4c942b28c2529c98c864103ce3f7434a8ecb055640c2543ca87286635ea8d5c597204d46a627d8d70950f2b4460a85d51ae216fc2798d69150e43dc8bdc84b00392a1e5688c1507ee4f0c681840f0baa27041158a870452040c6bc81930bc6119c27592c125b606442ad51258ad217b2568c9c115a244946bd4ad187ee172c9d28ad1043544968928d70a2a3174470a5125942e13ec55251158a2a06b42aa5111881a0ebc9fe90eba1d6187a67cc5c118bd2b465688ebb19f143f62ea88a0a1f3119c11c50f5881a245221dc2d90646445c21d8304824f0b64076812728951e762bd83af16b91b3e26184c50f3a1b3a877d0f30b5542f61f591c48f5b07643d6841ea117178495880150465421e8a58d02a107102c837d3930451412623384e8a08b0fac1d78fb5a22a45827d9c5c502ea46b2216c19b08593eb624889689f0702ac04f80289e7b4b6c8fd4f39852e210a767c033092201741284ebb818e012400a4eb5a1f63ac61e7821c9d4f17242f0840504364e94a5392b10466031c00a41918cd61d743518190956b0b6455a9124956f198c55b4e9b80c6210a4adc03b227e458c4ad8eb49d1f00ec341906f10ba05c49084e5b8c6e147c75a462580b21892406c6371356203475a466d9bd646fc9ce41358d4619b4311402d80b200b409a4e439e9e04f47644e3182b20d6c3d181a09c2b16f42f64de3809a19ec22c86470ebd377e2429396802b005487e4a43802a290a35dc0150d75376600a9048853b005414e4dbb802a43e262ec0152ac1312e00a8e8e96cf005474d4b5f802a55aa575c0151d4d0f2e00a83ca8bff00542ff4ae7802a4d3236cc0150db1295e00a9268942700547214a0d802a396a500c01523d927be00a8fac93cb00547d94123802a048a4ebc01513ad278600a92be90af005442b49dd802a312a4ecc0152949274600a949c93970054a4d49c7802a503a4e1c0151c6126f600a91ce832300540c84623802a188a014c015005126d624890ee936304f48d547f98ff24e024d5c03100b602424d2c15b03b6010c3014993827e042a4c2c0152ab64c7a4c1c04323c525b633482bf24c525a66ff880d1bb1258602e89dc92a7466c22e494985763a6249fc4851bbd24d60a38e0092631bac317803f05e65302495c2a326d924a609b88e49247010c03781db0171247600a94a72949167620583eb0b821674107491982de082a47fc01506160c1c063915091f711bc95648ed87ba0f4c1c848e5854a0bc450948bd802a03bc96948a99f363af40df8f769137226c57583a315cd226e1d483af18b9225e5b38b5e8f0319eca79875e8877005432292be88733ac400191aa816f02dc76282971fc902de15882991d75009e6eb94b5185500564728015115226f421c843b1362178c57885951095005600a88a91256009c94b8928804f26d43c08cf4802b02dc21c84eb020600549a38015016e10ec97a8919081a22a44de889711da159c4d34015887202dc44d84eb08764bd400a80271232254c1a68335117a04844c2489b91f61f0c448889b115226f42de85d3123202dc21d92f52836280247dc89b11da02dc21c8f3d1b8d23b645489bd0b7a24ac49848e592562472471c5d32835225e49588969137246420688a9137a24ac00a88ed0aba162c4d387812a2e225e39289348f03))) (q (ReplayFast.packedGroup 6 0x194431586b316c639cc40c46b38d3e203c3f986b292d31d047fd45cf92d2173c7948ebb1f09094625684b320163b24267862f0066017c0a3825094871014ad3422f846208bc2d28eb0836f004400681b6941b01149954a01840a271c1ea49f78746250248cc5c5123127d60ba921c889b00f4226425f8d1e097a4f5c05d1e71111e021844693cf179488a49d5a50e3a9a4cec2bb1e8d26462418e9484ab18dc12a498b86322e9a4c0c0f5141925e610191ea8c9b0fe43264629853218a24bac40124b125c62f18a5692df45ac738496387fa290a35dca130d750f7e1ef92a684bf0edc12f48bf854e22fa4aac3b722b5252e1238a00928b14042828c8492834a8c2f64245913a100c5608244913b100c44e4245848a091c04594f4922f3d847b7831321250c0e4af92bf12be250418186af00ae091412386c3122d25064af824504820c14201895e926f0c34456491781160f8a487c013003600940108195118217044fa48f1a6b2534a477d1ed1b8d231e01b9071232d214e1f483eb11dd197e2c691d48c3b178446385f2811725e449b86cf01164bf4478861d10a6082420383cf048a09044c5830501a6251432f461d8c3a185c36792fd0db624dc121897b26fe3f9c08f8f4a91e31b3c97e893711e2245c47e48f18d9e4bf44a088f1067a243a4a0c6cf25fa24dc48bd3e9131523a67f38f40918f185c3078243048202bc2c6896290a7251c1ce896e8117022c4bc8407079e24dc367861d0c2e090c12282470482214c1888971118e1b6c9f483051fce034c48b8945067a0e7448789f7210646342e388e92516267248bc9d51242176c9ea945290a724dc4d0808b12f20f3c49b86cf0c3a183c0098025122e1734a3093e90d8e1d7c4a0896f0ee2214c8c3494192aa0d244a04917811625e420389370d9e09141238917073a252c4c588c711e22604841918d0b8e233c945897492970e740458979079e24dc36782470482252c613874b0726251c841899092970484009802113d5245e20383cf126e18743078243048a090447b83eb083e1ffc87b90f31296034c18286c7131649d499989169297101c0ca88c10b8a279a4a2c33d121e23044fb48c79296255419e89448cbf23044c0408b92f21b3c186808b04863fac30b86210442047c3948f512086197c90248c18b8e0652045c6cf126e25e4848896f073a022c46088c71341022e4bc86cf061a06f430b860f048609047f58fdd212202bc1668ecb0d260174018808b08ee388c3c4903d039246d480d50918c2e183c4aa86950dde40c283fc24320fe3b6e14682a5212125e612082430516413c8cc489f8486090444f828d05463b6a49bc6170c1e090c120893712f20a2c34a896b084218524bcc96b126e1b3c210894712df185c30794df2ab602cc349496ba5a609da49bc9c127b2187430b86db207a1b2c4bc48c18d9e187430791788d9f22ac186c30d0d9e26e2186c937061a10142e681330042373c44ec6c3184d0c3609988c1113a1b3c120830d121225bc4b5834709f627224b7c9d3068e25ba484c40323110c360998013004203e4186889d0d9e242427d89b892d713ec4b5430d848a090420186c3061922760998021113a44649588276a2331dac1fc85cd2316373a44ec89d04ee1054969489da2321b3c099889d223225e430e86170db604cca788243020a3d067a083151e954e362e08194921325ac4e4832f130123ce1f788f28d9f04cc01085c91212101436794011b9d3cf62338f3ca703161c8c346cfa70224241a986cea703515c3b689a0a6f30e341df48c18026008407c88c0921304cc9bc9421118123d647e88f5225a24229bfc9d50d9625ea568c17515a12306122824126fe23042018304a6ff091412083f9060a09da88cc20322314de6099893b8026008407c493789f614144fb489d927622742828936a6eb07941e1536f87d6171c10653658a7e14629b1c3af11a14d762e2816f21792b065608c2692674ff449953598ffe43dc8799332a6ab49d4792934d85ea0bcc78b4e2585e2389299bc41f10061e0c12182410b021eb4a778748a63316044594fb587d64c2a496c3eb1f69231e98c8243083623dc1f5841f0ffe200487b90f30f664ccc463933d12594cce6e393cb28a14c7e4b7832f130d24162e085bd12094c2e2ea85c1083e06543ff80d321ee4c2c11553198816246a985c103029d2d762bd8b5ca5fb090c122841925f94a5e2ba8e1492c71a4c16642198b9a0862460c963252e228c1a488c092c722b44ea834b12c526464c889a1074223424c5c97112ae25ec1a4898a92e34c2c4b1833d12e14c2e197833313a909de13b930b082a257c4bc9319128e0ecc199942f13814c6620a832d12f109de9858417123609dc98c895f066222aa98cd319261509de985841504ee25e298cc41512f109de2ed802504ee264446894371372374ca7d88f684ef4c640578276a633257c19689469ec30c5c18a8f60a617004c122801b048e00841fc928707c603fc003504f8c2e183c34a4ed99db20a5c8274ed38486090476952fd823a0c8a83fc243048241fa96cc48f264509de121824104ed4b4e122824707ea309c56083e2a57f100c6135119882e0fe488c52b187ea004c122824100424cca94bc34706a625c2841c0af2ab517662ec819b21054a2e1f794e0a50f08041228247080a) (q (ReplayFast.packedGroup 6 0x493c80c90370cde40ec370916510ea11dc7204053805a40bc0298ec904920adc038913d249e406433780652076459423b92a10e6e206c7948871070e1b8481b424980a63b24016902f01cb3fa46f587db103a36dc4c8901880a7192c029802d205e3e1409d82b101ca072c0df8ffb1f4a09247f48deb0fb61e3c870896484930ad49b0807b0502493c80c83110c9e122c21c40e5856219b47f4916501ca406489e84a1056a07e64b4902481cb459423b82b1273a1e248cd8059254100b67c282711e9e07e480c802d1fd200dc2448fda805b4bec764813b005e01649a78489009a3f6c79482a305e20314016810b062236fc15e8ffb049238143e4939c805b031401787990f361e4c8b1878d01ca09340b6802c83f309c47a780650c7a3e1409f879f0cc611840fc82a11fd200dc9218fda854318f431341f99f0a09c47a78065027e11843cf86631d92054c0178485124a3fa40fc84b11ff60ab41248e7d064228743c585fd03de458c15044b1857a4d020fcc27102a63b247a7813f1f0a40940e681f9143a3f6c70d81f088c3116c23b84b1095a3b24812802f124a07347f4808d0f161e248b1919b08c2117c2fe8533054301ec8b993511ff63f6c150931c8f3f09c48294627857e4cd2190c485136109c67c2827100ea01b403c80771f4a3b2480c8fe9006e3f6c017829710da189a138c2711fb60c84313cead2049128e74c8ffa864309c47ed848906424062244c4a322c90c861388fdb06423b249a88fe9052e3e140e6802f00ba1224917432189624592138c63d04e24094256845084e33e1401b8fe904e20c840fc8ec9057e011c05d41f98aba020c15181470936073452d8a1d057a07e2190c55d1f0a09c401d84770962128c76490190546051c0e6805f1bbe4db4563878b207640dc8b1906d06421bc415e90e31ff6285451283331c0909c601d8271204a189c23b84b109463b240aa9019039a017c563865b8cf640da313c271204a189c76482bf0242089a313c1330076020c151849b039a055404984550f1640dc8b18bf084e304cc256924b1d920554151804d08aa4d3c81b90190c620bcc49f4249839e072c81292331f0904d6812921700c71cf481f4037806e40643ea8ec900c6402c97d902f0dde04d47a784e320760c54124813302922394794424980c6402c3ea8ec9006e406409a8f4f09c640ec97d902f008e1294039824904e21e7c5d38499204904d63ea8ec9006e4064031900b25f640bc37784a5051a0c4c6f58929027e1f5c79487e908aa0d5c179903680c7018c7a780372032050c0318f4f0faa3b2401b9019051a196c373813504c23ca40a491c1205e12ac46141358dce04d40318f4f006e40643ea8ec9051a11dc247848d205e409433382fb1f4a019c4a182e705e2482c794413580c63d3c3ea8ec9051a04cc0a28f29008204d431347cd89c6406209ac0631e9e00dc80c87c721fe04d40a1c4e3207504d60318f4f0faa3b2401b9019051a1f34421848d00ce40944428fa480c704fc3ea8ec9118e3ca40208063062600dc80c8073051a1b5c81786670956050c4b081b30f8e1f2c3cb87e913260d5c06186dd0dda40dc1818639269204d41b0802892c300dc80c87d51d9212ac33382f31d0e40da0a1c03720321f5476484ab00e6199c0318103051a40ec0a186e7098e250c17382f3206e18e436386f72085231e31b828d05e204dc06284d1118d1f563ea900b092237c481787d5201618dc02e828d028e25847678def2076133c1739279206d37c63ea900b0c6e00c424b829e8fab017401b9019051a37c481786570faa210c6f5903b190b138c7a747d580621f5487f9163190a38cc5f884771e52115481b4df18062017401b9019051a128c6f88df71e9e0c4c312878b0f12458c87f8bf104ea40dc2fe845526423ca26fbc0372032138c4b0903a9be300dc80c84a30c7a199c02e828d1bee3d3c271903b028e126c42190250fb637c417d878f1f0a22947d24df79bee126c8124df7827600dc80c84a30c7a199c018828d1be20bec7c28fa5114a06fc3c58e2322c640ec9228bf10de240da01bc0371bee12147644df7806e37dc739c479201537de01b847725be37da01bce73006e3b22739c0311ce3051c4924df7a05e18b46fb8e711d9200c414f4e71806e37de241902e990b00c431687890f8e216c047919706961a0a613c2530e2e259e3a5903e806f0a3401b8967205d0dce1b98e1c806f0a349738f4f00da00dc7948041039205243e38627201612c422a9207206e0b1c3188bf105e63fec01d824f1f0a0dc49ab903e806f0a34882903b04c2402c25892e3006e198c5f89353206e40fc37893489187230c61390189903155c2998c80984f0a3491648c395361f3481d84e311851f3614691052032258476480730dce196c099813f028a3d3c7948041174e402c8e0902f09561f3405c82c71ff6309c7d2931b0faa458c3134c27a406076c81292f91f092e9e039824904e24bec252902f017602e4316887b059607840338fa492c3051c4b08b63a37e27aa560c6e50ca2090c0a3849d26da218c341901900b621847d2878f1d76024c7c281bd039a41542a4902494af0a2c15b83011fd2482c74d8f4e901f1944371828b091e4bac42e913f0c564b646fb800100663f6c76482b710f63fa23f9c73d1ff51ace267869f0dc6) (ReplayFast.packedGroup 6 0x18c0298fe9005a402c8e38819227e3e6426784d1206e254479441c79ff607149b981c680c7018c0e2c05d1d92014c0fc8fe880c711dc0318fdb0c7e07149869018838b00b4739405d80a63fa4016900b038a3fec02e847f092a406481280371fb618fc713405d80a63fa414b81c51ff600b480580531fd2072c1348f8504e23f6c16181cf00ba1fe4317825084e3017431b82910ff109a60e28ffb00a63fa49a5843884a33f5c81b41cf80a63fa414b903b039607147fd80531fd201740318fdb26963e145b1929c8397014c7f4843903963e940e28ffb00a63fa402e802d201600cc9a582c31f0a06fc14b80910f161e2489f90ff124e27ac81f903b07163f5c7948a29206d072e0e28ffb204a014c7f492032032072c0318fdb0c7e0b0c14b89eb2076198c7eb869904a240da0e5d0252406406402991a31fd107160298fe900ba00b48058033053609a40e787db0f1e20747168091204a07147d29203039509a601684912015077e016900b089237f426784d11f0a40dc7378f28839f014c7f4802d201600cc0ef8f4f039e37147d241cf80a63fa402e829b005a402c01981df0106073c80c8e43011e1e243cb8f4f00c63f6c901807d204a09a47c287f90bfa211a134c24100a63fa4027815b0052030c189899283bf073c80c80531fd2138c4f5903a839f014c7f4829b2469072e8e39018811b52649a4406380c6014e016900b00a60afc7648491005a402c02982bf1d9200cc15e8ffb05723f6c145808d0f16458c7579345027b09c481b408d811a3e14016900b00a60afc7648033057a3fec15c8fdb0516090c3128edf1e9e3e9475d82611e510236016900b00a60afc76482bd1ff60ae47ed808d092222fa02dc07f26a1014e9838ec9005a402c0298f850922023402d8ffb117e3f6c09e807726a104f6983808d00b63fec76482ad00a63e14016900b092222fc7ed813d02a6284470d81ee811b051c764405ba60e3b248b98fa500b600b48058491027a014c7c2803d0cd202343c5913f124e40fc904869d03963ca41c58fdb136a396c81b90251fae129c81d892b2031072e016900b1bfe13547ed90370d8609a209ed3071d92014c7c281cb037e3fec8b98fa480a719a402992631d91014e016900b010600cc24880531f4a016c09e8fdb26964d449b98ffb00ee40fc0e28e430c6602343c5913f0892133c268903713123ca209ec2a300a63e9402d8669054e00b48058491006619a409e808f0f1644fc4da90371082410a029c669048600b4805815b22e601ec7548ffb26a20c441568fdb00a640649019025039e077c7a78ebb06de3ca20efc02d201612440198059027a3eb40488f290f1201243cb92810051014e03d93511fb645cc7fd82ad02b600b480584910066020c121845b00be3eb42e78f291e9e390c0248053011e12dc3c581df0c050a9e7408f4e80a704f4081802d20161244041815314b500b60298ec9005a40bc230924b1fd107e61628438805b00b40fc85b1207d07e60fc80531d9212bc072405380a612220e3c73f207d014e031802d00a640bc919902500a24d3c80c85b1207e0a9c7fd863d08ae11dc8b98fa50a660a8c0e3805f24e626aa153c63500621c441b882a726f5014e0298489a6d63f6a029c05320321bbc49a4461a6d610e601b8fda80a707e4250902500a616c401641f98ef200b2072c73b2049018e01b8fe8805f0a2c15784a2805b018c7ed864b005e4694016902f005e40940318fdb01ca10ac02940e583f240ba029c73b207d00be0318fdb00a63d3c0168f851d9200bc0728439203236d47648fe900ba40bc1588147011e1e2487f8705028510e676480e51fd200b48178f85005e122c73841358e7609c2072c02d205e04d4072903a826b04d481b802d205e018c7ed80531e9e3e1483682b51ff61f34158848b0caa21e473e413580c63f6c0298f4f005a40bc09a903b20da0ad4190cffb05431cf4138c967208504d6016902f01cb0ac47c2802f00c63f6c24e814726da406489e82b51ff61d046fd902481270ac4017849d028e4db4049901903964d847fd406380a63d3c016902f1f0a00ec0318135206e039442e91631c6619ec79440e5a05e09c4764902f054a127427180e4826b3b2401b8fe9205e0a9401d86eb17e2458c42e849d1dc219449c7903a80c740bc031916310ba04d4138cda9203104d602384a508a5018e1528e33107e46cc7944053805a40bc0298fdb0c5a0a9403181351d92129480c89912442387209ac06308ee014c7ed802d205e016409d8e290542196c79440e5a07619443728ee080c7014c7ed80371fd200b481782a51f0a00ec0728311062e40ec13890370dd62fc48b1885d00c63b2409d82a080c700b481791bb1ff604d480c92c900c504d632a8ee1090e04d2150c02d205e014c7ed82a51f0a00ec5f887cf0f1e1bac01b8fe90c4a2294700849f1f4a40646f6902484e3014c7ed80371fd200b48178f850076039418b903b0cde0c443218457001a4562072c0e51d9204ec138903708aa3ca4377892884e30a94375824997e20bcc42440e5806e3fa4152804704923ca422a80e5206e40643758bf105e61f2c96487e9207e0d5c0998c450fe5092649486eb25ca40da072c2a508aa40dc5f887c723362642029c02d205e3e140298001006a00bc7948ec901ca0adc038913d070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe749c6931e84c31bdc487839d29bd096e1228013048200847ee830305e203fc79541f9848a07e2128c1cf0c3908961978302842b091420681f984ee26820efc40d115a104c208892125fa25ea0e7c5e123e5072e122827683930d2418141c78b82171450141c5a0ae3c720a1d0571ebd04f6147908520ba0a447764135848609048278edb1fb904b61d38b0c81cb0eac46840a18e4a0002049c193270d023e2c6918680c71064a7a405d84b638d202cc27b0259014e39293fd0ade31ea01cc2631b7500de3998000805b01840628f588003014c817802d2016123c000402f9d6653ea000c06300023b24016900b006600e4430878f0c4a3d3c42e913f006e3fa40178053205e18ac25c89df09c63ca4560903a8073014c81786ef00ba40dc01c9025006e3fa40318053205e00b480592992076000476480330c56392434186552032051c02c808f0f161e3489f87f709b2137c28585e902c60a847fd81eb1f0a249c81f88570eaa461202cc059190901760318053205e00b4805929920760004764862b0dd61a0c32a9019099e1adc642403980a600b4000802f0aba12fa01bc02d20160004764803300a640bc315829e8003000481b80391fd200dc7ed8053205e195c031802d20161bbc70c86d71e523d3c180920a8003014c81780391fd2195c031802d201618ac37586830142217442d8f4f227e072480c8fb1000221ec0a1403980c600b480580710072193c02e9037099e0dd47ed82b7249d0176029902f005e00e432a9019095240940298135205d00e6029902f0dde00e4031802f005a402c029902f0c561a0c991885b2336133c70c90371e520174254901913223d3c8e0920b06023f6a02ec02d2016018c029902f007218ac3418e191e524c8c265885d227e112c2e1916300e200bc81284b50e76146c6fe8675207e3e140ef8fdb0366094c4d291c105de0ba47d28f4f10b204fc02e80b1016a079c51f8ffb06ce089202ec1b305ce01048d88eb3016644f201cc053205e00b48058039007a00fc7948f851fb60adc9b98387207e40dc02e87f280c7024c0318ec88127014c158902e80c7014c81781c500c640dc0728fe900e2024c81d828b00a640bc72483870c8a0114a8d8f2904da493c15786751ff640641bd87371cce0c7c7a740e580a60a64817409380a640bc1588299055e3b247f492bd1ff5018e029902f05620a6415282af1d923fa47ed8ffb00bb10ac81f802f00a640bc95e903b00ba406425480e480bb014c817802d0d66402a017d043005e3b24016900b00a640bc019805d227e37342688f291f6240dc03181c7027a4064717862b039640ec328868310b6218487f878f1e063d3c03c80c7039e3f6c120881500960c0407f8aeb0e0a3e140498fe8839f458c016900b00a640bc3158c2680c7014c817828b00c5072e016900b005e3b24019805d227e014c8178fb1206e071c09e901909c61bcc72181531571071e02986ef205d04f6029902f005a402c0178ec90c560ac43ba90251c3a195402f885b10c2466c3c784631b9214c493e406385560e1c7ed405d90ba1e2c016900b005e3b240198053205e18ac15892990c4a40ec7a784e31c3a4062017c02d2016014c817862b027a4064017805d10ba387202ec02d2016018c02e8fe900e2071c9448f85005e014c817862b09de44fc8b18927207e072c7fd81ed08562bb44ad8fda839701c4016900b00a640bc31591831fb6410c022864904d6493c173866f20761d2c372927b206d071e02e8fe9027a4064029902f0caa00b480582b71fb624c481b82bb0641018e029902f00ba3fa48128063057625a2031d02500c600bc029902f027a32049848968805f014c817802f038b0a947ed402f851604f402e8fe900e2014c817802d008a0abc0178ffb204a10ac984899d0a6614742ab8d9e827b01747f4807100a640bc0e2813d054a00bc0228fda827b01747f4913d038a157402e8fe91bc2014c817802d2016392415b82bb1fb63fec0e38f290dde072c81d84e309b23d3c2a1813f039e209c28484cf0e7a04f20e7c02d201600fc029902f0c56458c8c182531f0a0d940f482150315072e029902f0dde00b480586512532203c8e0885f099a3d3c3f487f7027e0c5c1ac90890a15071e01682612015071681281c500ba3fa415d8ffb00a61d0481741c580ba44f47f4406380a640bc016900b0082010c0228f291f0a3f6c28f8e2480bb014c817829900ba4064029902f005a402c315837280bb00dc7ed8053205e195c016900b038e3d3c271805d207607143728062838f00b480580530dae40ba02ec0371fb6017481b8053205e195c016900b09c640ec372929910b643fc52b80639c323ca202ec0371fb601141208053205e195c016900b0c560174341885d10b644fc87f84d51e52018c80c81c505823fec6f58f3b1e9e3e940a48ebb264e3e144049024838b014c817802d2016412c0a486d71e9d018e016900b00a640bc32b862b25c2017602986eb205d014e0298fe90872018c0e2805d1d9200b4805863f008a4c3c80c81c7204a12cc0e78f85039607b421580bd0d3240fc0368663124e3d3c833903a8397017476481c7204a12cc03181c500a6072c7f441cf80ba3b240e390250966018c0e280531fd24d2c0e5cffb052a31a20e3c1cb1f0a4d2c0e341cb80ba3b240e2930f2032) (q (ReplayFast.packedGroup 6 0xf9c38b851d083d17f62f28ef9082e44a4a3082a1046517de2e6811f04623ad4a5385f581d206c22e7c515035a05f498945a3a8c244a407494a70999166e23089ba8ac711842b18a050b8627ca117c111045d158e2de859a8223045c08880248a4f16f42b185268b3716fc4f44599880a17346f1821900a216c422c86431485158e416919c8a3705c428d452f8cfa1d0a250c43508661282230d43708c114ae3b685f688c311844d145258bba147e2e4876d0be9118623089ac8a3b1ff41b7451b8e2e0dba258c1b126010a6620087b901da086c07a8298893f17242f9446188c2127c2e491d488c3147423084b10a362822230c51b096211842bb89e28a3b127c2588461085e10d4219851b141224f42e181ff0bb61fb43d8882b0a4a1c4c28e8911296a375c4cf897312de400228ec42f0b8610d421981ff0fda20ac2b185268a37127c9ff450b8326421a250c5db0fd9127e24f84a089bf1cac000449f8aba162424f89b289af114c228800d18a512862ae84b1085e135c250900c89af1724258846108a245ac323875709431da44c588eb0942282226ac073017113360bc82428963118427a89a8895717249c044a58b9610043dc82a1043511862309254893f103424f44a38e2e3eca250c42f086a17140b78faf26791186230840d0b0e15744d9849f886a10c439293fd0bae20e2227c46704723a3492385130a2a1bd49df81df089e071a24ac77d196d1226233910088ff208c26b44638bc2172c2fb4461a86e268a225c3af0c3d11260ff84350866168c3e2822888730dcc215c103079708ac67a87c30e3e22449d183ab88ce499c97a4375a1ee1f0c3ff889129a61ce4a0c437388ce394a1b8c67b20190dbe295859b0a5d048e091823686cf43dc87988ee86b310cc21a877c85af08f417582d6864b166c2cc87250a750c867f68ff308fa3fba18fc07922e107162e4875e8287050c0e2430d82f209da181c04917d20622177c40104390ba67bb82b985720ba4566817516590ba60b6817117690ae65c88b0f02de3512157c6a30d490a9e0a49328854b0adc506401380262802150c0131d750a7e0098a868537004c7c141918026064214cc01321150a46009891c851f004c47f4277802622f200ac013002909c6009896284d7004c35d426980263762130c01318b9096e0098b6684a3004c5af424780262baa122c01322d9090e00983ca8483004c2ff422580262b9a10ac0130db107e6009897083bf004c50941cf802626020e5c01312f1072600989ee838f004c4f241238026048a0d8c01313b104d600989d081f7004c4e540e58026271a045c01313b900a60098622804b004c014402180ce48da00dd2530eb5004e07d81c90486004c12086150cf2071c072828b0c2e183c00d80250d2a1a6409a86f70dea0c9455a8407082a106404581b112be227c1a084ab0966155c01041c98c2e18843944135860604d41738276838f073c0e581f9042a072409982430026090407d861501ca0a2c30b860f048e0e441c9816703021c4c34a86990ed61da405888fd139a274c0ef81c7070a15cc4e7858b1da508561ff83cf12d607e64ca81c90486004c12080fb0c2a0a2c30b860f0d3202c41d3889e8393072c49b40fb81f6073c4d04135839e25ec009832d060503ee072842112d503960728013051604d2072c89d04ee073c18688ad0392004c14586170c1e41fc34c80b111aa0ec407280fa839f004c1a083028393004c12181c9051a0a8c77241c98026090c1208ed881f7004c121824120ba0a3484240e580260a2c1e1408b802603944d0402191aa014c4e74013842a251c0e48245250e518404584070832059c0fc80132856290c3b48713039608944d04013928e091401081c92252004c04580fb0482090c10a92870832073c0e58251059a02cc0fc85970c1e115c0a4825b13b655ca12dd31f13a5094612280212252004c04580fb03f251840b39287080e072c12182410dee1bc46f2871326f20b240a48917044a25ea10ac1c9042a022e0459286842b251c0e481f90486009412094fb042a0b241668e0b0dee1aaa10ac02503f253eca309129080a4a1c12281cb0486004c00d82470482085416583930d224d5c05c814904b650ac378832704c239541284261848627344e489c512f611047f38f4484b7090c12082cb0dea0c9c20d422584a208944ab898707d20ebc99b4251919e0cbc4664215a2524a1c12281cb0486382c35586f30836482c19341f9880a1734122860f04861884120802128e61c745218de50dee373c05782cc8393072c10a81f903922684128890b048a214c46283af083e20144148581120a317a128c9a1042a07e40e4830326c6375446e931913e1072612d81c883f308544a3826103f20944a3b86ce84b71da412d4251848a214c2e480130042034c07b9083015e0e741db93e102a623d40818251032a107c2cc87ff21ee43cc115893284a3172412842619342098410a89470c2e183c121824104d20b2c84193b504e2090418682451276228c9a6825b04d61bdc7924271861a2262134c39d11ee246c4dc830d115602bc7da426184c207264d081c91381098610a8947134223dc122895f04d60914130826884d70c3406980e328ee22d2134c013048200841348f1684c3096c122801300420bc417982611e4a09a607b908325fa) (ReplayFast.packedGroup 6 0x2a6244fc3bf10da3fc244ec30b0612013c4de4899a5b6156a438c1ab034a090a436c87110d91dd62338774910b15cc684487b8002152c7d3487988da12ea43ac13b1d7921c61d783a3161521b658983a91a51217e28284fb1b1921762c08a1e8487180c894421f8b32090c2f487d710ba15745598853043e185ca9e8ab30aba119c3fc85130e3a189c25a48578ae62aea10fc5cd0e32087c006910d08da027c42b872890bb090caca885d10be218662f8855100e218242fd47310bd21868e48a8c90bf2174121959518be213c3c1840d09c217a43eb87130d92082450c83af0e9219e43729589131521761218a98843f10040c0831b043d216e2d3931490af181c33284590975214e2b98581144121262b98d24908f104467b41238832048a421c50118e503462d480d090834b6c40e483f8086086241cc8671039209e90c8654903b08e42ad855d101f1c7c84447fd90ce156a3eac0f504b20c223c0c4fb2a52317a04ec3b704ae0274a3846d790aa201c18e465b83561e02306c88308ce1fda10fc21f0c0703b436b42ef8d86445a121c2430c0618343fe880f265e104c2ea85e905de545c2f689a709c23b54081884b0e3e1b240c992ad2432196a177c4010aba1f542d382ef04364c5c233837305421fda3fec7fd101f16f42df8d6a8ffb178c20985d50bd21f6c3ea85ed134e3b54425871f0326376c3f0d2190ab51f562ae87f908ce557a306c6030486104c2f487d5265e547ca9d89a709c23b54366871f0d92064c08192ad243211c423387e1017218323ead53b0fa91fe62f1823923fa15423eac4130bd2547c3ed87d5134e138476a86cd10961c7c36481930206178c95692191bb5180ea3986830802090c2ea87fd0ff216ec2de85bf05de086c6a480ed02f20f9c1d191c9004a44dc3ff81ab0d9243dc8798dc71b96040c38f86028ff3090c3fe868308265184894817901da00940d584710fee1574a8b89a70ff2138232dc5e30baa376c46b85a70a2a11c432d47fd8d06104ca9d9461225205e40768025035611c43fb855d134e138436687f98e3e1b2408192ac8fef155c38f8cf50206491a3f0d02706e6220a3edc4010b4e1454177821b01ea0632121c7db048630243f08505069a0cec5f6831917961fce12b89088fc3302456f879f18be215440391c917f51f6e12184cd0bca08042f485cd29f614540d6823110ce156ca6287d79bca39b452147d58ba613ec2f68d870aea2c823e6c57318351e7e2de85bf1855090e121879f28e61f2627d8c008f8b162c886479f8f264724402882915e21e6627d8c2a8f2713ec60c478fa70e269a3c6c57314711e2e0d593f48f1311c42ab4781834a00923bfc46d096d1df60d2817903e51dde2c58025053651a23bad1f103563a3232dc02501da0bba266c5cf265e08940e381af036226f432d42438d06524c1eb94950352049412184cd28b91dce27186fc872f23b49f783968ecb095c88983090e963a721c1c3832722290c3abc60b0fc11d568bb89028e870064006818c8e0b2cf46d88b428397179c9a181ca8dc31b84a1087048e831c6407d81df27ee4cfc234920b00da139c10c84c9048d1cf62bb87378e2e1d22388c3e104d11c166bc8d6d09fa2a82370c6e11aed14761d0857b02e2147237cd351064d1b8655084fb1ad91b662c088de8daf03d401246cf8b7a16fc6d54617a8c205fc30b91288d7b15cc67146bb8342002e3d2800a8d6f1b1435e80288d670fbc10746ab8e5636f4000468388025402302c6830c091a962b98db28d3b05fc07a8bc8852702fc149435984ae43b214cc5cb05310b5e1ac82d6805b0d64016400b86b2002a34ac3590ee518161ac86048d070d643bf466d86b21dda32dc4c926b5188e2e986228b3b05142ce464b8aea3482311c581291d1876a3082a12251185e07684cc8b3717348d345638d560302296c713236d149e20b85e70cee43ea250c3af128111fe3b594f688c352d43d9884d238910d63ac86c326d21c640ef826b0d0a1be2219c0af029d07d605781f48863157432a435988fe10c42cd85d306b2170421a8433294607f446c855d0f7e223430e8ddd0c4651446e394071b961b24230447f91a6166c2e983590b8210d421981fd0b022362230c1030326112638f86548863166c2e983590b8210d421994a303fa2364400888d13460fac20695570e72107a217c47f0f6d0d661ac84610a4e28142bd88e7089224e4486946128e6059c4cc87170ac610bc21a84310a5911261ac8461121a149c502857b0ac2239c5059461035205fc0bc8224886307fc25042378bca06c411b435986b2149c2b9890686b3149c30b85270c3a158c293864b0bfe10bc21894612252529c0bc8359292a031c01280791ffd0d662e9855d0c4607fc209844906b2064c44687bf1b9651446e3871f0d92040c32ad48b1c71192e29384050b9a15742178431225251cc233864b0c46440428987811ffd192e2e981ff082611241ac8193111a457c2ab46438cca183e31386948bff183c70b85ff0431189e31d86391485189623882388c2f160430b46238ae624ba310c0b102a918762b3857313fd0eae3b187650e3e1b241d546178ae623822fac5e5022208c42fa8eb48c1f01449ab92e51485149e2cd88f928c2174c0b389af085e10d429345f78bca17da301c471255917fe33d8a428a3b))) (q (ReplayFast.packedGroup 6 0x3fc2472cfe3201e441481048e18c7252da46ec3dd02ca26f2465c4bd096e18f48d048c988ce207211bc60b2045061e9288236802f02fc8bf80410176005c03780732582491c0c394da915f515444ac55d09c121ee8f194608e53144c394486591da444a42bc257072d12268a48488903b178c27592db244a156a40dc46725811226244866705a1203e2f184eb09d2499c263943089130b4424482c88fef0b44164863f25751f468f083048f3701943b5878d8a0a46a23c0c5e3046606b40e347618e6a3f9239fc4fb0a0235822dac2d907ea4fe4899445f8b6a117a387c4e311911a5e31f86968df708143e846f9866e45fc92692ce8d6b52b436d467388e226f2322c6630c2607e2317c30b0c8a0c1222fc70f07c50e1e289870f20b600a21b8c58b21f1095643683bf1e85027e0d6836280cb027c0328a98843f15cc6c940f98762296204fc0652a69024625a804709790196032821f0122027c31786d50d860b641fd9311060e22bc37d924d0df10196048809f0c5e0b64188878107f60d9410f8531129a11dc233901b08be206440d91630f3603e4032810b04ae0e1c47086730636162c14d865b1195042e1738fdd060a09541b840f986ca0b9c015826324fe3f7476582a3049901961fd8307061622bc13180f91ea2030c032810a8c5f027c048821f228a0fec177890904ae098c8e986d5276109861f58a2c813f098436e809f043e1e04a93809105ce178c39f87610b16233c80686c326d21d648e890390e32169c317826b03be193c237903d20361a7c35a88652336384476581e310391d8639f809104c210d444a809e8e7f024404f82610bc6087c3c0952707f60324361873f0b16078c0f681e911ba1d843c692b710811e3623887f68ec3524ca4a83d71bd20e4239fc6c301921574a9385e90b2e12cc2068ff909c1098604f873f01221e0404f85e9228a253423b9219203621ec40c916311c206ce1b282e70516095c7ee824f036618b480684ad206107ce3328ca6813f215c38f809f204e203c10f878101222acc233878d0ec20e740d4949504c207ca42bc09f204e203c3c08ab308ce155c0d48760813f203c42b88e501220c6c10f85e30192119c055829b013e1b0c4de84c9115e13a2472c78120e9215e8a290270f02215c2b984f9158923861e18ffd2a262862407c21f0f02549c429880f0f02214c81388e111ca02442f1846723f6499c2d385130d86139cad4871b03bd239610f809107f6032405f86c304ae470c02091d691c31e044299145204d237e23380c92586231a46ec3fb1ca11e363c690eb2aad233e228864712dd1fde05d904b0082391a3c0c8cf01220fec3fb88dd0f0217042ce890905de095c069840d2a86065246ec7f70f0216741a98c148b3f167c8e248d78a0a30ba3fbc7f71c6e233e19d84fb19f521860d8945c8fef452c3fb48398ae62cd23fbc353067613ec68f4781843e21843fb884b21ee20e423388d70f02233a46bc21f1041233e5a690fd16fd22b686f91db04d1218610f914b06762dfa41cc21f2b25208628284fb17791fde10f84fb15e22eda3c8c573128118362e085bd1755122e0ba90bc891318fc349406385b2018a227c57d154d0246048821f28aa113c244860d08ce1e042e987610bda212c426885521e61ecc4038791091610341d591c90b162a4c517884526dd1d862f1855d10a654f445688210fed18364308489843e113ca2a8091119e119c3c0860d0ec2174c2f6884b109a43dc3d984888ec3119ca2a85e3081a138436492f523e2476c27585b30b6e01d441c460d843e024446784670f02113c3b0860c8f03100c36186d51212445c275804b23a51836a8f87cd0aba178c3ba88210c191d862ae945508ce174c20683ab11221f0c41487810ec2394a468c55d08ce2b7c2ea840b0856394a244c48911a22d3c73b8b8089132ff473b8cec889f024410f848910c2119c46a81a90b16440422785a723a123560c5884511a70efc4368f7690c3087c4308aa9117b13cc55348619566515443048938bd222f2244c091112647442d388d30912233a469c3bf10da3ff2449c0911c6e100c361821f119e54d423394550dba224c2e9840d18be138442586c921e6476c27583ab0ebe04ac2c59499077e21b48ac8ff51fde0d349428fde9127157422781a9081a21b42e984fb0756224c403841f0c3e0f9c5c948cf919e210a468c8f305c605d46c348cf843e557c27d85011766350c1d188b28eeb162c3ba48c788ce178c22781b1024a54e22bacc250aea2b6a40fc4fb1845117e22f91c708ba01947f586591ea24e3c81e44d989b2150a3c8caab152a22d4527448b946652d4547447d89161e4423e91528f23404424b8ec089173ffc801848b1d7d024646380910e7f162c4a641a5840a4e120c7c04700a207c2048d145129a119c463821f0a62063c87c8515204e406c04883bd119d063e2338531034a409c80d8091077a3ff439c873f20865314820409188ee06f414580b51d96017c22f881f0f22024494e802b031e3e1a467c1f703e602ac0c7487b8a62117422f865d00d221ea466cae30aea30d245ec5971179231e2f488c5877e21b48f448c38e12156a45ec18b117922fe8ab8047064122f65598f7d108b211451c8a2102da2a5245ac40b063922b62ae8775156522ae76a840b114b103c53f48a3875e) (q (ReplayFast.packedGroup 6 0x341c6c685d31206224441492971b0d229627c8d5e913f3b54366819302062322449cb2109f22ca242fc5bf0b7a36ba41fc5e308ce44d496d81910ab51f766eb8bde8f1f0f9c89b47458bd2019407987d70d861d123c0c5c10b7e2e12302c4410a3514b636187d70a5a1bf2222c44b1315110e22284430c091d463eb80f30e8b42bc10c473f8de6290a329c3ed07521c5c0b8851b0e8a1d241bc81d9289a00fc22184410ca6218a387c655226a165a37cc0e102ae00b2343cb4f1c122ff2313c5bd166913561978a6a869722c45cd433f8626421218bd3e900c90a760a88155023602f2148c0e5222508be072815081a317942e780d101de03a408881b1046103462f285cf052208bc0d8811101a10a461fe8185042d0246233811f118e1dec048426f957e1b2c541425584aa343c1a58c9c84ab0cfc1988cd08447375c53340d1a1f60f640688eb483e70d4c7098347195104ee29a84d4815b003c2f1813b08ce07cc056822323ba3aac12a80c9083601b41ff800723e21b4c37986d1019a09a473c85a72b41095609d80ad04464774007867728aa3aac08184670bc6095403691f1244a155c2ae950f155e545c42f4255aab22aba056c1f30276119c2f1800f0446049409591450192482c12a80ad0dea1bdc34288ac815b003c06488df0aba515461d812508ce178c05681c703621e0428a84070f1d09561238218844707cc09d8467228a13ac96086d30de61b4413441f3877e21b400781f30cee03f4a3d88d48283050475e41f38276119c2f1800f258213a426487dd01fa45fc46a404f84de013c02582188277003c8a281f30276032495a83ff04461be483a42238b9a529c10e940b017104ee0f9800f10da0efca87813b02064ad47558ebd1e360504ac194890b7e1b34a8b88a4827707cc1df886d001e04ec7cd950f04aa088c01780fd1e3604dcac1952709c20c5c53e402f801e10142e6802f043904eea8783bf10da064c8ee919504aa3af409d9583291216fc45541f3a28a178c14881f3019202fc1ff8687025602e4022804304660f5c1cc874b0e361c640ef829d0df914d6020883e83e70a441019145001e21b41df870f0a6a1bdc0f980fd1e3651ec7fa84d3291107ce2f185cd1486189c39485b309b607cc2ad47298bc64f4a29ac70f02560a442f485350e522564a50470f85221a1e2f182308a9b165c32a4535a29211c439442918406451400785e9035a224c0e38291019202fc491920b008e01141ff828b0b2e14d414ec6f50dee0b1c343868d053a0e4229ad1450bc6153429a8959271e499229ad145001e14d438781430de6239439f95828a9b153427188670ea21bf2148c3bf10da224c092800f052203f4a3d9074912706bc8a285e3001e224c06480bf0172248c022804107fe43ec1eb839907221d2c38d871905764d540ef88e9193e328427b8a66912745140d785e3001e1f4439486f50ef613b4965854909921f7444f86f92b051f762028dce8fa345248ac86d309d51ca61df8729017e5692394c2cb05a2011405c470f8bd2165c29a8d5519a60cbc68843f59d2203ea11cc41505b2189411c870f231d0c5605a869111cd003e03287d1062a4424007806507ea1f44394842907b253ac3618d2720e90c563e880650e520fd4a6a80c107b21f748be86c3062a0c2a3eec7d10e520194a6a83d9001e0fd42cd86c329d6349c4494187a8b2061a3e8c0650ed61ca23cdc6c922691dd602287748f1b165c2f1921923e24bd489a91db00ea16cc3fe4775808623b493f4729801e2a9435ac4f91539061e9af81868d2f1b2c85c46519b321a5c952462f8cd61ad21aac46720d60d522fdd1651ba20c1a232c6270d250d5623385e3226a206c96d86b4801f01943cd93eb001d0c563618759071643b2007c0650f360d549dd800f207a0fd421484170bc6495c7f583150eea54ba1aac79b00ca0fd4214841706aa17ec95c84648bf704fc7a8435580ca1e6c1fa8429082e0b9c20e80c1001e40f41aa8f51278a0ecc14583d90bf6253423b846729f6406c72b9105060a0ad47f545fba72a4ad4232c1471d950d56145831702763b2c16382bb20623fac372865106aa37e21b8c65908ca489c4f543378e021bfc275863908ce11bc34c40b78e52155a00bc65b06e1003e00b879b00ca0fd42fd8ddd001e4eec05b806d237247843e8862f221209b205bc0650f36005c2fd93bb1bba003c27180b70b160cdc25e9547232102de032879b002e17ec9dd8ddd07ea02dc3318fd70d32238431f83071cae0f648a340b780ca1e6c00b85fb27764e3c05b8c7c8d471a8c33187dc8bf71e6c03280c10f3617ec39f83c1086a1e322fdc0170f36019446588eb015a17ec34886c30e051f468c087d08bf703041fa82c1076623d436d94991bca474c2fd48eb802e232c03283f50f362cbc95a48cb80ca1e6c060801700ca0fd49c784e3119623ac33182c311ea1a4436d48eb89724dac16648cb80ca0fd43cd88cb058623ac37890ba91d7232c33191e70d25232e00b879b271e0b344a687030602556219bc58b1195005e475879b00ca23cc19b83f5018207840f693d1002d23ce475879b27760192475c8eb066e23cc8bf48f585ba3a82479d24d0bc6536c02084c9209202e22fdc5fb060923be9be84b891d723ac2cd806491d7141418c48e787720b4214acfe3052a) (ReplayFast.packedGroup 6 0x285c00785fd082e080c27d876b08ce178c1fc85bf0ba617b442687b30446104406784e10e3e1b2489a92f523b6437c73185b30eb6006c1f187fd02c20d8c1bf84268b2b2f646eb8b48870f16fc0328387001e174c27c84fb144a2a2c2c084110bda1e6c4268a510f6617f42db4093a1e643dc2f18595280e372c2d980928b6f28f46eb8a78870f019450b846709f216dc2ae880f02060e1c208841317f10e1e2ae8581070d16de27c85d3142e119c2f185bf0bda212c426884f0a9a1ecc41687ab15c62fe420880cf114a1c7c36492f5226a476c61a85b30b6e1ff40c987410c3a2d6a3a0c91902de13440e987331f51088e1118a2c8e0f1c1c06d80dd16d91c1e41b8a2c8c57104456a46058b0215f4a1e457989f213ec51243718fa24c5a12ac5790c09017e02f837083a318dc4ad403d807a49da034c06903a107ce12a813303e518a61fd94168c4f157c8a8451b8af6146a293ca170a4d14b6038894885df100c17744e9801e1b82153c06d054d1136319844c87cb0b1498743178c563a3a10cc40b1b85076e0ed898283a319849c141cf8602073a0bbc4930c51056e01d8176815b06f444b409188f23a4a032c1d1012202b41f283170bd213a4313814f0bc6165c296821902b6019210cc5d504322f1c423421991262bc41978cda82b710142f486c301e61f5c3a2821906121d0c44e864902b6145438e87070aa9189e31384448cd7100c361875e8c4f17542c094550db217b44498b8489d30c5c04880ad16062cac56e857d0c4e1c3a18bc1d1012202b427483170bee19ac280954a8cd72ac419d8d1089d32c5c36c8b9e87cb074404880ad07960f942c084e9185e347c42f870e89d313fc19e8d1087cb024405683cb0b0225340e885f7075e0f9427f88b317790f9636c8bb287972cac27f8b3a815b074404883cb015a053c1f284e90a5a175419f85bd178e15343ff8915065e35243a28cda8a5b1e7c2e984a107d20f9c5f18745180113a62229455067d111636c8b5287cb02b41e5809103a2053c22283e51b5e0cf468d444597e630bc3cf86cb1149053e204840b17e502b60e88445029e13a42e68741040602b46f2942b0d7e1ca426491ae89d307441e58445029e103405683af1ffa51541e18691114a1b24380414f8bee51540a7444581220744222800f03e65222222c1d1023e17dc89a86c9081a22bc1aa43cb812207441e58add0c4e0cfa1f2c5bd0ae6227a1e5c1d101222c0c1e5800f065e2bda1e5c5f7029e1704567438795c617541e54355a26a0d543358f3c812313cc0e8809109d211141c385810b7e10341f285d5094217b41f4852d1126327a296c3af0b0217542f6884f0f0612841f585e9114a224c364852d17050f961d785810b7e17a436c8b510ba6229462f84a10d92213c1f487830a5a2f821c3c1d109d2103404885bf09f616041c3800f0ba612842f683e9109615345204387812207441d7858108ce11142df83870baa1b3476a84a10bda040c0c983e5109e206c89a87dd107e1e0c379871f1d461d7a1c3c09103a213a422285bf0db2119c2f181d10836174c2508b4d07d22f7420282010bd21b0c3eb874501e60c24a4c8ca7043219241c3874322aa156a222c1d109f202442df858118be2154403844489d302442df84fb09e607442748841001e29bcac1840d0ba60ebc1f48940908317dc36c8b9c89d302440e884e9081a003c2df84fb03a2174c25083e914d51d06056874089d316fc0a740918b7e13cc04884e916022b6ca1e870e8fa343cc1d544e98b7e02440e88ad7067f1034468879a829f119c20685e3023e44d427488410d9213240d884e1014e157425b804d029d02462798b15115a16fc27d81d115fa0244007929a8123119c2f1811f103644d442086c90da21b4c0d78091112a1f441df886d067e3d92456c4f9163922ae44985ec9133003c538489386ce212a423cca10ecf0fa4250c581094118262e083eb128110c62ea888d0f7e21346e59451280e371c2f6871f0d92064c08184308aff2c8427d8a1a8a9b104c3b3424588ce178c2028de528561d04a4c8609026a478c12288c283a3211c0e88d07164230642a68d7d0afe54ec387c4110bd2033c27086cd0e1e3b523eec5e3113115363ee884703a22c842c0953b0a991f760e88847164230645d485c10fb907462df84f3108e074460b8d0508262c7c2f48581114a1b3476a80cf0e1f1b2408181930e3e1c3a0e8c5bf108e22ac2c081d1108e16fc2a688aa8e8350ac35c86bf0b9a47446f285e30b321d022a6c54d08261e6a2a6c4670bc62fbc20880cf114a1c7c364913525ea16cc30e855a83a316fc2798847112607442a68b1f0bd216048d5454d9126211c27985bf03a2174c455854d0fbb104c2c0879a8ecf119c2f190f721e608ac1148103032644d496d86c90ece156a2a6c5bf169e16046e985ed17fa213421a87b30fb907462f481d1182e341458f840f0b0222944d386cd1daa1b2438f8103032615320e8c5d3115616040e8841108262fba0e8c4670bc617b427089a71096213442786c90e3e43dc3d987ab226a4bc408185b30456156c60d8b4f0d0e064c0b781d1019122ae57f8ad90822547c3cdc6cd09c2040c3cd48479aae13ec54c84f31aaa047c58985bf226a1b2442388a58b02138244ac3ff01f61d6a048c411112a0242449c893114a)))) (q (q (ReplayFast.packedGroup 6 0x761f483e71961006e00d88db003a4fa40b0c02f181a00bc0b083af0bd232fc1f49597066e1ffa0b0c161005e355a00ec02f02c200742e08b9e803b174c00e8855100e355c2258b9e870f111460c405b82421b5427592c700b60c9a0b0c427005e058459d83870a0a287a1c3c427005e058400d88db166a16f40178add070e0f2a213c01b2296109a250cabf290a3382213c02f181a058421384a10a0a2534aca83868943253442f8386884f006c20a802f0bd2174c090842725aa51841ce858102ce128470a8153010607643d383371855128600d8415084e51840b3858125aa0e743114427805e30340b0802f173e35c42e084ff1ac20e1e2098426867f452c00d402f8036452c017410b8ba61034250402f805e042c56b410d8136054a085c10b005e04342bc4135834a53ea086c69f0baa16fc00d84f90bda13cc2ae8b3302420dca085c02f02c2042c2df84f30afe13ec19f8a1c821717542df85e9066e006c42585ed0daa15d4302402f805e042c3438594821713ec34f810b148d00be08583870216003c2df802f02c213ec52485d3148210343b3402f8216043442590f721e6372c38f94510d92501c0c985cd001e19dc00d85e9005e04d447d8710826b04d490c80928d8303745b8410d821604341c3c5d30b7e17b427d8852821b042c007801b109a1ecc1c394a902190e1e085800f070e0586a54801a8217042c2df88b682170584387810a82c30584360810b00362154403840d122a2fec09085e30daa509c9659483099209c20b0c1610d82302208cc3e9075e565a089c11302320092394c34118c91b062ea85bf003a1a7e42585e9066f43cc6e5871f28a21b2487b94070326371c0818827012506ce1a48b7082170cdc0b0810b03660e1c34341b3836616562e98594836721343d9810daa820ebc394410b82c20cdc00d810b0bd21dc44628adf204e165c08683c32a863ff2086c133062206cc3e38797021a04847a845958b7e1652085c2d90bd204cc2df83110ee22314343810b07861a7c7fe410b87f60d94173828b04ae0c1c08587cb0fd213e41ab469f909643dc6e394810f191a1e2ea85bf0039165627c88cd0bd90cde19b801b0242178ca13815102a613242ca4387909a1ecc2c0834b075e1d0219bc3370036058434f82ef0d8603c41c387f30d82550c22c8742870f058400d83370d3e1b0c201890910da1d1402e82d90b7e174c34385ed070e119c34880b311dd1a1e42688550f66201c5fd90f50d0d1d1636187448d3f006c0b0833705de03c406986c30baa16fc34f86c108b21d0c00e878d9096213487b87b3280e070410583af17351d0e3a18ff48d3f006c36189090baa0b9c36e81330b7e0c444368ff50f1a0a2c1ab87e709de45ec17386dd21ee43cc999945104f64d4434f95911fe51e36361886d0e8b3fd494f8743899e3fb219bc16100360f0c1df81210daa0cdc06482bb064d1d062ea85bf0bda213442a87b3100e0d2c30f959707d22dc2394c5810ba616fc2f6884d10aa1ecc4039541081a107c45983e9168d187602080bc874b226c1d28b0c82c3058430e870f89f20c62383c1d90106054a311c84f0f560764041923e8c3b006c20a816125aa048436a92cb226a054c193899d1b4915d60909134866f048436a94f902421b5419b41618aea05842fec4f9182905860b08575065313e44c541618aea058400d42458252397c35786c500ae399473c80e502320ca20b0c41502c2212c426907b0f660b646eb84f9198d05862ea85bf0bda05841224575803615d420a81210daa527c2d6c15102a6165602080fe8aeb105416c946e87174acc36341df8bc61ca48c285b9112a077c23785ac85871dac1fc87590d860c2c183838b05861c0a1b8c467081e08ac1148103032613ac40d81910fb90b3605282cc866313cc27d8a6e844737942e685e30446369406094a70b2e0e340c691e3298a497a066c0cd21be398a137c3d914c9019690c948a8037006c67d857500ca565400d8575001e019419885bd19b5019600d8575001e09bc50f806510722bdc2088371159e11ec2938adc86e3174ca42948f0f6215741b8426f8c3a16542ba801b00ca160420884e104de11ec2fe88d68c3b006c2ba800f0b2a160420885d30bda1384426826f0d961ecc6709485177917ae44883aa8b2b006c2ba85eb066210442e98065003615d42ca82010bd2217445280cf0bda1dac2fe942b0d921c7c4258a4d0f1a04d22cac575003616542f58623173d17ae0078cbe8b2b226442e8a370ba617b442687b3114e2aea2bac01b19f6019400d85750b7a35aa2baca17181a2c5c2c0870e88575594218442782c21e6a212c46701250e1e2be857486c714d405c42278e0e3caa00dc01b0c0a0194113876b003617a48d541358bc6024c6ed846f0a2604d2113c01b0c0a089a122c4f309f2160459942278036253400d85bf00ca285c27984f91a321c3c614413d9bae331a00dc01b027a05862f5855d15be0dcc209842a827b01942df83870036058423382230ba617b4425884d01261ecc09e84110b2904f62e985ed08ce212c04990f30ed6178c27083ab0d9244d48ed90df0e024e543428227096622549d383c1027a2f2a111c76b0b9a3694a53824482c31dac1fc87590d8610d438987030cf21a44a5883d9084a0e74aa2401b89f60e1c0328a1710a6) (q (ReplayFast.packedGroup 6 0x171c609950b182615dc05188268aef3a0c2d78576908b2e944db87431a01208e39293c7251915de61b8ad11865097e6628427013a2114427825f182641cc176c72b2676000212fc427108e038c69983ff1bae1ec487b94071b8e01843da882f0f6e208c879840b0b8e0fa42138dd51b964ff479f880f26761ccc05782d505da41ec6b983d70aee255412f8d66909f33141b294ed109e2174429834116d521765d285cd080a086c8948e0f0619214e2e68405043644a41868097285121164228d0084bf097c348858b1cf5213e2068dd4908f2e94a398d32908b0cbc662480f83fe43cc3fa8dcb0e4238c20a5c827023e03c4051814a813b02746b7433f85b20cfa3f4c11b0295085e0798401042e05e434189c302960b6c182c11b00490a4616c9117060a52e40a5409d9aba02746bd880f0fd23cfc8a5831127d204cc5d28291069e2f52420c1210e4d209e530908707b2068c0d3824101ca5032407c80f192e0d04674429183fe0a42407c34f0692312230fc771104d0276213861f0f9602748a58c12813b100c9f48771174a26dc04e46f981ca052a30fcd7b067a34021c8c47101250a461f5840d0c3e20041e685db07d6171c206861f032a086485e87ff01c2055c87b802d045502762e3809d07d610341ce819511e2034c15a9166813b048418881330df2203ca7683d704ae02741488391003e20da37cc5db07d6171c20681951eca42f437c8218907f00540fb458f8b1e07da219d325280627d219fcd03083204740d181a7067e03942194839812e0092148c2d905210dae08d836a906f05ec0c18024906317348838827a856510c6f2480f85b253b479f81290523027414847f384ae0edc43247e9869e0cf462b42db85b650323e8ccc5066634021fac3ff07ae0f641ca874b07e91f2e6bd834919891e9e1ec83d7076e463211fc58b27a108f611e823f0fe918ae209862a8a57172429545a188ce476c9c04577888215dc2d092308e2b421c08f89e125964b74960456ba7fa222438a452f8b561c942b5888f0f0614ba3cdc11b28fd1e363928af88ecf1c94583475f8cca1cb434c4751875a1d0a3a2c3670f611d0e2e3840d1182038406b861f217a1ffc87b90f3020f4a34083421d87fa38f40be8277043912562888494884f2c6ca1084268e2b1584a634427963650dc2138b1d0e2a2c4a3a0c5c72b3d1c561a48af4820f501c6e38157020e1aea213c42716391b6608f8150884f109c36c8b128e23161c8c846d9867a2bf2213cb1d162e515c21384fd14311a7e4228f768b2b154c2ab85132242221a213c427095617242ca869f0d8a1d2c090810d02a21cac9d880e506c2085234fc2d908061d7c18394b10c921c64090821527611656059923e8af31b9c815447f964e52c2222c4030d8a18ec3af405d88060172213c4f516290176362805c825b04b444d4387870e2e4c0b88bb6870f05b40b78d488397105c0e543258036042c0508d6c80a7006c0858387084e111436785690b7a17a423f85990b2254ec1d788e3081a223c02991390cf20c9422d8483096a366a222c42700361b3c9b3879e884f0e1c21385790d3d109e2e9810b003635b42ca884b21e620d4213847f0e4a4a346c3853d10de341a1c3d455070e042c00d84450af22ee2222c6d9070d110e54e80d9197d0e1e08583871aae006c22242df85be00921c3c3870216006ca618d88870f1a7c08583870b824d9c5a943878d3e15a400d810b0bd2110c1c34427884e30321c3c427070d1a7e00d810b1ad90ace02482b28d0f047c84392cb09d639ac71e807d048d19661258f168c470f64a7545958ba244920f9c1f3155d15d65fc834917b1065e0cb8d92879728e46eb8a7286ef0a8c83c41978e2e0dda085c4fb032e16fc2bc810a82330f741e983948217042c0cb801b0b7e15d408c8cc28217042c0cb85bf003615e455083cb083a17a436183af0e0a22cc3a88ba28aeb201441488b6821713ec0cb85bf003615e42ba8aa10b7e1b640858b9507d24fa465a45798ad21c9484445758b7e0f9c08544c594da375c51941cb8b9a529c0e59460832f065c00d84c381421b82222c5690bd2110e3b59292832f11142218197142e15a42e885bf0bda212c8798d5f1206452c67b4445832e006c22284f91b2d111650b84438036065c1e585bf084e17f21e5c4f91af10f263698700867f04749d08d02833b529c43d41978796452c00d833f079652a42e98d5b0b7e16042f6884b21e6109c39293fd10620f2448f85bf003616042f6884d105a212c41a85e928c216442cc8c1b02ce4004288853d28f21c5446c853b033a065c26184c50cb2110a1e5c01b088a1cac1e544458b7e006c22285d30b0217b442590f30aea30741b38d0a8aeb109c9468bee888b006c50b844501431cac05044458ba611142df85e90e0a17b2086c11b02191116222884a867f0cfc00d85750af216fc2e985810bda21343d9884b21e6047420c8d5b069652fc8a74579942e15d619f801b295216fc6ad8c09084f104c8e7433f8b7e006c21385bf00360cfc2e985810bda212c42690f30f66530c6ad928d27fa0f1c8b08d08867f16fc2e985810bda212c879833f088b33fc1b38c10884f174c2c085ed109643cc5bf928d17450f2e0508a171ab50cfe9b3928d17d9058639280ce8037006c0178b1680370cfc00d800f02c1) (ReplayFast.packedGroup 6 0x9ec03d86b7024611fc726409d80b6285c04e42458ada421a0e1c0f11cc1027601f93e9013a06f47528d5d1d060af202dc163007e100c02d81c305b24fc420a82448387058c02d81c3007e45f41378338838700fc02d8163013a06f40e1876b0671070e9f4840304ae0ecc3b2839701e2053c1ae8188829f0ecc8c683d921e1016e04e81bd1d4a00fc0b1814f00b60b640e1809d037a487c16c824d2225070e07985cd1bca444c4ba405b829e00fc3b886c300b5053e04e81bd03862bbc1e18ffd03860b540a78770857b2e944968d728387027401f816327d2070c8e1824d81a606f47528340838702740de803f02c616949f4841b26d23a9412b828b06ca0b9c35780571ffa3f74214837f26f253d47c382ff00763cac12687c70f9e43fc40981c31f4e480422c900d13be40c416382bd0d463b2c7f589eb2079070e0df81c31aba2e946b983eb259910a60de8ea504ae100c3ad85bb0b4e0e641ee84292225169e0b38d5d217a2e922d2c09d037a3a9401f816305aa1dc436191c30853034c1a0d15d1ab9053e04e803f037a2bbc2d286c308520d04069814f06124dac0a145a5983e2d649ae8c32885306f45778341029e10a42b1c40d118110a66c8936702de10a448c4341975e2e2419a8b6a829f362c0a7874082c70d0450b8d33013a00fc1a093e9174a058c20a82d91ade304c2e3907b2a09058e1a087071a661dac01f8759013a531442e8563013a06f401f94c302c6469c1f785a50b4e06f46b98b5d03261f8442d47079a6600fc1a093e9013a285c383472180023df439a8f7e8e0f2e946808d7b1ade304c2e394530f0a3822311c121042a0c9a1a0cd5d068234ca25fc66709d50d0604e83a105aa06f41df834088531c1c6ca4341837a062c1a08f771a9e2e5a04ec03f013a100c21384bf0ed601949dd8623085112fe01f809d0d86016c25f46b1812e194e2c5877e897f12fc6ae42c3858626f22bbd2c109d619ac36886d301f515be361831b01ca046c238948325821b443698268897f00fc21384bf0296304a1acc6c306b202bc1db884512f9158e413803e897f15dc6b7405b80b62422216c5e30cb6156a148c6910ee612e204ec09d084e0a4406083b524250a4604e8427052200fc88d87a7288e0ce619c8d7a86d70c6c1b5809701c90dae075831b0cb6495c1b580e48673340419c8c6e82f7100c3a58fab07260e54180817b05b60094161c0970fd10a4601f8403013a109c14882d9082a44740908877231e01c40a942919af600fc04e8291142e034c9f48d011826514c44687b31a662e949928d72852300fc201809d084e0a44161436d815e52e2161cd7b084e340431094770672322c27a8c8284df1dac060826f05850a4688e812105210cdea0f873c84b7525418d8110822f09042d385a5046608c41eb81170222096c0b242d5a7d200fa111c0a3048100fe01f8cc480cb1dac884403f85aa00fc03282230ed6442421388530f62530c0b1833718250b5601f806504461dac2b18ba482c74cec0da8e970b221cac7e0856f02c5088e6ae822306da06f4752840d0ca60b5401f436d8446109ca8582ec86b725b40a94223844635720d0c1ef015e36820acc1590826176c2d5876303421c841ad87a284bf104c392842c8447088c752825e848f091ca30425f9d120fa420f87ff182643cc9fe83371aed00fe662803f00ca097c25f876b277634cc5d28d6f1ae631bc9e0871702ea0db225fcd331aba097c5d291c91002538c6b943c18b8a122a12fc03f00ca101412f876b29924f0c680832d18dd097e01f8223837a357412f8d6e807f00fc66241638e0a164499d8e971f8100fe032803f1ade109c1118ba51bae1ed4417885d1a660fb46b986b10af6146c12a83c1259a10fc6b380830d22058c25f42238ed6088c176403f998a34cc6ae803f00ca0efc58d83a10d632f040c583ed174a35cc38b857b296a1ac49668f890f6a31bc04185970fe21a4471f83788ca72e946ea8d6e8683062c5e08f76807f33140328d331d4a2c6c3a28133007e0d046ae403f8dba35742068c1307da107c40187830f56200441687ef0ffe43cc87b94071b9635cc0cc87230e2e05c42bd851d0dca194c1bc87ad007e125c52947458bee0bb2383c5db0f621ed487b854d0f56371c6c181030b061c1a032c0651af51cde3088f5c8dcb15ec39b42f982ea1c5ca0289f480cb1f2c03282f9142e333a17cc2f9142e019217cc06522961f2c3a242d581a20bb2032ccc500ca1f4417c83f9223a0b52358c71702ea52d41b6d12f28990b9617286a721d10be60de809c80cb331460988470fa2019497f82d5868a31ba032c8470fa22c6c20a80651a6621741f6841303fe35bc5d286b11bae038c9b387b10f6e1ed46bb90f320f6024c3f1878328a20b5423382f90dca1fd46b3836d0b061d22032cd33082a4b541ce94a728c2173458d841326ce35dca7d91e31ae615ec38b85db0242178c0d2884f0ec6514438f86c900ca4ab242ec3a91a65214e4538dd71b59213e447878328f9211e3e58d5c8e8b0ccc686474385d61fd23a0c92d1b5905ce0ab8173005905ae0b586ba809f10142e6942d009d15de12f8577104e109c68088470e8a26dc9b7874102ce034c3f98f3f0e85211e4cb94ed0e85211671d82dd0e322612413d3e9174915de1b294ed084e097c9f48845174a))) (q (ReplayFast.packedGroup 6 0x8be16b8bb9058606f44f6822f1b550b5ea3982c3864a2cda15ec2d70696060c00d821f07120af418d83ff08560b0c274442b8b7e13ec21584d507fe17542b984e1016203241b8837507d60fa45bc44e18afa15cc1978cd489ab16fc21d442b88560cbca95442b8baa22aa1c4c2d70696060c10f82bd07125154215843b086b15cc2be8d9a88570ffc20785d50036162c05880c906e21f0c2f5438986760cbc44c434b83060b5c10f82bd2a76006c6ab834b09d20e2444180b10853032421a4389881e1b3408186c303860fec18d856f0aee19cc185434b869615cc5d5842b19950d2e2ea85ed109a1ecc1a542d780a6060c10f82d700360e241ff831b08520b0e361856f03860b0c1854429865e2f721c4c00f2a1d0b5e0298c0885ab15cc5f2427b8b8216f45aa421f84f6060c02982d505ae087c1c48429178a1a942e0843b881e2402214c18304f6014c16a821f067a0e265d695530b821a5c6cb421f85ae014c0c1827b05aa087c1c48429003615742b9857d1b460cbc23380b119ca12f425b863d08b2013402887f3066a324a214c40f28aa24021fac5c10b7a2f0a1c4c33d0305087e16b8053030609ec16a83891762087c2e0840f0baa17a476a86cd0bda064c081884d0f66006c6c6823f1bae364c6c28cd10882233c3b8900c8713060c029827b05aa0e242b983b389f2361a1c4c1830c1a1a5a16bc05303060b5c19e8c1485af014c0c1827b05aa308430687cd0d2d0b5616b82d518860d061928b1885af0b5c15e8341067a0cbc6734341a8e617545928d970b02363c3aa8e1485af0af4a39832515c10b56621801a857b51cc00d4295852a0cf41978bea852b30841998bde84f71b8400781f284c717540b991c484b74714425884d21ee1ecca038dc700c205aa117c40b0b8217542b991c52a2e3b5442680610f6605aa0c1c14d19d505ce2e0840b0baa212c42690f70f66439411590e702e6567a0acc183022a20fa0a7c58b219105360a6805302b22fb40a780650ace15cc690822f0ae615f42ae83b50636344c864818308ce1ddc08a8e52845f21242b985051509053e03286ab28e61e042ea85ed109643dc1da8b7f045e446c06083d7080e053c114822b0326040c4d384e1189a1c7c36488fb047e495c1fa865103d20a52117c5d50bda21343d9884b21ee14c40de8dc7280e018467e897702d6326a0acc1590ae633f20b1c7b10e724ba20acc05317da33dc0a694730f0217542f68855109a1ecc42590f32a2e102c76a806103fe06f42708159045e0fac873959f0ff6055c01a80c502c508bea398b7e82d70fc416780d5041a00d40b541638d420b5a0a6c053064a18ac00d8bc7039a2c1a029c053029a058c50b8cf682c705340298163045e3774355422f94fe13ec6834163829a0c9457e414d829a285c117414d829a13a40b0c00f01410536117816302c2377429386e1029a2e32117c16300a634a2111c5731a75068e0d38b8e82c7014c0b181a3142e542c8438193037610442e98763111e44e46ad897f1ab106ee3928d5a8347058c02981a32a6e37740a686e0834f17040e641a39d9a51cc5cd416380a6058c0b0c16100a60c940d181cb141e13ec56741a3864a15fa0b0c16100a6058e19285d3142e006c5928725251a223c89c9087032614f45914161864a006c2e08163154228842af816082c7006c0a684fb166d05362b385c102c1014e029814d19de16fc0d381632a16068a0d3c24d19e1068e0a68053064a2bea0a6c05302c60534029816303460c9456493e9065e2bca0d1c0530b82006c1928b110343159c0b0414d823e421ca8381a3034e08bc19783351879045e53083d9210e0534a06822280a7058c02981a10376045c5bf41bb80360c945838b050ba21c941a088e283430684a8586aa8343006c19281a103762c1a0d0c1a10ad2192a0d0cb050abe2c1a029c05302c50256052815480a7014c04a8117065e052c5b840cf8ace15cc5df4095812a1cac0008725065e052c661409584c6096ca4981a904f6060c1eb83cf034215741ce88b280a7014c00d8325167a02549f49455019e0cf43928b44812b17a420e80530ee2006c2c88b3d064a0b5415e80950e56435486b86cb06731c946bc405380a60ce21a0c88f22725094843405380362cf49f4945500a6006c067872516310ce602982d50036421c56585cd0d0e518436886d30ada032444a42d580360b5400d832f0ae10b562e080cf065e1e3215ecacf09f22b4a131c3fb04b6524c07882631ddd045e883944901de03a408b427b84b6060c12d81a9014607c20b1c16304f629ec1a38c9909d2159c39290890b7e33ba13dc16314fa058c13d41bb83762e2a13dc27b09d20af4a39878104990af613d84e90ace003c1928767160616fc844427b868e13ec65041638676058c546424d83760e220b1c33b02c6135400786e10ba251cca93824d0bda06ee0dd884a849b159c37041638676058c00d83250dc21744471888f22725184a538a2102fa08940c9946482c70ceca93840902c6003c2748a230e4a269a0b1c32502c507361c494cb109506ee87988e282c70cec94d412987ee4eaa091d16909710476008800d0375027680f8ec7039a3e02031d029091e401202dc0a70136009201fc03f0806058c02d8203013a0b64489811d0832018c73c843b064604a407880e50cde) (q (ReplayFast.packedGroup 6 0xcbc0b943f38baa27da1c4d455071212845db83f30ace2efc2798373176912862ea838903ea4712004c40b0baa4394004822a83eb102c36b41b384f60caca2a81b303ea12842848ce119ca52d43d887b321ee2134872862709e6064c67393d119b1142627c8cbe89430cac13d9455036607d42058349094236bc26ac3a31ba912860d99455029e07d608581f5069f32c427c8cb883eb175408581f50bda0d242b98d508013018428488250f2e1e8400443318ace35320fac3eb0b82042c425884d10aa43dc3d9880721ca0834a69819302ce0e740fa833119720d3c61e433186921ca213dc0cf076a09ec0678c0f029e033c0858573180509ee13d84a106610ed606789fd019e042c1da8b4a88c30a542ba432b819e042c2ae94550656135423085d50bda21343d984ca89ab0cac5cd44cb8946332c262d4b51959128e6eb82291b0e05d469c432ba8aa157425185d5081617b442a8807063a0caa251c0cf066251542ae83aa8943053c2e98c2b0bda21543dd8dd717c912565a7846197fa053c60d441d8ffe0c721f9c40b0baa0f9c4fb43b584f60eae1f385d3081a27da195c55d019e0cc42ea83890b820caa1c4c10b17190cc60858bfa865717b442687b320d2567a13ecb4f296a306a0d9c1b31315070e4718cac82d744b453640cf819e05ac33b9495225210142e68dcf019651840bc94a70406042c2f485e70a4e089444581c32732187c6f286f3021d05ae2d180ce829f52d43d9884d0ae6167c25140cf819e053c13e8ddd229605ac2e9832b19963424a48948f08221ec4280855d21e60eac6bf432b868e0cec651427d829e033c0b584fb1b5633042e9852282d7033c13e8a9e829f2e84067c0cf0ba611840b540cf8656033c6ee8b9a819f179c19585bd0ba62e6c20b80cf046617b40c9884b106a053c5d1432ba296107413e8b73146109f68a5827d142e3564660832f19f909f62de914b00a609f4a5a83ef0f621ecc8798801109a0cac31385bd0662524c20381a9292a107c1ce85d32832317c38f855d13ce07dc0518110866333fc1978cc284fb285c8a5827c8657285c195950b1ab50cae0fe85d10abe14440b581751aae32ec9e087b10f6a1fb4417832a84fb2dc45bf832f17350686349861304f905ae8a58052829b104c24a84cb0ad5042e1b2816b001e014c19881a1029a006ca39810b16a90cc61b2816b029a103c0d0800f003651cc98181cc834317041b2816b001e06840a6423f86e60cc20b5c01b28e6452c0b5823f17b90dae2b386bc847f05ac1f9823f02d62dc211fc16b047e17542e085ed109a1ecc873959f006a212c87b90e502ae1674188895d085508fe0b58389197505ae0b5823f22962d3211fc23f02d60ed48a5836b081a54a46eb8dd50f6243cc39c9556876b452c67c884d0f66375c606436b80360dac604423f847e452c0b58349182908fe0b5914b0036511c604416b82d608fc2b98ba0847f05ac5d084a102d60ed4205801b0b7a545c76a810303262e7c0e68ba309e608fc5ce43b580360dac5cd416b876a05ac2628d6b02c7102c6eb81631ba90ed60b583110ae605ce2ce840b07e217042ea81ff0bda21341e6817282d712840b5801b06d635620b5c4a10ae6104c2e0801b06d606f44d381bb0a6205aa1b5c3ff076a0daa250c4a109aa12842a983491ae9154e2508573098b170426244a18942006ca238b9a8943154c00d84a1003613e4a238d868aa715cc2e0801b037a104c0e6816b8baa17042f6884d0f660fc40ff86cd1daa01841e6816a89c316ac55044d58692262a262c5d50bda21343d982cf07e2212c87b8365003606f4205951721ca0bac03090f327fa203a250d4471b25113620983aa8857501c0168dc685af15cc16b43f38ae633021e5c55d27a2557a1c4d44700350dde89e924f0cd212f21b5c76b1b4d00f60ab844d102200f21acc3cb15750d562628aa8864b15cc6c3401b864a006c18d8b18869752cc426427d84fa188a158c2ad05623fca1a0c0452acd0c6e29880a085bf0ddc78342bd85be463a114c3f10b820832014c6890d1e00a20e1c5cd1116290a0c0c25d282223b20a7d465174102de05b8552821716f40d0400f805e042c032800f068100be0078d7909f235b2007c10b029e00bc007417b88ce1a4425e4159a91a375a017c065005d04f62df84fb0ba654f42f6400f83060564085814f005e0ed41f9813d001e446c06083d707b21e9c0bd81c306d60c2a09ec02f28e6103c1da818109f2262c09e85d50b7e1ec43d990f7109a08a42f6819309e615740fb80b10ae6368a0c0c5bf09f613e42db87b3086105660a780530bf9053e085801b00ca042c00d8183057a35c41da818128aa1a5c1da855d086a053c058815906a90b5e2be8cd483030c6c0c0944901d203bc13b865b012e07ba15ec01b057a060ca399455001e0b5c55f833311310b5e2ea88a10a0a1efc41087b309410af6085818300a60af400d42c3814620e215ec0650ba630bc481889110524714615422f854207da085c2bd0dc2087c0c18053045e0b0c08582d70b7e06f4a39834b06b20e2421d857313f61d4464743898baa033c455434b8b7e102419786bd12010b5e370832f17ce0d6419a8bd2821716fc0858ae1081217a4382890085870af46ad422f857a1b8410f818300a630b46c482c3045e33741ac83351911) (ReplayFast.packedGroup 6 0x42c0b5824d09f230e2126c0cf049a13e461a424d819e13e49d4843316b505ae27c8c06804f009ca308167019e05ac6068d6d1ad616f40fad10f21de20aa0b5c10b1a59009e0858d2d173e053c6b5401d87da0be41258bca801307d400e8009064a15cc27d8aaa8013009c0678009003a07d4a9d816b0b320dcc2e9824d0b1617b442590f3089a162c1c488b8849b13ec45e416b803a54ec067816b0bda212c87981f50dc216ac6044027803a07d40678c190baa361c8e2884d105a002420285cd003a361c0858d390e2e54eca3091291b9e059c0bc80cb004d07d60fa8009003a554c175888283eb07d400e8009049a0bac2798d54849b0024a309129061a07d400e953b019e042c0b585ed109a20b4086946102ce13cc69b8d81221e35fa0fac01d1aad009e013852883871c5c1d38681066e5132091c1230df905ae2e885d5183904f624b82ab10c5007600e81c302d6175409e85bf049a07d42f684fb2a55093609e8162803b05ac09e801c838700240b5840b0baa04f400e85bf03860f9c12682eb05ae27da126c3e7081617541b589f6838704f40b58009003a17540858355049a212c17590f3038632d200ec10b003a32c466d85bd059d093608584f3195d05ae09e80cf17c616fc16a810b07562f6a09ec13d0baa09342df816b063a042c1da83e904f622d420587ff21ee08ac08190e5032643cc2ae83a3226e555c3648448876b13ec546413d863a0934067810b076a4724402882902790ed627d8a44871302d494a431d801209340b5810b28c244a4186838908160bac1da831d08e2024c3ff43b59a5e102c2ea85bf07d213cc2b98d2b12810e26004816b049a033c08582eb181e16fc1f484f317fe0e8c2b980aa85d75184894830d012e166432942cf88161754167424d849a0bac205816b02160e241da85bd2b2a0c743ff809308ce14046cd43b582160e2413d840b0baa0fa41d1857306ea086455d822b0326040c1e54389868e2a4a1b9c009021617a430f424d80125184894830d012e1664175840b0baa042c027816b07d206f435884351a5a09341ce81eb043225047e88ec3200216f412584911019093621a824d0b7a366c1d18ebd09223fb2175c0cf181908fe2e8823e84f70fa4126c40b07e505ae1a3816b0dc25654126423f8ace27da0b5c0cf07d2042c0b5827b0d9e00242e9859928c244a41868097047e157417583698ae615f46cf42eba25251841868097096e01e4393427b82160bac067800902d6174ca309129061a025c13d42eb8b7a16fc8968d4884f70fa42b3823f881617a4a8b8ed51282040c0c9839d0e4e163a0b5c5d30f3e392c2f68855100e09348e48c048157174c2068940804f143c28893990bc61b82004c009004e02ac0b580cf0712040c08584cb29761ec20b5c0ab004e00240818121047e17542e0810b02d6132a11fc02704f505ae3d887b321ee213411585ed081e2212055c027047e033c0138b4f0baa002408181211702103c11590f7109647145d540278012040c08580ab03fa17041f5802702d61754205859d04561efc87b87b30ffe439cacf887d06d2375c17592d715250da6055816b0baa0024081840b045643dc3ff859d004e042c18e8a6882d705ac195c0cf17b905ae01380ab019e042c1a3832a804f002401385d50206102c11590f70ffe04840b5831d21ee212c2ea835582164714659416b88160cbc18e8182804f02ac00480cf02420d5401380cf02d5009e06780ab001204841aa840d004e0c721aac10b17b60cbc0c1402790021ecc013416b829e2f9209ccc071206060a055c0090206033c08580ab02d61754205822b21ee1ffc09c8a2b09f62dda0b5c41d144d02ae0048103076a1754055413987d20d1ca6983a3145d02ae205822b21ee1ffc085812101560c745b740ab865e47240c14009801205ac0558a6d09f63322055c0cf001205ac1b480fd02160e241aa80d91e1e210c27d81391a7202d40558c7504ce19621aac5d50b820d543d887b321e621342f6855d089e16ac1b986e087131e4c524436982d6002411fca3309f62ea20b5c0cf071205ac2ce834709f62f8a0b5c3890b8200241b485d5021610ac53481f50bda1574538823f02d62a82215c00906d20e242e0842b2b3e375c221442b8baa1ec43d990f721e6213421890e52aae17b429b8aa086d30e24004836887130e241a38b70883b0d1c5a34389801228c21b4c0cf02160cae522814f149d0b3e1d18790845315f46a141738baa17042f68697109643dca03884d0f6617041f88229059e037c0ab90f703fe104c11e842a8013042c195800904f605cc1b48bab1996361c25187b121ee43cc2798d7f06e6501c6e585371b1d0da62b98172836734dc2a68d3c82e7002413d85d50c1a042c2f6884d0f6606cc004810b04f6175430685ed109a1ecc0b9884b21e643dc1958413280e51444d381930d921c7c32a93fd175909ee067810b092906ce5d584a3199505ce25184c480130cac13d81b3071200240b183eb0b82102c2ea83a312824c2c05882d682c7042c65540098712102c0b9814f06d20cbc20e8133037a058c2058008883b135468d4009883a0c4436e840b0baa43dc87990e50ec614dc2be800886d30fac2e0840b0baa07fc30485ed109621343d9820d041e0da43a141738712042c697857302e5002687b800882e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d841d381ff17410076004822f0496545c0ee801c849710a45a5422f881a174c1f383a32a662d5c0b58b54844f0edc41b862883ef2e742798b9e83eb1b5409095072761077e0858304802f145400b41dd8ace003a0e1c1c3042e00220e1c98b09f22e7a0bac621021a03920b9c65b0aa905ae2b0843682c70ea4372415987ba11fa094c5d728c904763028b308227060c679400f86ca003a085c0eb05b5037e2f187fc81ab176c1ba40cf880653aa060c3fb10ad0206201839680fb052c0044053867e014a00ed3471729002600e8cc1010201f406a85bd003a00243b581131d6e15cc535847b1935020600e80cf0182157416b836b05d60202060c0df00120fe4085807d0ed64eec74f80c1003a053c5b8946103d6079c16f8c3e81bf00740b1407d803a331c2b9811d02260024a3081670b9a01f41fb80d50b7a1c5c20983850dc219dc6e780df0a9d047603e801d02161414534407d823a044c06a85bd003a51840b3807d19c2104c38b84f3070a33641758ce680fb042c004801d022601f4a309129061a03542ea85bd082607348e286970252212c1c88ca480fb157403e82d682535184894830d02f2529c1fb91cb03ba07ac12d8cc2823b0074085834e8227007406a816302260fbca5a81290f620b5c212836a822700745b840d5865600760ac811d0012044c06a801d019e042c027876b299252a433b8c0f1fba3d440828183049631520acc11d01aa141427d8dae823b007406a8a9e81bf1b2406f411381aa00740678113023a17545d09491291e1ec4aaf84fb0aba159c879844d1b550476067801d01aa044c51c835915761ec40ac8ab30ace109455041138f32293a06fc4c91c71035600e8009019e03543b580df0402173489494c91d6e46bca158de50cee502c14080cb0d7e1ae4089811d1ea204140ef86aa823b13ec60641138ae61daca308eb714fa50bc0f5908d06263db206fc0d5003a044c08e857301be0fb400480fd0ed616f4094847b2952089c5c24113803a035400480fd0ed6033c0898e5d1e55037e00485bd019e042c0b580df0ae611eca54818281bf15cc06f416b82161f2452240d581aa05d418c40d582d60354067810b02e605d40e185d5029e471442590f30b5610945e241c3829e2d6a0bac50502d505ce2828b99180e15cc272416b803a2a9400e86b4823b007408980d50baa471442590f3023a1382089c01d019e042c089411d884a212a06ac0cf02d6047400480d5003a042c027912902e61daca6494a9285637947ee940b0d7e526414086991db631a20b9d46102ce0fdc2de857302e6175423d91c5109a1fbc0ba8717289a14144a2911d1a3105d62828d4682e71414614416b8a02047600480d507ee16f400e80cf021615cc08e8a4b1522175438b85ed109a1fbca308167289a296ca64911d15721a5c540414d88e210b208ec00901aa0074085946102ce13cc08e94c91526070c52e411d89fe0c6206ac573003a033c085811d01aa564ca4785d5103d03562de8a3514962a441f880d4823b007428080cf0216037c1f6811d146204a62de80d582ea035208ec4f31499037e06f8a2e822729140a78a2681bf29140ac8a92803b0024085801d0aba07d4089816b02e602c4393814d02aa0cc408e83b90252037c0fb8567191d05ce00e800903ea05ac2b383690216083c089855d009e518489494c929520c340b99241012e07de12581f19d720a5c7e4411d816208bc8644113801207d400e855d019e042c1fc876b27763a7c0408573041e48ec0b9408181621c9c0aa80c701fe012402681f12322047203ec0b107ee0804a3094a722521664418817901d209dc03e83b903ba10841c183e305ca044c23584bb010219a4307407da8c205e489482770b32013c05881f700f601f425d82c90c1e1cdca4c8a4284b7044c126c5e308e21652107c57d1a8907d60b58d7509f235aa0b9c57d18fd05ae2b9801c829b02c42c5872702aa031c077865b03e20c34358846d08b21a2c25e40df80ee0dda06ac5d5069617b2013d07b179d007600480cf02160fe400e94a90ed603049dd8e9f049a009c06a80df02b22dfc1968b6081bf48ec5b2814f190d03565f6832d1795009e0fa8d2c803b002400e810b004e013ca30816705d6035406f870f029a36bc64681c31b3905361a28c6a81bf44a4a30830d012e0ee416482d304fe119206ac0d51a9613cc6a340d589f234b2013c0270baa007429881bd029a0fb40b583f5131617b40a7884b109a281c87b87b3280e371c107820d00c2035406f81690d7505ae27c8027026605cc5cf414d804e007429881bd0216096c0b5814c84b717541fa8b991336096c6a8414d826605cc5c9402780120fe400e80cf0216009ca308bfb02ce0bac0a684f309f230a20a6c79f185e30ac611869703862fcc88e8bd0804f042c0678bfb181e053c5a6401d804e0024067814d29521dac53280c12776101c1ce801d049b51840f59026803b16fc08581f5003a05640e68ba283ff1c5c4118b7e803b303c6088717003a208c5a441f597f605ae0ac8b8c829b002401380cf021605aca3085d302ce09340a684f91af251840b385bf03ea35d20a6c1ff0b7e13e46a9814d1aa10936a3081670b7e2fec27c8c39186a1c5c88783851066101c3c389f9289a2f5a0b5c02702d60ca40acc5d50b7e05620b5c027019e) (q (ReplayFast.packedGroup 6 0x5ac5bd414d82d6337209ccbe702d62f9203ec31b0dc2525403e9492824f0c6c370946b0205048e16383bc8207007408141098012359a083c0091a7e1c5c6c84105801253b2081c00923fe0382045c08b01db002474240d780120e7a045c009155a29dc1978a88803b00b434e831b0dc2100400e82d9082a447422f85b501da196c11c802d003a447c0f59460803b00b418d86e1003a1624292401d8012041c081801d01ae00b434e831b0dc21004100859b28c244a432194c5248208dca1c8a431bca022c13686a707c6108408241078206007406b802d0d3a0c6c370823708b2166ca3091290c8605e40768603053621e2081c01d005a0c6c37083b90f161df4121401d805a166c004831b0dc2162c00e869b01ae518489481eb0206022c52188152556041630a8c9118c5040ea6280d6803b0c6c37080d70a8e1514016869d1bba27e41dc93bb07ae040c00e80ed252234548f8410381ae00b4a6283b906361b842c58019299244a452186c52246073a075c00918dd035e18d86e110e2518489481790c061e24004831b0dc200b4894946102f2180c3e2859b03d607a406b869b01da1a742f1847124ae05342d98aa309ce479c1368615192e13f464540d78b360c6c370912928c205e430180ed10e21a749dd87c50912178c40e814d00ee16cc3fb84e68117002433f869b205900b606b808b0d06006401681c9005a035c18d86e10b12022c0d5824c805b0c6c37080d7011606ac20085cb04361ee42c482010c2e4f7c3128513005a531435381c481af038400480d706361b8416c8401024e0b843eb86c312121b54a5887d50c92016438e870b0039035e07580d701c103ae0048d3f1b221c5c6c58d0d01c251840bc91290c06059c18d86e10c2e307c082800908e2024c67a882b0e3e442c3e28d8281c3002455140d7867603560048d00819f00246ae40c980120bb2062c009021102ae0048ac280fb0f3c73f40658eae146202ec00905c1014e3848518805b4e44356401b8ed60194016400f879e08ca005c4c91b750026007801b00120584004800b09d100d60af818c805f032c445402da9aa4eec1ec80ce804f5264904401d8cb6517c012400f8036002e0058841001d005e00f8226801f002c013802d0306103c00e85c100120734007810b02ea004400b8d30805b0024017802700a6305427c8c0c804f002c01385d5003a170420987270c42040c069822b247a1aca013c02d0012009c005810b142e05d40088017182100b600e802f037a04cc2b3807d004e00b42088a1717d900b6013801d005e4ff4446882d13ea285c61a84f91855009e017800b003a170400485e90ee200d4013818300ba003c0168d4104461a5a016c5c107d6175421d833d01aa354c2018370804f00bc01a8413004e00740a783b31b25009e00e83ef0baa06f409988b50746009c3ff880104321ecc016405d8826017201ac02f001200d40c180ab043e104402e40ab80a6301c19e8bfc806b00740a78009005e052c5fa8c35067a13e460c402f801209bc01784130baa00740058009016211dc1048035085202ac69d91c5034606cc42540ab83060074017800b016217047da83ad087615742b9833102f6318202ec1a7003900d60178413003a002c00480b10b82053c01a81cd1b1e162c23391910ff212f431e85130d0a09aa01ac3a31f6900be004826f0012002c058802f00a610a45fd402f8012002c00e814f0296306c004814b003a053c1f786c3016217041d1840d032a08fc069830926d6464c61840278baa102c064400b804e002c27c8d608017009c0058d68804f00bc005805d00120b6420a833f003a15f401a85d30b82009a02ec02f001602ac33e800b0bd21dc400490310d3601740d040ab803a002419f8311026630544df8d5f04c635d2017c02f001600740de81330afa285c01a807d8ba617042098ed50d9a17b40e6884b109a003c3d9802d03061a5c69a403589fe3052017c5d3001600742e081bd026615f403e85ed1096213487987b3005e104c76a86cd0b56003c0168183020e1a5c6a0402da1e643dc2e081fd07de1acc171823d018a00d40b4802c805f174c2f68855100e212c87980ab2392238c01781388157308434b8bee801707d4004826f01d601f400e91270b82073400780ab001634dc0c1843b0ae6083a005c0ab224e053c6bf800b1b3502ae89385c1039a003c5ff814f1849002e2e081cd07d6174c0fe83a32392065485e82192a6602ac3ff80d701c205a4030928f047a002a075c1f5001209bc07541078306170421d84f30aca003c11440eb81d615f40c18009029600742e085d3082217b40e6884b001e0d9c5fd40eb8012052c00e81330afa0fbc2e0820903fa06f42e985ed1096213442a90f721e61ecc40386b305c6472401a816904fa104c6e39407079a0314016c107005900760048217003903261d19532803b07dc00480b102aa03c40758175002e052c3938103003a2d4c9a38bb8803b16fc0fb8009038602c40aa80f101d605d400b81f502961c9c081801d024607740648b8c83bb00242148b8e8193032488441238012070c0fb80b102aa03c439381dd0d2207fc18a914d23de4e3c09141ff8012070c0a581f701621c9c08181f502aa03c40758175002e16fc00e8b9a83bb070c0fb80b1001207d40aa80f101d605d400b8ba30ace) (ReplayFast.packedGroup 6 0x80c29a84b3038e3a2c28a80df298a1734335804f23bd047605581030396017405b84670b9a101404587dd226a531439f8190820f119c0818405015604cc0449191096a14d4348932d1d1606bc9e840b7811204742cb81030b32173405581cb00ba05dc04581fd016e290c33586f7077e429c17c8107068e073205bc089023a165c0818009039605dc05581330116526411380b7035e042404383631dd102de04480090206072c0bb80ab0266179405b813b1dd2021c08442278116022408181cb077d07f6044811d0b2e040c0e5817701160efc8544103820608fa0e7c22b067607f206dc0db0d81040e08180ab09fa0772081c1030116090a081c1032986033a081c089001202ac8a5827b02060cec0fb410387424922055c03f01c1022e01f815a8113377405585890b1641cc1258089039e0cec1144089815616246ee950b044e41cca49824b0b1652541e783d904720224136808b0206096436191d3061509b66ee90732a1602ac2c49493079e0f6411c94e5011502260829257077a03ac0448ebd1bd249a2125c0ab0b12542c070423980ba0382113c0ab0b1209b2055c0ab0bca127a089cd691ac213f454d40ab9bba033c1369073044e02ac089822720e6472440087b3296a08e405582279bba542c1368103049502ae20483eb04da3774a858105083e20043d9833b044e52d4055426daa16056a135c2eb049507fe13f826b04da0cd40ff42f985f2425c24c909885f3123424790a485db2a9c27a8aa885d744ec11f41b18216047c530908707b206b40d781b124fe1be2172cfc51e1a06fc7cb42e3875e319a0d5c18b03550b5e7d182d71d8d0b862678fcc85bf11c4235859285b737d40cf42d7837e3e0216ac2d51fb218cc7e642d58c6e18d480442cf8b2602f4238948320d64b6c31787dc855f3efc23c8fbc85571cac00082a98e4a31b214fd09b09a23cc214dc31b1b6509d638b852e83cb16a47aa41a98b523c520ccc58902ff0c6c5e24129807e0c640948ae322222d6a094c31902522d048888bc2825304a4888898a82534ef4584840927fa223c89c850b0251058ea318008827b34d40b88bc2822f15ec0b887170742102c1f385db23920aa48378801100614743d6872303321fbc3c1803306f2058c31b813c805f05fc01f802f022e102484381931aca4ff439285d7111e44e429e8d6282ff421c0d48b15007e172484381ad03ca045c0bf88010f662e7499e8d6283cb529c2fa417f88962e7208bca171aa9044614f85e10b960c340bf81111d6900be50b829b005e002408b81e5210e064c9de827516fd07960f285f7277a33fa13ac3eb0f39079629893bd0d55045e9de8cf6805f4ef42f08203053e285c53090872a16052c08b85a307ae0f3c13a8715230e387c0f2802f027233da017d3f3005e0e5214dd3bd19f909d62e4865e8367161c0d9425ba54a21ac8fc423b8d8e177c28f84c70c3217246f383f9040221a473f85b91d664d94157419f9c1a36e40df8e2082ef00fc082c10502b70314070403987f60f8c625803901e203da00bc1530f36005c0ef410fa5b64b7408741578dda1b9c37790d882631454a2e88dd07a20c1a07bc3d125dd030e248898e80770a6c01d80c31f9a440c39d8fd88187124c07b403b82ae00ec0ad80c281ef2024898825a8187019c0bb80c305564022061c65700ce08ec07b87c721fe1e8434a8275033e030c18882210262479447440f780ce05dc31686570476465c5f88e3305ce0b3c41e883b0cda43fc3d080c304ea37ac0cf802501ee0c44787822127890b3e12d8487059e40143a5900c859f191c2ac90130e96406a155c2ab0f8e2fc4719903508aa3c9a155c65700ce08ec87f87a10d2a09d46f5819f01860c447a6822102610a6e14d823708ad0a6ea6285208043000414d87610002019c01087d90f4a4a3c390429b9efa3f8c0ab806710e60082104c1bd04125372004c009084d0a0e004850684ff0024734427d80123a2213dc0091d0509de004874c84df00246bb426d80122a22135c0091559098e0048abc84b700242c2424d80121432125c0091749090e0048d32847f00246b7423d801235ca11cc0091a4508be0048c12845700246c542298012360a113c009152d088e0048cc4843f002466f421980122eea10bc0091475083e0048b6a83ff002453141fd801234720fbc009171107d60048d0c83bb00246bd41cf8012345a0e6c00919ad07262e493e0831f063c22941c3846e448a0d9c5db087106ae1e2889b015a3dda0d3d0171ffe0c3c7bd41a39efe120c7bd41a1818e0524a6d4183a0263b1c7ea8283200905060a08f1a82f701cc23a417589b6150a0b5c18b0d3d05362e58e3c807f002401f4139801200fc05081391a620e8ca108349029905a6299861b00010586058869a827305a409c8161014234c20b0c14b074644b40a6816b0242541c60893b10d9205820b5c3a302d605843658b87078234820b5c33d17ed05862ed83a30f1d05365e283c11b6504e609c8cb516de00240fe803f081a1c942eb93fd111e224489c87c3196614442b085c502521f7c29d81930982116c84385df129e2f6a09cc00902d200fc0a68138829f002492a803e829b4ef466185d702d6339419e8ca2827304e42ed8161029e05342e183a3091504e65f385d7027105a60049421007d05868968ce2829f))) (q (ReplayFast.packedGroup 6 0xa7c2678f2e811312e423e802e810f11040174085a282062a02ec3bb1d790166a1b803e809f164c2f9403980723e4423c8f8e8073120c2478f8a805b4feca31802c805f042402e8d5500b2013c6b4802f181600e42058b151ac641145ce93fb069232f202ec1090eda515c084405982122a6c02c8a9b010a2e7465e80d900ba3554084876d1671021602e8d550212379c3f58641010e021411d40878212016454d408580ba35543b7810880bb2a6c084805d197a0166a0080591ad1003610085df0b92133404381350fb6219c26e800c80bb0d1c54d405989fa358201cc1090b924f8401c404f82121da42e48109284600e201dc6ef21b500e626f87251ac900ae01f80e10037006c27e823e8043172c954821b259e01b411a401d802600e200dc04f001202ac0ee80210056006c055813303ba0084062802b003a1b0c20180d703fe0bbc48482d901a6493473a804b2962474c15e866b080e16ec0678195069a083a015c223068603aa010c0ab009e077404283b902660edc09380210056493473a803b0d86100c36a890905b20ad4147832680770ee409983b7024e0e740e7805d019e0cec92481f680571b0c18482c12ab100860648531077204cc1db8127051603f4076802b0daa0164aac81ed03c2079c05480b502460b0415d8f211e263c447918f1900760082042c08501560774a178088805704cc01540898266041406281270112100c36180931e360504185813723723d0a049c133020a03140938089012649348f0813f1e85024e09986d512120bbc12c91d3064e3d0c15b8874811304cc07e802b1e35021605581330112130a027c085009d021e2f2819d0461013e117804f019100ae06d802b043d02160ee8087007e0384a54815b010a50bc1ce823f01aa090c11e8e7702e215ec12f87bf0f8209bc41687ab0a3609540ec843f0212020ca6b408581c203540758243047a39dc0b8857b0f821eac0424087807e021c06781bd01c2031412183a129fd021e11081bd022600fc06780e104fa031443683bf0486032448a87ff10021ecc0498425021209ac043813b1d79044e3b581dc81c70ea469a40dd81ba3da423c8f6a81bb123c2418f66817f0b1c34d40b985a6504c16440b7855e123c2418fba812304840a840698b9200fa02fc26723ee01460228154805700ac13180e3042d00ae06e80d90431008e275800d80be00ac0068023082e10641e783d70112013c00485e50a62047c11685a100a2476c27381b9043616cc2ad8289046e114405b919f01720a2c0488f771ee23dec7bc8f75077e01a41b2825d0f8e3dcc31b82528123002411b8451057209740488399200e1d2ca1090050dbe35a205cc0bf078622a2048c02b051609741cc874b194e193c3328091202a40447e786e3062d024622e881903a23f4c0488fd4816f047c05c9421016d02e6a10811c80a3013c011805f00a2010c2d0822d023e179427385b30ab608dca1091230225017e01183d70172017c09240b9809e179427884c90961017e01184170832022402785e50a62047c095822d038e168428a80b90ab60a2409785cf077e21b47fb8fef1fbe017c75e412f8bca008c11681c70a2a156c0278237025610642d087790112047c05c841723a65084891847d2ab22a948958aa6824b049443081c68047008c0278a6122960f4c1e882030f7a53d4a1081f2813f34d40b6813c80474e2c0d781ad0046022402780090bca13ac8ed84e721be047c092812f0352398c0bb85a1032205ac0c080bf030e060c0d3847d0ef24594467809f015a068a0d3c42318a1060e02780890eda0f0a0c0c089009e008c9c581ad035e179486f84eb09ce06a42d091db032205ac0978e63023e04940bb81c70302060c3b685e521be13ac0978e63009e0f74a10804f09d616848ed8089077e233c0d681c704b206442f284e70352157408f812502ee04bc0d781a70e960e641a081cc834f069c089c47d0225060e12c82d312461dd445f82e8830309641ce842305a61dd4436416b82d6508434d416b8aba5084275812f1cc6071c12c82e7023e04940bb91db088a1a4c33487bd03064b3c163818110da51ec0b54183851645d4164839d077e07340c18112839b064c00481670606074caac87ab154a200c176840d083e0cf41304183aaaa1d2c05b8aa50dda060a0d3d2cf255d06460dc804e82ef172c2528dce820f433424790b28207476c0dc4023a296013c10183e300461684081958f22d60dfc0e241038046080c1f1894b009e50842d085e5266208cc53089d50f7a17240448531230e508c2a58103020e02dc08ecaa509ea2a72083c00118a20a2c083837d060649bc4c6410780560d94145825d020e0dfc3a58ff71fda3f2c7fa86df0505041e16a81071f9a3f3c7ec865d08ba466c7b9880b124d041e0d382530cba254c3e341038012228c8cf80b789ee140c6b8409f85160a4a011c20307c602dc02785c90bca08cca1081ad013e4ddc3058619004502de05b804f13aa02242f2818b0f7a50049c5870d013e21b41df845f0c1615442c385fb0d260c8417440b78bca184c04f823280bb103420881f4809f040c0e5808b011201741df804e80bb040c04580890339013e05581030396017405b8f5708ce1664099804f09721a440ff404f823a02ac08181cb00ba166405b81071eae1734099808b0112) (q (ReplayFast.packedGroup 6 0x106c91c82ab23320bf400e836c80b704646254039807e005c0aa8069230e03aca00830900720064162869a807305542598019828635c400c86ef20510066374805a802f03ac01f940100d2100c0698019038a1d740308039023e04840ef8149002e023c9c0808101121114046866324da488c36d871d04ae23d2046c009007e100c0e285df286e4feca0084e70b6602b40468b27036a0592056c6e70dda40ca040c069007e023c0049381230e50dc9fd940108d2129c26d84e31c9e09a40ab808c802f00fc0348039230e046c009814901d6005c027806382ea164a027c081005d005e01f8069007205240ef811b00c2100c00c81c501a603aca0093e1009e005ca4c847526920222027c11b00d200fc8c38013286e4feca00869b0112219c27185170a8207bc1ce81571ae206642b18d5e8073018401f8403003207140858069230e054c01c808f27c2044c16180af03c6056408781648073054c01f8069230e01842018019038a03ac9fd94010072013ca5882d905ba018c25494e909d5018e004802f0d36018a027c0390012054c030803f00d2100c00c875d01d64feca0080b3005e013c031c0ad00b6018a027c03f280201a4222804e815b19e403186e9013e123c7bc405ba0061bb42678d70807300240a9803f00d2461c030840300321d740e280eb0bbe042ca0087190e36016c9c081f9020e00bc10a80b70f36095c0608013004a0e7429684d90262417c01c819302a6020c01f8069230e1574a1b93fb2802075c03180ad0f56200c05c8b9b02de19f46c940b9a802103420f86eb07d6262a05bd20f059d016e01f8403038a2c9c0a98069230e50dc085859300b602cc25484b325b605949ba80a9016b3fcc7f782771e8502b681490031e923f946279010811b048c6b84061807e01a42018019038a0184056808d27f6461c0a981e90316164c1c6838f016612cc30a82aa811b00fc034840300320714075810b2802046c0ef81490026057c4338089016a023c41b808c816b018401f8069080600640e280eb0292046c00981df02be219c04485df0b72131c8c3812127f6062c2c98719071a0e3c014825b055502b601f84030032071407585df27f6500403480ad0236077c0a4801302be16e443384c7011211149a88669017203ec0c540ad80c200fc0348403003207149fd918702a607a4038818b0b260e3c87680b305b20a02030c03f00d2100c00c81c527f64f8417b80ad00c201a401f93e1080607149fd8153270201c4152818b16ea1c6438d89d703f102b6034803f27c2006407585df27f6046c0ef82a10292004c0af81a510ce037c263818b011219941344061807e042c9fd940100d200fc9f081532702062c4288251071a1c6c1c781070595006606980eb007e50dc08593fb280201a420182e70d5e1b1418082ff00ae036c076801902121d2c05681a1230e03549c0818b02020624428802f009e0d941ae801d04a206c41c9828b133a106c188832709b202d482f80dd016e18d4030824f0f8e43fc33e82731fc9035601f8069230e100c9fd810b286e164c02d80b302ba062c1e18392815b00fc00c82ff286e100c2d78104810322ec06a4019807e01a40dc80d30602036c076810b08061d2c00c83992ad236ec0ef8080803300fca0086c501a60c0406d80ed001250dc00c93fb03be0394086804f02a6026403883c50c2a06aa027d2bb097e1a4a00cc03f286e1d2c18085df27f601a400c8125023a1adc027803f286e4fec034918700120efc4368f770256068405984b3267e0a1c30a80ac825716bc0da88a8824b00241df886d270200bc7bb84f5070d03b635780570d8a03ac01f943702164feca0080690806023c9f0814b0172515c089802f0e960094ab4813901da13d469c40ed805e03b45d58bad04ea2d3a076c02f01da13d46c340ed886613d46c440db8602034c01f943702164feca008069080603b406d93e1230e515c0cc874b02260094ab481391a6a365c2198d928227025c40b40db807e01a40dc811301ca077c00480ed007e50046b8830101a650dc9fd80db0102048e69a809f024502063a5803f286e100c1cc808106be0f0c35b809908e62da427540db807e044c072800901da0c0436280eb286e042c9fd940101b6520c238802f2576022401c8099013e0f0c040411381da00fca008301286e4fec20181090e9655a4089412382fe171c1f782110f6a20bc09183a12179048e0cb8d96823b1cac1b041138012027c4694109a8ae00fa083c645269103b601f8069280203ac36283010d5e015c05c800901da059c6b882ff01a650dc08593fb0806461ca2b80fd0aba1d2c0bf85c704161ed43d58105010606840ec83b10b260e748e6805b113605741c9410582a604840ef841b0df502e6047918703d607a405c81530d36077cab6808881fb09142d740ed82ce0bfc01f85df02164fec03493e103160624428835d003a069420384c1007e50046b8830101a64fec20180ed007e50dc034938128ae00bc3a5844107262f0c6c9839d118103b601f94011ae21abc06980ed131503ae07586c508b103b62e3842f041503ae201803f23b2071206dc05b0e2103663ee855b0a2a077a06bc0690b92056a042d42b0109035675f84851ffd033e20587ac81931c9455040b5820e11e424190c2815302a41d883ad162502a61718ae88127) (ReplayFast.packedGroup 6 0x44a407a959c80df034c0e582a3055a01bc07a818880df0ab415183bb056252f47e5405d807e020c2d7403fa252002402e803f01e647dc8a581cb0b9601bc1dd8ebd0276037c0af405d8012072c070806d00ba544c0af406f854e08d498081db043501b6036806f088e4ca4954406d8bc24c04119806d079e4cb20a1c1cb078500660a484e30dfa0062097c7d32181046e08d8125021e432a08dd0c1023242c2073c12b235902ae0a18cbe806300c47018bf0813b13642c94037800a084c0e240038d1a1a3c0558d710006021c6ba402f815e0502001c68f0c7a00dc00182c70281000e347863d006e000c15f8140800702ac346868f1ae200bc31f86390c7a00dc001863d0c72050a001d0051fc22a94164814905163ffc7e68f450cc20c4c0738003049100de055868d0d1e35c40178aa503ba18fc31e86390c760a2c04e80af014a026416382bf001207ec097900925da40049018547006e426c850908120a23edc2f882f300ce13644a1909c813b02ac346868f1ae200bc552809d0012054c0b1831e813b1a3c34680ab1ae200bc5528153037a1a3c346863d015635c40bc81dd023602748c3411b8d1e02ac3468d71005e2a940aa92030d1a02ac0ee863d0d1e0c7c6b8802f154a046c0c181750be240320c1c1fb0092067a0bcc02f154a07746e08ef702a60c7c0b18009025e3bc42f8817482c707240ee41419d7e04747ff40db824e3b1a055c68f025618ec05580db0fd6038206dc03f015618ec3f540ab8d1e04ac055868f002e04ac06d8aa90b9211141a48a7081b718e434780170c76036c00281c519920f3c1e983331a0e04841ad832281b70d240028cbe81371bb402cc059021e04747794059a162049c77e402780b2050404d85cb1be63334013812101b5050604d80271b12172c6f98ccd002e47341a28c788137045c00483af004e51842068167022e50fc2ae85cb1be6050419e8ca50242054c04187ad07ce32d40b7809b0b2505061a48026822f51848948113061902560599440804f50840138c3901fa5182013cdb30b9637cc6738027022e02546cb41178bb606f409983e9022e0ebc69a913702de1b24a1f811b0281009e004912901d251840bc82c3004e36cc6b8859902c634d42e58df30c9a365c38b83a3287e16340f580870306427ca4c8464804f058c89480ef225203a42e58df303220654a33819302a6023c013946101d60c340f580770591009e3b480271bc90656074819302a61da40344193a4c20b0a0c8c5cb011e051a0c4c3c516f9061e0bb8ebf024a3b120bbc10b02ed060e0c18127024a3baa0c1cee7021642620bbc127200505be2e5821c82d305a4087811d1ded05a67808127216d035e73581b701fd024e14f84d30125027606b85cb03160024091816f070e05dc8b5937102d202720c0c10b21a505de093900082df042c0938f9322ea3e320b6c16d217e049c783416d81b2048c77b416ba5ee05720b4c4d31e4105960938eca82bb4034087901a82b340340929030828f4dc497b8154827304e40ac413f827e400c0879010827f049408c8ffe80c301e4030403b8dda00ea00dc01b078604fc004801b8056051c00d93fe828f05741a683511abd04fe0de80a9028e06f4a3d813f054e3d0a0a3c1471d79057e63391f51a510576633835318e1056e77a810f1dfd03de396912281ab0b441698de101a9031606280f68037006c2c481330985056680180d92039052e96581b882830b7c275413d99a24444673413ba54a4edc8fc4139824a041c8004137a03a14dc7d041359036461a098c477049900be27b802e825f160c017412b8a0600ba093c491005d0496247802e8247126c017411d890a00ba08cc483005d0446240802e821f11e4017410b893a00ba083c499005d041633e802e80d7198403540c3891e41da019c033018504060de83a481f705e408840f78266049a078d1f3007d03b606b826881d74ffc01f40e581ae56a2035c06b1cb209e206fc3a118b503762e592a9008621fa06dc3330692342a06cc48d005d03568b2808881830a542308bee817305a47cf40b785e618c418983570fce1f9427790ff0c0102563b6943280d30224271870080c3199c02dc17508e9015605280990049014637686e72159001600280f1012a0014028803f01e25074a1b80a880a7219c0ba805280a30014078805100860552028c00501e20144023815480a300fc201800501e25004a1b941d00a20c2407b806900aa029c02d83c506821d2c0dc405181e2014202dc02f0d363fb42478ff2802f13d40174005802e00140a840398dde3fca00ecbcd04be31da00acc210336365a002c1df007e005c36c83d501d6177ca1b810b27f65004034918728ae05542ae808300721d2c00e8167002a057c0ae81e90b72219c00484dd000a0e740ec87a90f5e1ecc4408081015a35c402d938101b200bc38f874709060182056c6ef0af1020625980be800b055409982e701023c6c7f68fef1fee1b9c002408d86363252040d18703d202a4703886c80b735c40bf85c726de08346108d97078e497200ec03f28ae00e43a580170242046c36c80eb286e042c9fd8403003a016a030c43d1e3d016e1ea841b00b60f0c1df837b2aaa444a02dc00900b621b478d8fed1eee13441c3401d807e0554034812102361b64a1b810b2802023c9f080af0d36)))) (q (q (ReplayFast.packedGroup 6 0xee0798057015e03ec0d38ab7020500d60938ec080671bb402c401f803e00cc0ab815309c6022400781468067003c00f86dd0006199c026809a803f007c3768e45001e00cc08d815700e64b7401d80df09b100ce37686dd001e02fc0e180e9000640dca4c86e700a21ccc86e401f801e4bda00ac07309b24b72007c0350dda007c25980330aba03cc07c801f010602cc064815f078a04b414d800f002a170c6b8400f8536003c104817e802b34d414d817100ea365c00a81d524d6443a03acd3502e201d42ec802704122f1203ac1291871007e03a801f006a024c376807e8127055406980f3003e002401a80f901261bb469a946102be00140bf829b01c617141f7813d04220bcc9d64075803e00d407c807481271bb4a30809e80eb1bb469a87170535007e00f84ad006703bc381401f803e1b7401a80f3026601d40198093285e04b47f6409382be0f1203ac29102a5007e0af815501e601d4024801f031901d6060815501e601d40258095025a3af203ac0c1019201d44548093020101d60aa8153018e01d4012801f81de007a060c0f3078a024e0778d26806b024c07c80f3019200d416b81b70126054c01a946102aa031c042c00501fd00d607980930192054c002815f016203e404280ef00fe00d42d78121018103260798008812703cc09980b3095212cc257815f000a0f14096922b2146426c85590590dde09dc0988f630292024a01ac15302aa391406f80fd0092062c8f18027033600d437384dd1f8d016606d80c922ea016206dc0c901b63bf408c8f0881b7042c08e90ca8193036c80284d702ea059c23780c905f61de40ad91751f2a06fc7e140c9a2ea03220bac1671de645d4784416782163bcc0b381071e09059e26b85490ef20b5c0adc00901f6135a09cc11902163bfa075c15b024e047485a40a3828e04e405180eb025f199c001407180e23d6a05bc4cf016d03a63318002803f004400f8005285603fa067c08302160b9204ec15502a6031c00280b1028e022403c809d28c203fc008804b019e03ec23a8de12aa219c41668867018a533415440cf8b260374097409d80f2031c002804901fe0804186812f0b2500de0748201000a316405881e90b2604440ca80f100ae059c0ba809902de05dc04e8037019d05de2d8813e82eb16c49448073027d059e001869b29320264123412f816205d2067c6fd02ae01fc3898d3502ce35c42ae8ce5010e0dbc419880702be4724668407f81e60c640c540378b621bf40ab8d71006e01fc0678017024a049c09781491e11033e86090650216005c1788ef302923cda03fc2f505e6005c26790631e5a042c0a48ed0806f16c437e81571ae206a40ab86fd035a06bc2d8811b00fe055c37e8d3507da16c40b38d710aba06ac0d68087035e378433a854901f62164004815f0752303c01b8177019d06be6b88087064e34940af832f006d06b62d89004835735c40d4c2f305c1037616d8008815b007c07480dc80af03bc02b405ba0c211bc02d4057a2d6015c00b81a9027d015e02b80d1002d015e0a180df0aba1abc00181ad00d21d2c00b81ab00ae016c0a9808300e605ec0b092c50a86136400484c90b5a091ca308167000202b40718d3503b21eac40181af200643d401b41af824a1cc480441ad800a005a02dc07900b5050e05881428357011c97241a98dee034400141a7a5da0c7c0a940a38146069a037c06f035207c2098c131260a2cfa0d4c2a3051a0bcc76e84cf197d01be03782a3051a3b8a02ec30900b905860588160811703d404541a7a002043c80740379b26021c6b8402b806e00aa0d1d1430055009e013802a82df05bc015414b829600aa09ac13500550686a1b802a81bb0374015400d801a00aa0ccd1bd00550086010802a8207040c0154197836600aa0cad4230055064e0f2802a83234f8c0154189893e00aa0c2c5a10055060e295802a811f023c015417d88c600aa0bcc4ab005505ce9c0802a82c750840154161a7c200aa0afcde700550536968802a8287461c015413ba3aa00aa088c5dd005503f62f7802a81f7162401540f98b0e00aa07ac5df005503ce2c6802a81df1da401540e18bf200aa06fc5f1005503662e5802a81631724015408b811602c406c900f028e043c80040d9811602c40a380a3822203647ff408b805602c405180af01be4bb433385f927c6022c37a8699245208dc08a81728117022c06fc0b1028e04e2068c0050c2100e609683c50071032609190d0818b031409381251e150316862810b1de902ae0238088806b00d42dc401781ce005c54e40038d36000c349408b815e058203ec071243501ee30a94b91b3101be76b8297209901b60a98155018e4fca016c70302a600b40aa404da5e6011e023804c80d31db40154017802e039c552405da6aa02aa026c04d02a900fe39580c9000100b633d80688037496c00192ba801f072c00d803f005a17842e5807d01f64aa410d80ef01d20904007403f8036072c06285a301c1006e01f808b007e053402e803f029a06140be83fd274a00240a1806f0c06089414c806d03960a8403d801b01a23d0c7ef831314aa0a5c75e40d1aa2603e2037c03f029a06141fe93a5039603ca02ec0d101f900fe0e5801b2252072c01f805d01c201bc52c80df01e60a6452a833d28022a92079cc3b0e5e484206fc1cb00ba) (q (ReplayFast.packedGroup 6 0x1d2c00984db000618e4055401d800a03d4000800f102a007400f8639094e0e2a00fc02f077e0b4a00ec02f00121cdc01c8014801701a400280b101ea062401780090002043400380b30966002c00a801d043a009c0ce8101078a01640cd8bca803b00bc004800700460d2400e400b800203d40c484af096612a405380b3000a02c4086800b0e961d3c007816f0e364e7c00f80ed1ea6008426480ff00b90086000810d02de029c059802f01ea16e41ef803114be4e2495e9198803f000405984c707c2007c8cc400b81ea0624000800b01ca003a005c00101ea01a40c484b3014e02cc00280b1021a1844a8d87530042009400583de804b0004086816f0c2200bc1cc82b301220a148cc4021800202cc017810d249e01aa00fcdbf00fa00c200acbd71926097c64a400781620004017813b02e616bc843811f14c202cc25484b30066001c05a401380ca16e2003c0a9208e06d2001c00529fa0392000c0010042001c0098055040a00bc05180df0006018c0a880a5010a0004010802b28c1004e00080210146037c001802d040e0454264801509d9000600180a3005e000410080d900c6054a000c0350006054c051801300c2037c00040138006054c03c80a302aa00bc00982b301b9000600180a324060002001c01f0082000c06880e9000e051c2758025058a052402e402b814600bc05680070132037c1389129006e015c015401f828e04fc012801f008a009400382c5003e1bdc0a3805c804b051c027401f8042051c0b4400780761a6c003801f00420094022c1490ef5009601d869b003e008437b802f028e0a74022805c803f051c0278007814600ec34d8051005a00bc333801f267201e42718639022a136c37f80df034a0184012800707b6012406e4041828e04fa01dc0a3006a008406f8051028e00bc09f801f0a7e0f6c4334035828e061a016c02f0222011a011c02d16e100860708023095200d401184af096640c479580212019008e000816b005e15240234001804600040048041004600ec7d380e102ba0564039839b24e23ff40e08f868083008c7d381330146016c02084e30292013436e87010dfe199c1f2863926720a2c15f903d1fd63cac7ee806705e2250a026c05b007601b2020c02300b600ec0a88041009a01b60978158809b05640a586dd005e01cc026828b02660f9403886f1201a3fac81c8f51016e3f7202dc15d00774bdc011c02302163b2a011c0231e1a45d40b28ef68047008c8ba81272019008e0938023003200ec0048779019d008e0b691750046041c0918f0c804705b48ba81811e0d008637781450185006e0be820101b2016c00c80210bfe022400d802280b7152402d401d803a31e2035c28b078a01ea02cc6ef1f7100ce01983c280a300642c9404d817a00bc05d40438032050a017c14f003303cc00c816322ea0134021401981e6013407d802f09ae061a000c05100b205849068019009a01cc8b886e1000204dc0b18105067101660b1805903860064026855701721b8202cc04d031e04fa026c0f300320132028c0b1011d006600c808a809b058c00b4043809e04bc0c34027804e1b82010c0210086248c53a9060808f164c051403d82c6001493c80b10cc6000c01e8047029e03cc07c800f0012039407681a3071a1c6407e946102aa054c06380ff01ae00440cf9282808f057c04082c7011645bc07283c4807b198c00180b102e6198c001800524f200f407280ed034645bc35480b3008e0b240a783ff000a02c407e815502a60f7c0638077048e4fca023c3ff01ca00141c7838128c201b201ec00524f2198c001800f029d00be017811d0216404201dcef70216431a01ac19300e900ce20b81b4806303d4273402f9d8a0464760402d988e31048888ae4803f054c0a880730c39006607980fb006a007c00c804d034e00bca17802d03c602bc4b6875f000206ec15483ad1f6e425484083350a7201aa016c0f301f600b400c402f81e603ec00c81a7009a00d4017869a803303cc0a38031012e03ec079801900664b7401e8050806703cc09f4019806200d407d80f3006600ec0a4801902361bb46b884d31e6a0464799401981e603ec0188033003200ee07980fb0062025c0a8813f25ba03d427680cb000a045c2d6403381a205ec09f4031803e00d407980fb01aa01fc07980fb006a007c01880d502a6011c972803b0066181c7408d99011900c606a8153037a04cc395807f22ca011c97286fd00b2138c9c78d99055204e483e8efb00623c2a03fc72b011203146f08265055100ee0238456805b069c026807e803f00b4079814703da054c07d801f0d36022403c847501a219c4019803a803f03cc0f683b7013a00b4079814703da03ec0d380f7000603ac068801f067100b607981ed028e03ec01681a700ff00d40a0402d82a6022401684e3007b015c37e403b8672031201ac0f301f600ec03f8125021e404404180f3021e00ec07d807f006a078c7ce81ed03d206f4043863b1ef6405c01e8fee810f03cc057869b0d32198c07786fe810703cc07d803b00fe043c267901280ff04940d38de102264b7423a86fd02ae184c3038d710c46133c043908f1c56436203ac1490331014697692dd0e0100ee0798057024a049c21f80fb00763c340d38168807703cc02b80fb007601440bd83c901a10146092810f219d) (ReplayFast.packedGroup 3 0x1c01f400b82c600041a48aa4800b000400240078c2e0032002c0f90035000e2098196800303d40788003000203e42338185026a064490a81212449000e08480f5000200bc0348189000a002c003828b0006003c1e2805f0e6e47e2001c28b02a604540aa8005016200bc0048001021a05bc1ff8003056603fc6f180e5002206dc025871b033e014c055879500dd001e0058153024204540aa8069000a02c407a8189005e0024000810d000e00740b782b301fe00440db819f0006039416b871900a602ac06686ed007a3a440148014800700bc00080f502aa0014086816f056600240a9811501fe06dc0cf80110162))) (q (ReplayFast.packedGroup 2 0x2c40009367011e0022001c16301ce000a009c12b0005000600086e080234924001400f82c6262a006c1631abd002e1a98002800f058c6b8400381ea060c0008a9900022a7c02180070006000452340038002002400193671541000e0b180010006005a003c0070012000420690451461001e000800b14d6) (q (ReplayFast.packedGroup 1 0x2c0a680038006001c604400b801a001e003800b001d00365cd8007800e00060508000800f004c00683af081a0044003401382f2004a001c00302f2) (ReplayFast.packedGroup 0 0x143003200240d0800b0006001c0028000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39080 : (runProg 6 (evenMask 217) (s39080,get4 s39080 0) p39080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h27 h40 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R (R Z7446 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4652 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5238 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),Z6146,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z139,Z3864,Z7578,Z139⟩,⟨(R Z983 u91 91),Z4816,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u40 Z1823 40),Z5376,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u60 Z2648 60),Z6534,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z299 u102 102),Z4152,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨(R u40 Z2048 40),(R (R Z5527 u27 27) u91 91),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6855 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z497,(R Z4386 u102 102),Z497,Z497⟩,⟨Z1342,Z5104,Z1342,Z1342⟩,⟨(R u60 Z2261 60),Z5711,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3328,(R (R Z7197 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R (R Z7470 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z724,(R Z4744 u106 106),Z724,Z724⟩,⟨Z1639,Z5264,Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z177,Z3988,(R Z7696 u64 64),Z177⟩,⟨(R u24 Z1000 24),(R (R Z4843 u27 27) u91 91),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1846,(R Z5422 u102 102),Z1846,Z1846⟩,⟨(R u49 Z2694 49),Z6638,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4210,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1193,(R Z5003 u102 102),Z1193,Z1193⟩,⟨Z2152,(R Z5566 u106 106),Z2152,Z2152⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6939 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4470 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1425,(R (R (R Z5131 u27 27) u91 91) u106 106),Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R Z5769 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3422,(R (R Z7301 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4769,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5316,Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z193,Z4034,Z7754,Z193⟩,⟨Z1029,(R Z4883 u106 106),Z1029,Z1029⟩,⟨Z1871,(R (R (R Z5447 u27 27) u91 91) u106 106),Z1871,Z1871⟩,⟨Z2773,(R (R Z6784 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u24 Z365 24),Z4254,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1212 24),(R Z5038 u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2219,Z5604,Z2219,Z2219⟩,⟨(R u60 Z3072 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z568,(R (R Z4498 u27 27) u91 91),Z568,Z568⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5173 u106 106),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2333 45),Z5990,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3463,Z7381,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7524,(R u1 Z99 1)⟩,⟨Z925,Z4793,Z925,Z925⟩,⟨(R Z1788 u39 39),(R Z5345 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6398 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z265,(R Z4095 u106 106),Z265,Z265⟩,⟨(R u93 Z1083 93),Z4931,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2021 103),(R Z5477 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u24 Z2844 24),Z6812,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4324 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),(R (R Z5076 u27 27) u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2245 60),(R (R (R Z5663 u27 27) u91 91) u102 102),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7106 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨(R u93 Z1496 93),Z5212,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6066,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,(R (R Z7413 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7450 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z671,(R Z4659 u106 106),Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z5247 u27 27) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6162,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z160,Z3880,Z7599,Z160⟩,⟨(R Z988 u91 91),Z4821,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1827,(R Z5384 u102 102),Z1827,Z1827⟩,⟨Z2664,Z6554,Z2664,Z2664⟩⟩,⟨⟨(R Z322 u39 39),Z4166,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1144 u88 88),Z4975,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5535 u106 106),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u113 Z2927 113),Z6869,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4405,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1347,Z5110,Z1347,Z1347⟩,⟨Z2275,(R Z5719 u102 102),Z2275,Z2275⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),Z4752,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5273,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6254,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z181,Z3996,(R Z7717 u64 64),Z181⟩,⟨Z1004,(R Z4850 u102 102),Z1004,Z1004⟩,⟨Z1853,Z5427,Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z6674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4216,Z343,Z343⟩,⟨(R Z1198 u88 88),Z5008,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R (R Z5587 u27 27) u91 91),Z2159,Z2159⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4475 u27 27) u91 91),Z545,Z545⟩,⟨(R u60 Z1429 60),(R Z5139 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),Z5779,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3433,Z7307,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7494,(R u65 Z66 65)⟩,⟨Z883,Z4773,Z883,Z883⟩,⟨Z1735,Z5322,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4056,(R Z7781 u64 64),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z4908,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5455 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R (R Z6791 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z380,(R (R Z4268 u27 27) u91 91),Z380,Z380⟩,⟨(R u24 Z1216 24),Z5059,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2224,(R (R Z5618 u102 102) u106 106),Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z575,(R Z4518 u102 102),Z575,Z575⟩,⟨(R u29 Z1475 29),Z5194,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6010,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3489,(R (R Z7398 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R Z7530 u64 64),(R u1 Z103 1)⟩,⟨Z931,Z4800,Z931,Z931⟩,⟨(R u103 Z1797 103),(R (R Z5353 u27 27) u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z275,Z4106,Z275,Z275⟩,⟨(R u24 Z1096 24),(R (R Z4940 u27 27) u91 91),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5499,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u40 Z2852 40),Z6832,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z465,Z4332,Z465,Z465⟩,⟨Z1310,Z5082,Z1310,Z1310⟩,⟨Z2249,(R (R Z5668 u27 27) u91 91),Z2249,Z2249⟩,⟨(R u126 Z3304 126),Z7131,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z606,(R (R Z4595 u102 102) u106 106),Z606,Z606⟩,⟨(R u29 Z1502 29),Z5217,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6086,Z2435,Z2435⟩,⟨Z3547,(R (R Z7421 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7455 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z696,Z4735,Z696,Z696⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5252 u27 27) u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z165,Z3885,(R Z7622 u64 64),Z165⟩,⟨Z992,Z4828,Z992,Z992⟩,⟨(R u40 Z1831 40),(R Z5398 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2673,Z6574,Z2673,Z2673⟩⟩,⟨⟨Z328,Z4175,Z328,Z328⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5542 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),(R (R Z6902 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4422 u27 27) u91 91),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1354,Z5117,Z1354,Z1354⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5733 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),(R (R Z4756 u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6278,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,Z4010,Z7736,Z185⟩,⟨(R u24 Z1008 24),(R Z4859 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,(R Z5434 u102 102),Z1860,Z1860⟩,⟨Z2750,(R Z6710 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z347,(R Z4228 u106 106),Z347,Z347⟩,⟨(R u24 Z1204 24),Z5016,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2189,(R (R Z5592 u27 27) u91 91),Z2189,Z2189⟩,⟨(R u60 Z3054 60),Z6987,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4488 u27 27) u91 91) u106 106),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1433 60),Z5144,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),(R Z5838 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7313,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7512,(R u65 Z70 65)⟩,⟨Z906,Z4780,Z906,Z906⟩,⟨(R (R Z1759 u102 102) u106 106),Z5330,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2576 49),Z6362,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,(R (R Z4074 u27 27) u91 91),Z7818,Z244⟩,⟨(R Z1040 u88 88),(R Z4914 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1937 40),Z5460,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u103 Z2816 103),Z6796,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4286 u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1220 24),Z5063,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2236,(R Z5634 u106 106),Z2236,Z2236⟩,⟨(R u126 Z3198 126),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4532,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5199 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6030,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R (R Z7404 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,Z7536,(R u65 Z117 65)⟩,⟨Z936,(R Z4804 u102 102),Z936,Z936⟩,⟨(R u103 Z1809 103),(R (R Z5359 u27 27) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z6438,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z285,Z4134,Z285,Z285⟩,⟨(R u24 Z1107 24),Z4952,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2029 103),Z5515,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,Z6841,Z2867,Z2867⟩⟩,⟨⟨Z475,Z4354,Z475,Z475⟩,⟨Z1322,(R (R Z5090 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2253,(R (R (R Z5676 u27 27) u91 91) u102 102),Z2253,Z2253⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4602 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),Z5225,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2473,Z6106,Z2473,Z2473⟩,⟨Z3566,(R (R Z7437 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7459 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R (R Z4739 u27 27) u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5259 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6206,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z173,Z3978,Z7691,Z173⟩,⟨(R u24 Z996 24),(R (R Z4838 u27 27) u91 91),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u40 Z1835 40),Z5418,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2678 u124 124),Z6590,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z332,Z4200,Z332,Z332⟩,⟨Z1167,(R (R Z4996 u27 27) u91 91),Z1167,Z1167⟩,⟨(R Z2133 u106 106),Z5547,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z2979 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z517,Z4451,Z517,Z517⟩,⟨Z1358,Z5123,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z5743,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3384,(R (R Z7293 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,(R Z4022 u106 106),Z7748,Z189⟩,⟨Z1019,Z4864,Z1019,Z1019⟩,⟨(R Z1867 u104 104),Z5439,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z2762 126),(R (R Z6779 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u40 Z357 40),Z4235,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u24 Z1208 24),(R Z5024 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2209,(R Z5599 u102 102),Z2209,Z2209⟩,⟨(R u60 Z3062 60),Z7022,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4494 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1456,(R Z5159 u102 102),Z1456,Z1456⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5970 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3456,Z7347,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z7517,(R u1 Z89 1)⟩,⟨Z921,Z4788,Z921,Z921⟩,⟨(R (R Z1763 u102 102) u106 106),Z5336,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2587 49),Z6382,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z4083,Z7833,Z261⟩,⟨(R u93 Z1070 93),Z4926,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),Z5469,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2832 103),(R Z6805 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4316,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1226 24),Z5068,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2240,(R (R (R Z5656 u27 27) u91 91) u106 106),Z2240,Z2240⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7086,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4556 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6046,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3503,(R (R Z7408 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7551 u64 64),(R u65 Z127 65)⟩,⟨(R Z962 u27 27),Z4809,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u40 Z1819 40),Z5367,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2628,Z6506,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4143 u27 27) u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1120,Z4960,Z1120,Z1120⟩,⟨(R u40 Z2044 40),(R (R Z5522 u27 27) u91 91),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2887 u104 104),Z6849,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z486,(R (R Z4374 u27 27) u91 91),Z486,Z486⟩,⟨Z1333,(R Z5095 u106 106),Z1333,Z1333⟩,⟨Z2257,(R (R Z5694 u27 27) u91 91),Z2257,Z2257⟩,⟨Z3320,(R (R Z7192 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z617 u80 80),(R Z4608 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5231,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6126,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3595,(R (R Z7441 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7447 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4654 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5240 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2498 49),Z6150,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z141,Z3866,Z7582,Z141⟩,⟨(R Z984 u91 91),(R Z4817 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u40 Z1824 40),Z5377,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2651,Z6542,Z2651,Z2651⟩⟩,⟨⟨Z300,(R Z4156 u102 102),Z300,Z300⟩,⟨Z1141,(R Z4970 u102 102),Z1141,Z1141⟩,⟨(R u40 Z2049 40),(R (R Z5528 u27 27) u91 91),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6863,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z499,(R Z4388 u102 102),Z499,Z499⟩,⟨Z1343,Z5105,Z1343,Z1343⟩,⟨(R u60 Z2262 60),Z5712,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3333,(R (R Z7199 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R Z7471 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z741,Z4745,Z741,Z741⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5268 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6238,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z3990,Z7700,Z178⟩,⟨(R u24 Z1001 24),(R (R Z4844 u27 27) u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1847,(R Z5424 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6650 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z4212,Z340,Z340⟩,⟨(R Z1195 u88 88),(R Z5005 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,(R Z5567 u106 106),Z2156,Z2156⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6940 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z539,(R (R Z4471 u27 27) u91 91),Z539,Z539⟩,⟨(R u60 Z1426 60),(R (R Z5132 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5770 u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3424,(R (R Z7302 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4770,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z5317,Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z4036,Z7756,Z194⟩,⟨Z1030,(R Z4884 u106 106),Z1030,Z1030⟩,⟨(R u45 Z1879 45),(R (R Z5448 u27 27) u91 91),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2775 126),(R (R Z6786 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u40 Z366 40),Z4256,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u24 Z1213 24),Z5042,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2220,(R Z5608 u102 102),Z2220,Z2220⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4500 u27 27) u91 91),Z569,Z569⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5174 u106 106),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2334 45),Z5994,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,Z7383,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7525,(R u1 Z100 1)⟩,⟨Z926,Z4794,Z926,Z926⟩,⟨Z1789,Z5347,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6406,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,(R Z4096 u106 106),Z267,Z267⟩,⟨(R u93 Z1088 93),Z4933,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2022 103),(R Z5488 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u40 Z2846 40),Z6813,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1304 u91 91),Z5078,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2246,(R (R (R Z5665 u27 27) u91 91) u106 106),Z2246,Z2246⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7123,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,Z4575,Z600,Z600⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5213 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6074,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3531,(R (R Z7416 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7451 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),Z4675,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5248 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6170,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z162,Z3881,Z7612,Z162⟩,⟨Z989,Z4822,Z989,Z989⟩,⟨Z1828,(R Z5385 u102 102),Z1828,Z1828⟩,⟨Z2666,Z6558,Z2666,Z2666⟩⟩,⟨⟨(R Z323 u39 39),Z4170,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1145 u88 88),(R (R Z4979 u27 27) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5536,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u113 Z2928 113),Z6872,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4406,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1348,Z5111,Z1348,Z1348⟩,⟨Z2277,(R Z5720 u102 102),Z2277,Z2277⟩,⟨Z3352,Z7248,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R (R Z7475 u16 16) u80 80),Z35⟩,⟨(R Z748 u16 16),Z4753,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5278 u102 102) u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6258,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,(R (R Z4002 u27 27) u91 91),Z7718,Z182⟩,⟨Z1005,(R Z4852 u106 106),Z1005,Z1005⟩,⟨Z1854,(R (R Z5431 u27 27) u91 91),Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z6690,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4220 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),(R Z5012 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R (R Z5588 u27 27) u91 91),Z2160,Z2160⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4476 u27 27) u91 91),Z547,Z547⟩,⟨Z1430,(R Z5141 u106 106),Z1430,Z1430⟩,⟨(R u109 Z2317 109),(R (R Z5796 u102 102) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7309,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7495,(R u65 Z67 65)⟩,⟨Z894,Z4774,Z894,Z894⟩,⟨Z1736,Z5323,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4058,Z7782,(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),(R (R Z4909 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1925 40),(R Z5457 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2796 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4270,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1217 24),Z5060,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2225,(R Z5621 u102 102),Z2225,Z2225⟩,⟨(R u126 Z3195 126),(R (R Z7078 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z579,(R Z4520 u102 102),Z579,Z579⟩,⟨(R u29 Z1477 29),(R (R Z5196 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z6014,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,(R (R Z7400 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,Z7532,(R u1 Z104 1)⟩,⟨Z932,(R (R Z4801 u27 27) u91 91),Z932,Z932⟩,⟨(R u103 Z1798 103),(R (R (R Z5354 u27 27) u91 91) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6426,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,Z4107,Z276,Z276⟩,⟨(R u24 Z1098 24),Z4941,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5509 u27 27) u91 91),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u24 Z2853 24),Z6833,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z466,(R Z4334 u102 102),Z466,Z466⟩,⟨Z1315,Z5083,Z1315,Z1315⟩,⟨(R u60 Z2250 60),(R (R (R (R Z5673 u27 27) u91 91) u102 102) u106 106),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u126 Z3305 126),Z7139,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z607,(R (R Z4596 u102 102) u106 106),Z607,Z607⟩,⟨(R u29 Z1503 29),Z5218,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u40 Z2440 40),Z6090,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3550,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7456 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z714,Z4736,Z714,Z714⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5253 u27 27) u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),Z6190,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z166,Z3886,(R Z7629 u64 64),Z166⟩,⟨Z993,(R Z4829 u102 102),Z993,Z993⟩,⟨Z1832,(R Z5399 u106 106),Z1832,Z1832⟩,⟨(R Z2675 u124 124),Z6578,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z329,Z4176,Z329,Z329⟩,⟨(R u24 Z1154 24),(R (R Z4991 u27 27) u91 91),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R Z5544 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R Z6917 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4424 u27 27) u91 91),Z512,Z512⟩,⟨Z1355,(R Z5118 u102 102),Z1355,Z1355⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5734 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3373,Z7272,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R (R Z7479 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4757,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6282,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z186,Z4012,Z7738,Z186⟩,⟨Z1009,(R Z4861 u106 106),Z1009,Z1009⟩,⟨Z1864,(R Z5436 u106 106),Z1864,Z1864⟩,⟨(R Z2755 u62 62),(R (R Z6716 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z353,Z4230,Z353,Z353⟩,⟨(R u24 Z1205 24),Z5017,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2197,(R (R Z5593 u27 27) u91 91),Z2197,Z2197⟩,⟨(R u60 Z3056 60),Z6992,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z560,(R (R Z4491 u27 27) u91 91),Z560,Z560⟩,⟨Z1450,(R Z5148 u102 102),Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R Z5839 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7314,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7513,(R u65 Z71 65)⟩,⟨Z907,Z4784,Z907,Z907⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5331 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2577 49),Z6366,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,(R (R Z4075 u27 27) u91 91),(R Z7822 u64 64),Z247⟩,⟨(R Z1041 u88 88),Z4917,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1940 40),(R Z5464 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u103 Z2819 103),Z6799,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4292,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1221 24),(R Z5064 u102 102),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2237,Z5639,Z2237,Z2237⟩,⟨(R u126 Z3199 126),Z7082,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4534,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z5202,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6034,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3498,(R (R Z7405 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7537,(R u65 Z118 65)⟩,⟨(R Z957 u27 27),(R Z4806 u106 106),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 Z1810 103),Z5363,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2616 113),Z6442,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,⟨(R u24 Z1108 24),Z4953,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z2041 40),Z5516,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2868,Z6843,Z2868,Z2868⟩⟩,⟨⟨Z477,Z4355,Z477,Z477⟩,⟨Z1323,Z5091,Z1323,Z1323⟩,⟨(R u60 Z2254 60),(R (R (R Z5688 u27 27) u91 91) u106 106),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3317,(R (R Z7188 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z614 u80 80),(R Z4603 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5226 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6110 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3570,(R (R Z7438 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),Z4740,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5261 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,Z3980,Z7692,Z174⟩,⟨Z997,(R (R Z4839 u27 27) u91 91),Z997,Z997⟩,⟨(R u40 Z1836 40),(R (R Z5419 u27 27) u91 91),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2679 u124 124),Z6594,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4206 u27 27) u91 91),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1186,(R (R Z4997 u27 27) u91 91),Z1186,Z1186⟩,⟨Z2138,(R (R Z5552 u102 102) u106 106),Z2138,Z2138⟩,⟨(R u126 Z2990 126),(R (R Z6935 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z519,Z4453,Z519,Z519⟩,⟨Z1359,(R (R Z5127 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R (R Z5754 u102 102) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,(R (R Z7296 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R (R Z7484 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4763,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5313,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,(R Z4024 u106 106),Z7749,Z190⟩,⟨Z1023,(R (R Z4869 u102 102) u106 106),Z1023,Z1023⟩,⟨Z1868,(R (R Z5443 u27 27) u91 91),Z1868,Z1868⟩,⟨Z2764,(R (R Z6780 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u24 Z359 24),Z4238,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1209 24),(R Z5025 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2210,(R Z5601 u106 106),Z2210,Z2210⟩,⟨(R u60 Z3066 60),Z7039,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4495 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R Z1460 u91 91),(R Z5160 u102 102),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨Z3458,Z7353,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,Z7520,(R u1 Z90 1)⟩,⟨Z922,Z4789,Z922,Z922⟩,⟨Z1765,(R (R Z5340 u27 27) u91 91),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6386,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z4084,(R Z7836 u64 64),Z262⟩,⟨(R u93 Z1076 93),Z4927,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),(R (R Z5474 u102 102) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2835 u127 127),Z6807,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4319,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u27 27),Z5069,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2241,(R (R Z5657 u27 27) u91 91),Z2241,Z2241⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7088,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z593,(R Z4562 u106 106),Z593,Z593⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6050,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,(R (R Z7409 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7553,(R u65 Z128 65)⟩,⟨Z968,Z4813,Z968,Z968⟩,⟨Z1820,Z5368,Z1820,Z1820⟩,⟨(R u60 Z2633 60),Z6510,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4144 u27 27) u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,Z4966,Z1127,Z1127⟩,⟨(R u40 Z2045 40),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2888 u88 88),Z6850,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z488,Z4378,Z488,Z488⟩,⟨Z1335,Z5096,Z1335,Z1335⟩,⟨(R u60 Z2258 60),(R (R Z5698 u27 27) u91 91),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3321,(R (R Z7193 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z618,(R Z4649 u106 106),Z618,Z618⟩,⟨(R u93 Z1531 93),(R (R Z5235 u27 27) u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6130,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3596,(R (R Z7442 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R (R Z7448 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4655 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5241,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2505 49),Z6154,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z158,Z3868,(R Z7587 u64 64),Z158⟩,⟨Z985,(R Z4819 u106 106),Z985,Z985⟩,⟨(R u40 Z1825 40),Z5378,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2660,Z6546,Z2660,Z2660⟩⟩,⟨⟨Z308,(R Z4162 u106 106),Z308,Z308⟩,⟨(R Z1142 u88 88),(R Z4972 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2050 40),Z5532,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2893,Z6864,Z2893,Z2893⟩⟩,⟨⟨Z502,Z4400,Z502,Z502⟩,⟨Z1344,(R Z5106 u102 102),Z1344,Z1344⟩,⟨Z2264,Z5713,Z2264,Z2264⟩,⟨Z3337,(R (R Z7200 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z742,Z4747,Z742,Z742⟩,⟨(R Z1654 u88 88),(R Z5270 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,Z6242,Z2522,Z2522⟩⟩,⟨⟨Z179,Z3992,Z7712,Z179⟩,⟨(R u24 Z1002 24),(R (R Z4845 u27 27) u91 91),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1848,Z5425,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4213,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),Z5006,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,(R Z5568 u106 106),Z2157,Z2157⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z542,(R (R Z4472 u27 27) u91 91),Z542,Z542⟩,⟨Z1427,(R (R Z5133 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z5774,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,(R (R Z7305 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7490,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4771,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R Z5318 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2555 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4050,Z7757,(R u1 Z195 1)⟩,⟨Z1031,(R Z4885 u106 106),Z1031,Z1031⟩,⟨(R u45 Z1880 45),(R (R Z5449 u27 27) u91 91),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u126 Z2778 126),(R (R Z6787 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4258,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u24 Z1214 24),Z5043,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2221,(R Z5610 u106 106),Z2221,Z2221⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z573,Z4514,Z573,Z573⟩,⟨(R Z1465 u124 124),Z5179,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2336 45),Z6002,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R Z7387 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z7526,(R u1 Z101 1)⟩,⟨Z927,Z4795,Z927,Z927⟩,⟨(R Z1791 u39 39),Z5348,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6410,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z268,Z4100,Z268,Z268⟩,⟨Z1091,Z4937,Z1091,Z1091⟩,⟨(R u103 Z2023 103),(R Z5490 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u24 Z2847 24),(R Z6817 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z455,Z4330,Z455,Z455⟩,⟨Z1307,(R Z5079 u102 102),Z1307,Z1307⟩,⟨Z2247,(R (R Z5666 u27 27) u91 91),Z2247,Z2247⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7127 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z601,Z4576,Z601,Z601⟩,⟨Z1500,(R Z5215 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6078,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,(R (R Z7417 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),Z4680,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z163,Z3882,(R Z7617 u64 64),Z163⟩,⟨(R u24 Z990 24),(R (R Z4826 u27 27) u91 91),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u40 Z1829 40),(R Z5386 u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2667,Z6562,Z2667,Z2667⟩⟩,⟨⟨(R Z324 u39 39),Z4171,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R u40 Z2056 40),Z5537,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u113 Z2934 113),(R Z6873 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4407,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1349,(R (R Z5115 u27 27) u91 91),Z1349,Z1349⟩,⟨Z2286,(R Z5721 u102 102),Z2286,Z2286⟩,⟨Z3353,Z7250,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R (R Z7476 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z767,Z4754,Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5279 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6266,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z4006,Z7723,Z183⟩,⟨(R u24 Z1006 24),Z4854,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1858,Z5432,Z1858,Z1858⟩,⟨(R Z2731 u125 125),Z6694,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4226 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1202 24),(R Z5014 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2161,(R (R (R Z5589 u27 27) u91 91) u102 102),Z2161,Z2161⟩,⟨(R (R Z3049 u91 91) u124 124),Z6949,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z551,(R (R (R Z4479 u27 27) u91 91) u102 102),Z551,Z551⟩,⟨(R u60 Z1431 60),Z5142,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),(R (R Z5797 u102 102) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,Z7310,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7496,(R u65 Z68 65)⟩,⟨Z904,(R Z4775 u102 102),Z904,Z904⟩,⟨Z1737,(R (R Z5328 u27 27) u91 91),Z1737,Z1737⟩,⟨Z2574,Z6350,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z4062,Z7784,(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),Z4911,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1935 40),Z5458,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2805 63),Z6793,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4276,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1218 24),(R (R Z5061 u27 27) u91 91),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2230,(R Z5632 u106 106),Z2230,Z2230⟩,⟨(R u126 Z3196 126),(R (R Z7079 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z580,(R Z4526 u106 106),Z580,Z580⟩,⟨(R (R u29 Z1483 29) u61 61),Z5197,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6018,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3493,(R (R Z7401 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,Z7533,(R u65 Z115 65)⟩,⟨Z933,Z4802,Z933,Z933⟩,⟨Z1800,(R (R Z5357 u27 27) u91 91),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z4108,Z281,Z281⟩,⟨(R u24 Z1099 24),Z4942,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5510,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u40 (R u24 Z2856 24) 40),(R Z6838 u64 64),(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨Z471,(R Z4336 u102 102),Z471,Z471⟩,⟨Z1316,Z5088,Z1316,Z1316⟩,⟨Z2251,(R (R (R Z5674 u27 27) u91 91) u102 102),Z2251,Z2251⟩,⟨(R u126 Z3306 126),(R Z7157 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z611,(R Z4597 u102 102),Z611,Z611⟩,⟨(R u29 Z1505 29),(R (R Z5223 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6094,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3555,(R (R Z7434 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7457 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z715,Z4737,Z715,Z715⟩,⟨(R u93 Z1581 93),(R (R Z5254 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z167,Z3974,Z7688,Z167⟩,⟨(R u24 Z994 24),(R Z4831 u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z5404,Z1833,Z1833⟩,⟨(R Z2676 u124 124),Z6582,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4192,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1155 24),(R (R Z4992 u27 27) u91 91),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),Z5545,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2949 60),Z6918,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z513,Z4426,Z513,Z513⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨(R Z2293 u124 124),Z5738,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3375,Z7278,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R Z7480 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4758,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5294 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6290 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,(R Z4014 u102 102),Z7739,Z187⟩,⟨Z1017,Z4862,Z1017,Z1017⟩,⟨(R Z1865 u104 104),Z5437,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2756 u62 62),Z6724,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z354,Z4232,Z354,Z354⟩,⟨(R u24 Z1206 24),(R (R Z5022 u102 102) u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2198,(R (R Z5594 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u60 Z3060 60),Z6995,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4492 u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1451,(R Z5150 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z5954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7316,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3764,Z7515,Z87⟩,⟨Z908,Z4785,Z908,Z908⟩,⟨(R Z1761 u102 102),(R Z5333 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),Z6374,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z4078,(R Z7829 u64 64),Z255⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨Z1943,(R Z5466 u106 106),Z1943,Z1943⟩,⟨(R u103 Z2823 103),Z6800,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4298,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1223 24),(R Z5066 u106 106),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2238,(R (R Z5653 u27 27) u91 91),Z2238,Z2238⟩,⟨(R u126 Z3201 126),Z7084,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z589,Z4538,Z589,Z589⟩,⟨(R u93 Z1487 93),Z5203,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6038,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3500,(R (R Z7406 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,Z7546,(R u65 Z125 65)⟩,⟨Z959,Z4807,Z959,Z959⟩,⟨Z1815,(R Z5364 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z6446 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,⟨(R u24 Z1111 24),(R (R Z4954 u27 27) u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z2042 40),Z5517,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2871,Z6846,Z2871,Z2871⟩⟩,⟨⟨Z478,Z4370,Z478,Z478⟩,⟨Z1327,Z5092,Z1327,Z1327⟩,⟨Z2255,(R (R (R Z5689 u27 27) u91 91) u106 106),Z2255,Z2255⟩,⟨Z3318,(R (R Z7189 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z615,(R Z4604 u102 102),Z615,Z615⟩,⟨(R u93 Z1528 93),(R Z5228 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),Z6114,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,(R (R Z7439 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z721 u80 80),Z4741,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6218,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3982,Z7693,Z175⟩,⟨Z998,(R (R (R Z4840 u27 27) u91 91) u102 102),Z998,Z998⟩,⟨(R u40 Z1837 40),Z5420,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2680 u124 124),(R Z6598 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z334,(R (R Z4208 u27 27) u91 91),Z334,Z334⟩,⟨Z1190,(R (R Z4998 u27 27) u91 91),Z1190,Z1190⟩,⟨Z2150,(R Z5554 u102 102),Z2150,Z2150⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6936 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z521,Z4454,Z521,Z521⟩,⟨Z1413,(R (R Z5128 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z5757 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3390,(R (R Z7298 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4764,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5314,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z4028,Z7750,Z191⟩,⟨Z1024,(R Z4871 u102 102),Z1024,Z1024⟩,⟨(R Z1869 u104 104),(R (R Z5444 u27 27) u91 91),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2769 126),(R (R Z6782 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u40 Z360 40),Z4239,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u24 Z1210 24),(R Z5036 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2212,Z5602,Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7054,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z565,(R (R Z4496 u27 27) u91 91),Z565,Z565⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5161 u102 102),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7521 u64 64),(R u1 Z91 1)⟩,⟨Z923,(R Z4790 u102 102),Z923,Z923⟩,⟨(R Z1786 u39 39),Z5341,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6390,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,(R Z4086 u102 102),Z7843,Z263⟩,⟨(R u93 Z1077 93),(R Z4928 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),(R Z5475 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,Z6808,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4321 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5074,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R (R Z5658 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7089,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z594,(R Z4564 u106 106),Z594,Z594⟩,⟨(R u93 Z1493 93),(R (R Z5210 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6058,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,Z7555,(R u65 Z129 65)⟩,⟨Z969,(R (R Z4814 u27 27) u91 91),Z969,Z969⟩,⟨Z1821,(R Z5373 u102 102),Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z6518,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z297 u102 102),Z4146,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1128,(R (R Z4967 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u40 Z2046 40),(R (R (R Z5525 u27 27) u91 91) u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6851,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z491,Z4382,Z491,Z491⟩,⟨Z1336,Z5097,Z1336,Z1336⟩,⟨(R u60 Z2259 60),(R Z5708 u102 102),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3323,(R (R Z7195 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4650 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6134,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R (R Z7449 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4657 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5243,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6158,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z159,Z3875,Z7590,Z159⟩,⟨(R Z986 u91 91),Z4820,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1826,(R (R Z5383 u102 102) u106 106),Z1826,Z1826⟩,⟨Z2661,Z6550,Z2661,Z2661⟩⟩,⟨⟨Z317,(R Z4163 u106 106),Z317,Z317⟩,⟨(R Z1143 u88 88),Z4973,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R Z2051 u39 39) 40),(R Z5533 u102 102),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R u113 Z2921 113),(R Z6868 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,Z4402,Z506,Z506⟩,⟨Z1345,Z5109,Z1345,Z1345⟩,⟨Z2273,(R (R Z5718 u102 102) u106 106),Z2273,Z2273⟩,⟨Z3339,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),Z4751,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1655 u80 80),Z5271,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6250,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,Z3994,Z7715,Z180⟩,⟨Z1003,Z4849,Z1003,Z1003⟩,⟨Z1852,Z5426,Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z6658,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4215,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),Z5007,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,Z5577,Z2158,Z2158⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6943 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4474 u27 27) u91 91),Z543,Z543⟩,⟨(R u60 Z1428 60),(R (R Z5134 u27 27) u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),Z5775,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7492,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4772 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5321,Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4054,(R Z7758 u64 64),(R u65 Z221 65)⟩,⟨Z1035,Z4890,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5450 u27 27) u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2783 u102 102),(R (R Z6788 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R (R Z4266 u27 27) u91 91),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u24 Z1215 24),Z5058,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2223,Z5613,Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z574,Z4516,Z574,Z574⟩,⟨(R u29 Z1468 29),Z5193,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6006,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,Z7388,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,Z7528,(R u1 Z102 1)⟩,⟨Z930,Z4799,Z930,Z930⟩,⟨(R u103 Z1796 103),(R (R Z5352 u27 27) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6414,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z4103,Z270,Z270⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨(R (R u103 Z2024 103) u104 104),Z5495,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6829,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z459,Z4331,Z459,Z459⟩,⟨Z1309,(R Z5081 u106 106),Z1309,Z1309⟩,⟨(R u60 Z2248 60),(R (R Z5667 u27 27) u91 91),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7128,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z605,(R (R Z4594 u102 102) u106 106),Z605,Z605⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6082,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3546,(R (R Z7419 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7454 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z4733,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5251 u27 27) u91 91) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6178,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z164,Z3883,Z7618,Z164⟩,⟨Z991,Z4827,Z991,Z991⟩,⟨(R u40 Z1830 40),(R Z5397 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2670,(R Z6566 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z325 u39 39),Z4174,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1147 u88 88),Z4981,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4408,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1353,Z5116,Z1353,Z1353⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5732 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3357,Z7251,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R (R Z7477 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4755,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6270,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,Z4008,Z7734,Z184⟩,⟨(R u24 Z1007 24),Z4855,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1859,Z5433,Z1859,Z1859⟩,⟨Z2734,(R Z6698 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z346 103),(R Z4227 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1203 24),Z5015,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2162,(R (R (R Z5591 u27 27) u91 91) u106 106),Z2162,Z2162⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6982,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R (R Z4487 u27 27) u91 91) u106 106),Z556,Z556⟩,⟨(R u60 Z1432 60),Z5143,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),(R (R Z5798 u102 102) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3439,Z7311,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7500 u64 64),(R u65 Z69 65)⟩,⟨Z905,(R Z4777 u106 106),Z905,Z905⟩,⟨Z1754,Z5329,Z1754,Z1754⟩,⟨Z2575,Z6358,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z4066,(R Z7786 u64 64),(R u65 Z233 65)⟩,⟨Z1039,(R Z4912 u102 102),Z1039,Z1039⟩,⟨(R u40 Z1936 40),Z5459,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2810 u39 39),Z6795,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4280 u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1219 24),Z5062,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2235,(R Z5633 u106 106),Z2235,Z2235⟩,⟨(R u126 Z3197 126),(R (R Z7080 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z585,Z4530,Z585,Z585⟩,⟨(R u93 Z1484 93),Z5198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6026 u64 64),Z2382,Z2382⟩,⟨Z3495,(R (R Z7402 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,Z7534,(R u65 Z116 65)⟩,⟨Z934,Z4803,Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R Z5358 u27 27) u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z284,Z4130,Z284,Z284⟩,⟨(R u24 Z1106 24),Z4947,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5512 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6839,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨(R u60 Z2252 60),(R (R (R Z5675 u27 27) u91 91) u102 102),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3310,(R Z7169 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z612 u80 80),(R Z4600 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5224,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,(R Z6098 u64 64),Z2467,Z2467⟩,⟨Z3564,(R (R Z7435 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7458 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),Z4738,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5258,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z3976,Z7690,Z172⟩,⟨(R u24 Z995 24),Z4833,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z5408,Z1834,Z1834⟩,⟨Z2677,Z6586,Z2677,Z2677⟩⟩,⟨⟨Z331,Z4194,Z331,Z331⟩,⟨(R u24 Z1158 24),(R (R (R Z4993 u27 27) u91 91) u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2128 109),Z5546,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2962 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z516,Z4449,Z516,Z516⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨(R (R Z2294 u106 106) u124 124),Z5739,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R (R Z7481 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z776,(R Z4759 u102 102),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5298,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,(R Z4016 u102 102),(R Z7740 u64 64),Z188⟩,⟨Z1018,Z4863,Z1018,Z1018⟩,⟨(R Z1866 u104 104),Z5438,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2757,(R (R Z6733 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u24 Z356 24),Z4234,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1207 24),(R Z5023 u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2199,Z5598,Z2199,Z2199⟩,⟨(R u60 Z3061 60),Z6996,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4493 u27 27) u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1453,(R (R Z5158 u102 102) u106 106),Z1453,Z1453⟩,⟨(R u109 Z2326 109),Z5962,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z7343,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7516,Z88⟩,⟨Z920,(R (R Z4787 u27 27) u91 91),Z920,Z920⟩,⟨(R Z1762 u106 106),Z5335,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2579 49),Z6378,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z4080,(R Z7832 u64 64),Z256⟩,⟨Z1065,(R (R Z4925 u27 27) u91 91),Z1065,Z1065⟩,⟨Z1949,Z5468,Z1949,Z1949⟩,⟨(R u103 Z2829 103),Z6801,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1224 24),Z5067,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2239,(R (R (R Z5654 u27 27) u91 91) u102 102),Z2239,Z2239⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7085,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4553 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z5204,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6042 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3501,(R (R Z7407 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,Z7550,(R u65 Z126 65)⟩,⟨(R Z960 u27 27),Z4808,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1818,(R Z5366 u106 106),Z1818,Z1818⟩,⟨Z2626,Z6494,Z2626,Z2626⟩⟩,⟨⟨Z294,(R (R Z4142 u27 27) u91 91),Z294,Z294⟩,⟨Z1114,(R Z4957 u102 102),Z1114,Z1114⟩,⟨(R u40 Z2043 40),(R (R Z5521 u27 27) u91 91),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2877,(R Z6847 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z483,(R (R Z4373 u27 27) u91 91),Z483,Z483⟩,⟨Z1330,(R Z5093 u102 102),Z1330,Z1330⟩,⟨(R u60 Z2256 60),(R (R Z5693 u27 27) u91 91),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R (R Z7191 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z616 u80 80),(R Z4606 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),Z5229,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6118,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3591,(R (R Z7440 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z722,(R Z4742 u102 102),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),Z5263,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6230 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3984,Z7694,Z176⟩,⟨Z999,(R (R (R Z4842 u27 27) u91 91) u106 106),Z999,Z999⟩,⟨Z1838,Z5421,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4209,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1191,Z5002,Z1191,Z1191⟩,⟨Z2151,(R Z5555 u102 102),Z2151,Z2151⟩,⟨Z2999,(R (R Z6937 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z534,Z4455,Z534,Z534⟩,⟨Z1424,(R (R (R Z5129 u27 27) u91 91) u102 102),Z1424,Z1424⟩,⟨(R u45 Z2302 45),(R Z5768 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,(R (R Z7300 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7486 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4768,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z5315 u27 27) u91 91),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z192,Z4033,(R Z7753 u64 64),Z192⟩,⟨Z1025,(R Z4872 u102 102),Z1025,Z1025⟩,⟨(R Z1870 u104 104),(R (R (R Z5445 u27 27) u91 91) u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z2771 126),(R (R Z6783 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4240,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u24 Z1211 24),(R Z5037 u106 106),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z567,(R (R Z4497 u27 27) u91 91),Z567,Z567⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5172 u106 106),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2331 45),Z5986,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,Z7364,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,Z7522,(R u1 Z92 1)⟩,⟨Z924,(R Z4792 u106 106),Z924,Z924⟩,⟨(R Z1787 u39 39),(R Z5343 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6394,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z264,(R Z4088 u102 102),Z264,Z264⟩,⟨(R u93 Z1082 93),(R Z4930 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2020 103),(R Z5476 u102 102),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u40 Z2843 40),Z6811,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4322 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5075,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,(R (R Z5659 u27 27) u91 91),Z2243,Z2243⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7092,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z595,Z4567,Z595,Z595⟩,⟨(R u93 Z1494 93),Z5211,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6062,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3521,(R (R Z7412 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7556 u64 64),(R u65 Z130 65)⟩,⟨Z972,Z4815,Z972,Z972⟩,⟨Z1822,(R Z5375 u106 106),Z1822,Z1822⟩,⟨(R u60 Z2646 60),(R Z6530 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z298 u102 102),Z4148,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1131,Z4968,Z1131,Z1131⟩,⟨(R u40 Z2047 40),(R (R Z5526 u27 27) u91 91),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6854,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z496,Z4384,Z496,Z496⟩,⟨Z1337,(R (R Z5103 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2260,(R Z5710 u106 106),Z2260,Z2260⟩,⟨Z3325,(R (R Z7196 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4651 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5237,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2491 49),Z6142,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3614,(R (R Z7444 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39080 ok39080)
