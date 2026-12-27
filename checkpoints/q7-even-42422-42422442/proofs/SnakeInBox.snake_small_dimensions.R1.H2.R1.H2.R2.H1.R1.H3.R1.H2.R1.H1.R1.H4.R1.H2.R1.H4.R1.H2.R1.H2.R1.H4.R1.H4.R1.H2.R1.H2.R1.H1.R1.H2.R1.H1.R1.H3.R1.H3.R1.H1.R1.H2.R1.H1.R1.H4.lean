import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864777995511398430) (lf 57349) (lf 57349)) (lf 65424633258007) (lf 1990819) (lf 3359055)) (node (node (lf 9961593105863866925062) (lf 1044909887320227848) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 17181450430) (lf 62129722466349) (lf 1376419)) (node (node (lf 122056462221454) (lf 8781478923887937257494) (lf 122056462221454) (lf 122056462221454)) (lf 5436465227) (lf 2007157) (lf 11544100908)) (node (node (lf 1417261) (lf 9002893903664964468772) (lf 1417261) (lf 1417261)) (lf 15034138824) (lf 3424537) (lf 13690896460))) (node (node (node (lf 1006706695) (lf 8264952087519248678956) (lf 1006706695) (lf 1006706695)) (lf 3825639449) (lf 15638241445) (lf 3473755)) (node (node (lf 1482899) (lf 8560172030501967134728) (lf 1482899) (lf 1482899)) (lf 125358017388738) (lf 7584211051) (lf 15033720928)) (node (node (lf 1400995) (lf 936838887815544864) (lf 1400995) (lf 1400995)) (lf 53331750395977) (lf 16577872086) (lf 109962706092076)) (node (node (lf 25841409253391) (lf 1153035864956862502) (lf 25841409253391) (lf 25841409253391)) (lf 14899888330) (lf 3326247) (lf 6420178589958019465240))) (node (node (node (lf 747680011046158471) (lf 864790088797044788) (lf 747680011046158471) (lf 747680011046158471)) (lf 11584834534455200006170) (lf 16577798375) (lf 3228009)) (node (node (lf 118208171548823) (lf 738668407435853838) (lf 118208171548823) (lf 118208171548823)) (lf 57729796874249) (lf 131407344877742) (lf 117660831105078)) (node (node (lf 88859811120685952352403462) (lf 1044942872669356064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728595) (lf 1999084) (lf 131953073193006)) (node (node (lf 62125695688749) (lf 9076861034940148318264) (lf 62125695688749) (lf 62125695688749)) (lf 15101321375) (lf 3506485) (lf 783709901670432792))) (node (node (node (lf 2885804043) (lf 112155823816780) (lf 2885804043) (lf 2885804043)) (lf 4228243487) (lf 1080992019110461608) (lf 3449251)) (node (node (lf 1261038684137005064) (lf 8781713106670514438158) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 1679437) (lf 141303419363561) (lf 117657945423896)) (node (node (lf 128104447385737) (lf 8560036937906308562980) (lf 128104447385737) (lf 128104447385737)) (lf 7986667603) (lf 3482023) (lf 15033172022)) (node (lf 11363716797751741530148) (lf 827427) (lf 3522881) (lf 918817892102406168)))) (node (node (node (node (lf 1204359) (lf 918821191039942686) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855638) (lf 7852597349) (lf 3178833)) (node (node (lf 783713206178758790) (lf 738665108900970504) (lf 783713206178758790) (lf 783713206178758790)) (lf 1728707) (lf 132507057873069) (lf 12080930868)) (node (node (lf 35736342749209) (lf 1153029266813255702) (lf 35736342749209) (lf 35736342749209)) (lf 7449731147) (lf 16443547829) (lf 12886278208)) (node (node (lf 59926672416805) (lf 8781587017975575740452) (lf 59926672416805) (lf 59926672416805)) (lf 15034024088) (lf 3473695) (lf 688206))) (node (node (node (lf 1543626759) (lf 918829986595913774) (lf 1543626759) (lf 1543626759)) (lf 106115288703129) (lf 16443547845) (lf 3375457)) (node (node (lf 17044108140563) (lf 8781587002582412951560) (lf 17044108140563) (lf 17044108140563)) (lf 1468229559387750406) (lf 7449960527) (lf 878300893987373086)) (node (node (lf 10773348927599370608674) (lf 140748494503968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 12396644407632502292552) (lf 7986913385) (lf 117659287601196)) (node (node (lf 91277957943850287122169870) (lf 936849882931986480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1826911) (lf 3457325) (lf 711652309645639704))) (node (node (node (lf 9740205143286557491204) (lf 8855337974269622157364) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12752142506) (lf 16577781927) (lf 3195245)) (node (node (lf 711652314142883974) (lf 8560027918612425900046) (lf 711652314142883974) (lf 711652314142883974)) (lf 15638012101) (lf 62129856913489) (lf 131954482479182)) (node (node (lf 783718705347707014) (lf 1071971067906097184) (lf 783718705347707014) (lf 783718705347707014)) (lf 7718232147) (lf 210014103650366) (lf 112162266251316)) (node (node (lf 1369155863667154990) (lf 1153049061109858372) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 53332555735073) (lf 3309881) (lf 783709903683698712))) (node (node (node (lf 1663115) (lf 140747554906134) (lf 1663115) (lf 1663115)) (lf 12953575583) (lf 1080992018976014504) (lf 3416479)) (node (node (lf 10268893321) (lf 936831191234117654) (lf 10268893321) (lf 10268893321)) (lf 59928820162629) (lf 132507057856721) (lf 94568603549726)) (node (node (lf 1044928033423917192) (lf 1044925280483147812) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12618104422856248672278) (lf 3227913) (lf 12885540928)) (node (lf 134702322573477) (lf 1925349) (lf 3227973) (lf 8855446045267516456984)))) (node (node (node (node (lf 1335435) (lf 864790095776448564) (lf 1335435) (lf 1335435)) (lf 35737953558581) (lf 7315693605) (lf 3424597)) (node (node (lf 95668115988614) (lf 936823494652854280) (lf 95668115988614) (lf 95668115988614)) (lf 55531042021381) (lf 132507057823917) (lf 13087801408)) (node (node (lf 1297071879269629976) (lf 1153049058022850582) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 100949364644900102929465358) (lf 974951) (lf 1376340)) (node (node (lf 15906218155) (lf 8707908128071660404772) (lf 15906218155) (lf 15906218155)) (lf 761883) (lf 3178789) (lf 14362001492))) (node (node (node (lf 188423) (lf 864786791201767470) (lf 188423) (lf 188423)) (lf 105565532782744) (lf 860263) (lf 3514795)) (node (node (lf 47832447000599) (lf 6051207674188580175886) (lf 47832447000599) (lf 47832447000599)) (lf 7047028805) (lf 110620845065368920025317422) (lf 107212987596830)) (node (node (lf 99517413531813) (lf 140748628738080) (lf 99517413531813) (lf 99517413531813)) (lf 123709085556937) (lf 206716105818168) (lf 11677384750)) (node (node (lf 131404458746023) (lf 1108015258624950320) (lf 131404458746023) (lf 131404458746023)) (lf 6510338079) (lf 3506479) (lf 864783497632940056))) (node (node (node (lf 110511187370119) (lf 1080973869248479286) (lf 110511187370119) (lf 110511187370119)) (lf 1564735) (lf 7584161893) (lf 3342703)) (node (node (lf 963857191877664902) (lf 9076545759876487626766) (lf 963857191877664902) (lf 963857191877664902)) (lf 14027399305) (lf 62129722695729) (lf 95667712540696)) (node (node (lf 1035923583015338118) (lf 140753058463776) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1089988771729391762) (lf 17248821441) (lf 123157382692916)) (node (node (lf 16308936883) (lf 9076870055333542608976) (lf 16308936883) (lf 16308936883)) (lf 1585320401457250336) (lf 3506491) (lf 864774695634255896))) (node (node (node (lf 1679499) (lf 140753998102555) (lf 1679499) (lf 1679499)) (lf 35737953509409) (lf 16040960235) (lf 3441023)) (node (node (lf 12416393353) (lf 738672805482364950) (lf 12416393353) (lf 12416393353)) (lf 14027432139) (lf 1085498367919587536) (lf 105563719991326)) (node (node (lf 3154485291) (lf 1107975676205858852) (lf 3154485291) (lf 3154485291)) (lf 14967038103) (lf 3457291) (lf 131954281152576)) (node (lf 16443154597) (lf 1925351) (lf 3211591) (lf 7527055295275178770462)))) (node (node (node (node (lf 2483101701) (lf 11274928182) (lf 2483101701) (lf 2483101701)) (lf 4362543159) (lf 107598678076773038304034852) (lf 3490135)) (node (node (lf 1466515) (lf 8560117987306438590472) (lf 1466515) (lf 1466515)) (lf 1026932878649893058) (lf 15906676909) (lf 1597518)) (node (node (lf 352291) (lf 1153055655092715542) (lf 352291) (lf 352291)) (lf 62127843434573) (lf 65428660084791) (lf 95669054717996)) (node (node (lf 26941189349415) (lf 1153049058962374692) (lf 26941189349415) (lf 26941189349415)) (lf 680011) (lf 3162407) (lf 131955757547606))) (node (node (node (lf 11208302727) (lf 8855337970971087274030) (lf 11208302727) (lf 11208302727)) (lf 499755) (lf 974951) (lf 3342691)) (node (node (lf 84023517546404981246148614) (lf 738668406630514702) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7047028745) (lf 1080995317913796782) (lf 107214463942708)) (node (node (lf 1026919682631049378) (lf 17180262432) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 131955422757064) (lf 17248985325) (lf 11677581358)) (node (node (lf 1071952929991475342) (lf 1153029269094957112) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 778319) (lf 3195187) (lf 7084324427007554584600))) (node (node (node (lf 109961364447366) (lf 918839882737614912) (lf 109961364447366) (lf 109961364447366)) (lf 532543) (lf 128108608430249) (lf 3252619)) (node (node (lf 31337759301641) (lf 8560226076996030562318) (lf 31337759301641) (lf 31337759301641)) (lf 5302231115) (lf 13577312605488242360368) (lf 109961363914776)) (node (node (lf 101716168335497) (lf 1108019656671526944) (lf 101716168335497) (lf 101716168335497)) (lf 1531287651155091538) (lf 3195139) (lf 13690830902)) (node (node (lf 64324987412517) (lf 9076870070726705397868) (lf 64324987412517) (lf 64324987412517)) (lf 17248821457) (lf 3408193) (lf 83568521297944))) (node (node (node (lf 43432789794827) (lf 8781325793804024987656) (lf 43432789794827) (lf 43432789794827)) (lf 11806208975238511067168) (lf 16040943787) (lf 10939990040)) (node (node (lf 86441664369572614550798358) (lf 9076536757075279380502) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027432133) (lf 16577896691) (lf 10603888670)) (node (node (lf 15772000427) (lf 8560118002699601379364) (lf 15772000427) (lf 15772000427)) (lf 15101255881) (lf 3260687) (lf 117661166649416)) (node (lf 65424767508519) (lf 1990891) (lf 3391821) (lf 864777994169139230))))) (node (node (node (node (node (lf 90117) (lf 7896071241543333707806) (lf 90117) (lf 90117)) (lf 34638307581975) (lf 8929278100447367282850) (lf 3408207)) (node (node (lf 9961593105864873598982) (lf 1071931485487104008) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 17181450424) (lf 13429734148749317144652) (lf 11544059948)) (node (node (lf 122058542669974) (lf 9076626829067826954262) (lf 122058542669974) (lf 122058542669974)) (lf 7449747535) (lf 64329148440629) (lf 11678318638)) (node (node (lf 26941055131685) (lf 9076680879959936892964) (lf 26941055131685) (lf 26941055131685)) (lf 15034138776) (lf 3490073) (lf 117661435084876))) (node (node (node (lf 1543577607) (lf 918828887084285996) (lf 1543577607) (lf 1543577607)) (lf 4362543129) (lf 16443613413) (lf 3490139)) (node (node (lf 1482905) (lf 8781532959386884407304) (lf 1482905) (lf 1482905)) (lf 5839118409) (lf 7584211023) (lf 15033983072)) (node (node (lf 1466531) (lf 1044925280483049504) (lf 1466531) (lf 1466531)) (lf 62127843418185) (lf 135805928259798) (lf 112161729380396)) (node (node (lf 34637770711055) (lf 9076861025044543668262) (lf 34637770711055) (lf 34637770711055)) (lf 6510321749) (lf 3309867) (lf 711652307632373784))) (node (node (node (lf 1122313) (lf 1008905279020384308) (lf 1122313) (lf 1122313)) (lf 1564851) (lf 15638257831) (lf 3309929)) (node (node (lf 118207768879239) (lf 6789140487533087719438) (lf 118207768879239) (lf 118207768879239)) (lf 14027399365) (lf 1974385) (lf 131954482479158)) (node (node (lf 96218610196615) (lf 1071964470836232224) (lf 96218610196615) (lf 96218610196615)) (lf 5839167571) (lf 210014640652382) (lf 12080037940)) (node (node (lf 62126769446959) (lf 8560226106682844512324) (lf 62126769446959) (lf 62126769446959)) (lf 14967038111) (lf 3522869) (lf 7084333434206809341976))) (node (node (node (lf 9814001136677396004875) (lf 1080976068271784012) (lf 9814001136677396004875) (lf 9814001136677396004875)) (lf 516143) (lf 8855486620552901755048) (lf 3539321)) (node (node (lf 10268893321) (lf 9076861011850404134926) (lf 10268893321) (lf 10268893321)) (lf 44535388921925) (lf 132507192074449) (lf 123155503644696)) (node (node (lf 128105521160329) (lf 828752495148138532) (lf 128105521160329) (lf 128105521160329)) (lf 5839151127) (lf 3547567) (lf 16107044918)) (node (lf 11363716799950764785700) (lf 876647) (lf 3547567) (lf 8855355973274968883224)))) (node (node (node (node (lf 1335431) (lf 963857187447881758) (lf 1335431) (lf 1335431)) (lf 93696104703966975552176150) (lf 7047258181) (lf 3244369)) (node (node (lf 86871016292486) (lf 7674584199774221926408) (lf 86871016292486) (lf 86871016292486)) (lf 1613893) (lf 15906726093) (lf 13087703092)) (node (node (lf 53328528793625) (lf 8781587010278994346006) (lf 53328528793625) (lf 53328528793625)) (lf 61028197556239) (lf 134706416615604) (lf 13423149128)) (node (node (lf 11068316686594672508964) (lf 9002947946860493013028) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 778333) (lf 3490079) (lf 14362001486))) (node (node (node (lf 2617368583) (lf 95663149203502) (lf 2617368583) (lf 2617368583)) (lf 106115288604825) (lf 16443547813) (lf 3408225)) (node (node (lf 17044108140551) (lf 1153035862943596552) (lf 17044108140551) (lf 17044108140551)) (lf 1468229559387799558) (lf 61030076637231) (lf 107212987351070)) (node (node (lf 10773348923200854310916) (lf 936839987327189024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12396716465226540220488) (lf 7986913337) (lf 123156845821996)) (node (node (lf 96218744414351) (lf 1062950674377408560) (lf 96218744414351) (lf 96218744414351)) (lf 6510338135) (lf 3359023) (lf 8855148807692109463576))) (node (node (node (lf 1188989885655097350) (lf 1008911876090232886) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 4362575925) (lf 1108016365787996326) (lf 3244397)) (node (node (lf 7895918115861830975622) (lf 8781388847497343172622) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 13490495625) (lf 62129856913457) (lf 86871619387416)) (node (node (lf 1035923583082487970) (lf 1107999865461932064) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 16309215443) (lf 1720439936224313406) (lf 12080234548)) (node (node (lf 3691421747) (lf 9076861041537218084932) (lf 3691421747) (lf 3691421747)) (lf 1585320401457348688) (lf 3359035) (lf 8855220865286147522584))) (node (node (node (lf 11476787339) (lf 135247849324571) (lf 11476787339) (lf 11476787339)) (lf 12819226783) (lf 1925227) (lf 3359103)) (node (node (lf 12416393367) (lf 1107967979624333334) (lf 12416393367) (lf 12416393367)) (lf 12249052440094493458500) (lf 141303419347153) (lf 95668115193886)) (node (node (lf 1044936279962468488) (lf 1062939679261065252) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16577650899) (lf 3293449) (lf 12885590080)) (node (lf 16443154611) (lf 1990885) (lf 3293509) (lf 6420241643651337650206)))) (node (node (node (node (lf 1597579) (lf 900818892795478068) (lf 1597579) (lf 1597579)) (lf 31339772813337) (lf 7852564549) (lf 3490133)) (node (node (lf 783713206178758790) (lf 140746615554056) (lf 783713206178758790) (lf 783713206178758790)) (lf 11953940561512800755716) (lf 16175177933) (lf 13423370312)) (node (node (lf 10625756967207516225560) (lf 9076861016248450646038) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1712209) (lf 974935) (lf 14362673238)) (node (node (lf 15906218149) (lf 8781695104366632828964) (lf 15906218149) (lf 15906218149)) (lf 778323) (lf 3195173) (lf 15033172052))) (node (node (node (lf 319495) (lf 8855301942174068244526) (lf 319495) (lf 319495)) (lf 864792845361676440) (lf 7047274535) (lf 3539297)) (node (node (lf 47832446984211) (lf 8781325797102559870990) (lf 47832446984211) (lf 47832446984211)) (lf 4899512329) (lf 132507192090799) (lf 963877533244899358)) (node (node (lf 125906229502117) (lf 114354578391072) (lf 125906229502117) (lf 125906229502117)) (lf 132506252353741) (lf 1693418338862825528) (lf 105564793733166)) (node (node (lf 131403384938639) (lf 1108016358136594480) (lf 131403384938639) (lf 131403384938639)) (lf 6376054863) (lf 3178801) (lf 92369177919512))) (node (node (node (lf 110512261111943) (lf 112155421147190) (lf 110512261111943) (lf 110512261111943)) (lf 4362592311) (lf 7584161865) (lf 3375473)) (node (node (lf 1253401) (lf 936826793187737614) (lf 1253401) (lf 1253401)) (lf 128107132035209) (lf 62129722499121) (lf 98966247473176)) (node (node (lf 101716168335525) (lf 1108015258624950304) (lf 101716168335525) (lf 101716168335525)) (lf 64327135158341) (lf 141303419248833) (lf 131953475846196)) (node (node (lf 1089970077883973778) (lf 1153056758496673872) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1585320401323032608) (lf 3522875) (lf 900803493190090776))) (node (node (node (lf 1679533) (lf 9076437670186895654920) (lf 1679533) (lf 1679533)) (lf 11806208975238779568176) (lf 15906726091) (lf 3473791)) (node (node (lf 253979) (lf 7674584207470803320854) (lf 253979) (lf 253979)) (lf 13758980293) (lf 1153054011731804368) (lf 109961766567966)) (node (node (lf 3154468875) (lf 140748494602276) (lf 3154468875) (lf 3154468875)) (lf 16577650839) (lf 3490059) (lf 112163608428616)) (node (lf 1098979476296319140) (lf 1990887) (lf 3227975) (lf 783713201815928862)))) (node (node (node (node (lf 4630585349) (lf 1008911880922333248) (lf 4630585349) (lf 4630585349)) (lf 3825655833) (lf 15906709733) (lf 3359067)) (node (node (lf 1728659) (lf 8781478916191355863048) (lf 1728659) (lf 1728659)) (lf 112163609419970) (lf 15906480301) (lf 1335380)) (node (node (lf 417827) (lf 1153056754604359702) (lf 417827) (lf 417827)) (lf 53331750412361) (lf 7986667575) (lf 98967589650476)) (node (node (lf 26941189316623) (lf 9076861023945032040484) (lf 26941189316623) (lf 26941189316623)) (lf 12765570287955020955674) (lf 3211559) (lf 131956428636256))) (node (node (node (lf 10134610055) (lf 918829986730311726) (lf 10134610055) (lf 10134610055)) (lf 516147) (lf 7986798631) (lf 3424613)) (node (node (lf 87421443301523) (lf 1107963581577822222) (lf 87421443301523) (lf 87421443301523)) (lf 57729796874309) (lf 1080995317913796782) (lf 109964249595958)) (node (node (lf 1368103) (lf 1107986671322202144) (lf 1368103) (lf 1368103)) (lf 131956429430988) (lf 17181868268) (lf 11677630510)) (node (node (lf 1071961176664260750) (lf 8560226100085774745656) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6375989279) (lf 3375413) (lf 7527046284777389129752))) (node (node (node (lf 109962438189190) (lf 105558754050112) (lf 109962438189190) (lf 109962438189190)) (lf 4228309039) (lf 132506789388457) (lf 3375481)) (node (node (lf 31338296188937) (lf 8707800029585975410702) (lf 31338296188937) (lf 31338296188937)) (lf 5302214667) (lf 132507192107241) (lf 112160387203096)) (node (node (lf 128105521160359) (lf 140753998102560) (lf 128105521160359) (lf 128105521160359)) (lf 1531287650685304900) (lf 3219847) (lf 639030)) (node (node (lf 64325255864357) (lf 9076897092324469669996) (lf 64325255864357) (lf 64325255864357)) (lf 140752589668560) (lf 3440961) (lf 963853888912801816))) (node (node (node (lf 43432789794823) (lf 1153003977105915912) (lf 43432789794823) (lf 43432789794823)) (lf 11806208974138999439392) (lf 15772246187) (lf 13087473688)) (node (node (lf 86441664369572614550798350) (lf 1153011674626949142) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 15906513101) (lf 16443662547) (lf 117658348077086)) (node (node (lf 11745452171) (lf 7674728330355460833316) (lf 11745452171) (lf 11745452171)) (lf 15101255833) (lf 3293455) (lf 123158724870216)) (node (lf 65424767508503) (lf 1925315) (lf 3440973) (lf 86866653528094))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 8265006123018195828766) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 65424633159703) (lf 1876069) (lf 3457359)) (node (node (lf 96217938911371) (lf 1107960283042938888) (lf 96217938911371) (lf 96217938911371)) (lf 1614019) (lf 110016382146554406048989228) (lf 11678277678)) (node (node (lf 122058542669966) (lf 1153022669743390742) (lf 122058542669966) (lf 122058542669966)) (lf 5436465167) (lf 7852433461) (lf 12080971828)) (node (node (lf 59926672416811) (lf 8560226089090658467876) (lf 59926672416811) (lf 59926672416811)) (lf 14362935448) (lf 3359007) (lf 123158993305676))) (node (node (node (lf 2617319431) (lf 94563637575724) (lf 2617319431) (lf 2617319431)) (lf 11511056563710617616408) (lf 15906676933) (lf 3539291)) (node (node (lf 12080840850) (lf 1153029265873731592) (lf 12080840850) (lf 12080840850)) (lf 1468229559387799624) (lf 7584210991) (lf 16107462768)) (node (node (lf 1351717) (lf 1098968476816801824) (lf 1351717) (lf 1351717)) (lf 62128917192781) (lf 16577773782) (lf 11543363628)) (node (node (lf 61026049777679) (lf 9076870032243798425638) (lf 61026049777679) (lf 61026049777679)) (lf 6510321741) (lf 3375405) (lf 7526983234382605828120))) (node (node (node (lf 9740205143286557491204) (lf 8265006135112823734324) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1564843) (lf 16577847527) (lf 3342697)) (node (node (lf 118208171532435) (lf 7231862345302922264590) (lf 118208171532435) (lf 118208171532435)) (lf 128107132035269) (lf 62129856946281) (lf 109964249645128)) (node (node (lf 127005338443943) (lf 1107993268392067104) (lf 127005338443943) (lf 127005338443943)) (lf 7718215763) (lf 210014640652350) (lf 105565196386356)) (node (node (lf 62126769446957) (lf 8781587035567761784900) (lf 62126769446957) (lf 62126769446957)) (lf 123160269340830) (lf 3424567) (lf 7527055291976643887128))) (node (node (node (lf 1171595) (lf 1080976068271833164) (lf 1171595) (lf 1171595)) (lf 516127) (lf 1049465172316979368) (lf 3187075)) (node (node (lf 12416393367) (lf 9076870019049658892302) (lf 12416393367) (lf 12416393367)) (lf 59928551710789) (lf 141303419363537) (lf 131951596797976)) (node (node (lf 828755251310133384) (lf 882795691481890852) (lf 828755251310133384) (lf 828755251310133384)) (lf 6376054807) (lf 3178761) (lf 109964048269376)) (node (lf 11363716799950966136868) (lf 13060808272824844976162) (lf 3178821) (lf 963853888912998424)))) (node (node (node (node (lf 1597575) (lf 1080950779504345118) (lf 1597575) (lf 1597575)) (lf 93696104730989123407757334) (lf 7047258149) (lf 3375445)) (node (node (lf 95667109314694) (lf 828737101985349640) (lf 95667109314694) (lf 95667109314694)) (lf 46734412161093) (lf 15906726061) (lf 1335350)) (node (node (lf 53330676293663) (lf 9076734915458884042774) (lf 53330676293663) (lf 53330676293663)) (lf 7449862223) (lf 2023543) (lf 13691584588)) (node (node (lf 90673421238059478307651620) (lf 9076734923155465437220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 761939) (lf 3244321) (lf 15033172046))) (node (node (node (lf 122887) (lf 963865983540707374) (lf 122887) (lf 122887)) (lf 105565532881048) (lf 15369543845) (lf 3440993)) (node (node (lf 30238650343447) (lf 1153049057083326472) (lf 30238650343447) (lf 30238650343447)) (lf 1646665) (lf 7449927759) (lf 900827138461597726)) (node (node (lf 10773348927598900822020) (lf 1071947978161569824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12396716473473078771784) (lf 7986815033) (lf 131952938975276)) (node (node (lf 131403384971431) (lf 936856480001851440) (lf 131403384971431) (lf 131403384971431)) (lf 6510338127) (lf 3408175) (lf 783718704340123672))) (node (node (node (lf 1188989885655097348) (lf 963880277192015926) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 4362575917) (lf 1908841) (lf 3244399)) (node (node (lf 963857191877664914) (lf 9002749776382260445198) (lf 963857191877664914) (lf 963857191877664914)) (lf 128106595131529) (lf 62129856716849) (lf 11275534360)) (node (node (lf 8486285992611741450374) (lf 140751447654432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430134419) (lf 17248952545) (lf 12080283700)) (node (node (lf 92487031301390908245950482) (lf 1153049061915164752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1585320401457348640) (lf 3391803) (lf 810731499434704920))) (node (node (node (lf 13624270987) (lf 1108015258624950299) (lf 13624270987) (lf 13624270987)) (lf 1581121) (lf 7449976939) (lf 3383707)) (node (node (lf 1253513) (lf 140747554947094) (lf 1253513) (lf 1253513)) (lf 12249124504285802504266) (lf 141303419314385) (lf 98966650126366)) (node (node (lf 1044936279962452104) (lf 1071946878650023972) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14430134423) (lf 3326217) (lf 117660629778496)) (node (lf 12416622757) (lf 1876163) (lf 3342661) (lf 6641611579735509680158)))) (node (node (node (node (lf 1597587) (lf 1008905283852566580) (lf 1597587) (lf 1597587)) (lf 3825655861) (lf 7852564517) (lf 3539285)) (node (node (lf 3422740499) (lf 7231952413996934955016) (lf 3422740499) (lf 3422740499)) (lf 11953940565910847266820) (lf 16175177901) (lf 13691543628)) (node (node (lf 303139) (lf 1153051257046138902) (lf 303139) (lf 303139)) (lf 44535523156041) (lf 974903) (lf 15033761888)) (node (node (lf 129753983303844) (lf 9003056033251550101540) (lf 129753983303844) (lf 129753983303844)) (lf 778315) (lf 3227941) (lf 16107044948))) (node (node (node (lf 9597689991) (lf 900815588220796974) (lf 9597689991) (lf 9597689991)) (lf 516157) (lf 7986864231) (lf 3195235)) (node (node (lf 30238650327047) (lf 9076473702282449567758) (lf 30238650327047) (lf 30238650327047)) (lf 7047094345) (lf 132507192058031) (lf 107214061289518)) (node (node (lf 1026915284316102818) (lf 130849266073632) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 132506252353737) (lf 206716105719864) (lf 109962840309806)) (node (node (lf 855780147877691534) (lf 7674728341350577111096) (lf 855780147877691534) (lf 855780147877691534)) (lf 778327) (lf 3244337) (lf 1080956279747117080))) (node (node (node (lf 110512261243017) (lf 5637783606) (lf 110512261243017) (lf 110512261243017)) (lf 4362592303) (lf 13282160193960349040712) (lf 3482023)) (node (node (lf 18143619768329) (lf 1071934784022118414) (lf 18143619768329) (lf 18143619768329)) (lf 15638012041) (lf 62129454063665) (lf 10200989720)) (node (node (lf 92919941079177) (lf 1108016358136594464) (lf 92919941079177) (lf 92919941079177)) (lf 64327672045637) (lf 141303352131776) (lf 12885426230)) (node (node (lf 1482805) (lf 9076861061328427384936) (lf 1482805) (lf 1482805)) (lf 15101321425) (lf 3350935) (lf 918817891968008216))) (node (node (node (lf 13691617418) (lf 7231799291609604079624) (lf 13691617418) (lf 13691617418)) (lf 11806208975238779568160) (lf 15906726059) (lf 3506559)) (node (node (lf 1302559) (lf 8560027923010472411158) (lf 1302559) (lf 1302559)) (lf 15906480331) (lf 1990771) (lf 112160789856286)) (node (node (lf 90068884478223274941366282) (lf 7231952429390097743908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 135804116164759) (lf 3522827) (lf 13422411848)) (node (lf 31339772796951) (lf 1892547) (lf 3293511) (lf 8264925058224903012382)))) (node (node (node (node (lf 4630814725) (lf 109962437754952) (lf 4630814725) (lf 4630814725)) (lf 35737953542169) (lf 16443580645) (lf 3391835)) (node (node (lf 14161207443) (lf 1153022668803866632) (lf 14161207443) (lf 14161207443)) (lf 1026932878649893058) (lf 8855504637150434525356) (lf 1597524)) (node (node (lf 1351843) (lf 90163174998048) (lf 1351843) (lf 1351843)) (lf 62127843434569) (lf 135805928259798) (lf 11543167020)) (node (node (lf 61026184060967) (lf 9076870031144286797860) (lf 61026184060967) (lf 61026184060967)) (lf 1827019) (lf 3227943) (lf 756691609017630744))) (node (node (node (lf 11208351879) (lf 8855355985369596788782) (lf 11208351879) (lf 11208351879)) (lf 516123) (lf 843815) (lf 3178857)) (node (node (lf 118207768879251) (lf 140747018076174) (lf 118207768879251) (lf 118207768879251)) (lf 44535120437257) (lf 131957436268718) (lf 13086867510)) (node (node (lf 10847144907794593103878) (lf 140749836845088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 131956429430984) (lf 2097396) (lf 117659421818926)) (node (node (lf 1071961176664227982) (lf 1153035866164822072) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778271) (lf 3391797) (lf 8855211858086892765208))) (node (node (node (lf 900812294652502150) (lf 1080969471202017344) (lf 900812294652502150) (lf 900812294652502150)) (lf 4228309023) (lf 132506789159081) (lf 3408249)) (node (node (lf 1261038684137005078) (lf 8781587005880947834894) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 15772262603) (lf 141303419363565) (lf 10201186328)) (node (node (lf 128104447402121) (lf 747687701318516772) (lf 128104447402121) (lf 128104447402121)) (lf 1531287651155091524) (lf 3293443) (lf 688182)) (node (node (lf 93091568025198314593337380) (lf 1153056760375722092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 843877) (lf 3473729) (lf 1080947480969265176))) (node (node (node (lf 43433863667727) (lf 882780298318970888) (lf 43433863667727) (lf 43433863667727)) (lf 12953567416) (lf 1071986469458493610) (lf 10940039198)) (node (node (lf 86441664369572064459407374) (lf 1153012774138593302) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 15906480325) (lf 16443662515) (lf 123155906297886)) (node (node (lf 15772016811) (lf 8560172045895129923620) (lf 15772016811) (lf 15772016811)) (lf 14430052505) (lf 3326223) (lf 131954818023496)) (node (lf 30239992635415) (lf 1925283) (lf 3457357) (lf 86867056181278))))) (node (node (node (node (node (lf 1138823) (lf 918821190637289502) (lf 1138823) (lf 1138823)) (lf 93696104730989123407855654) (lf 7315726437) (lf 3539279)) (node (node (lf 96217938911367) (lf 140746615422984) (lf 96217938911367) (lf 96217938911367)) (lf 1663171) (lf 16175177963) (lf 13087653934)) (node (node (lf 999903581552427150) (lf 7674728322658879438870) (lf 999903581552427150) (lf 999903581552427150)) (lf 61028331806735) (lf 16443662517) (lf 1376310)) (node (node (lf 33538393350181) (lf 8707800041680603316260) (lf 33538393350181) (lf 33538393350181)) (lf 123159665246360) (lf 3440927) (lf 131955086458956))) (node (node (node (lf 73735) (lf 918828887621337132) (lf 73735) (lf 73735)) (lf 106115288703145) (lf 15906676901) (lf 3318163)) (node (node (lf 1237015) (lf 8560226073697495678984) (lf 1237015) (lf 1237015)) (lf 1468229558850879494) (lf 62129856700463) (lf 16107724912)) (node (node (lf 55528357404677) (lf 1107975676205760544) (lf 55528357404677) (lf 55528357404677)) (lf 62128917192777) (lf 135805928259798) (lf 11543412780)) (node (node (lf 91277957943850287122169894) (lf 882806686598234160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6241820749) (lf 3391789) (lf 711652309242986520))) (node (node (node (lf 1188989884648439812) (lf 7896107282434980642868) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1466539) (lf 16040911015) (lf 3457387)) (node (node (lf 118208171532423) (lf 7674584203072756809742) (lf 118208171532423) (lf 118208171532423)) (lf 114912455598217) (lf 62129856946225) (lf 117660831105102)) (node (node (lf 127005338427527) (lf 140750642249760) (lf 127005338427527) (lf 127005338427527)) (lf 5704933395) (lf 210014640521278) (lf 109963242962996)) (node (node (lf 1369129474381430828) (lf 1153035866970128452) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1843297) (lf 3522871) (lf 783709903281045528))) (node (node (node (lf 1400971) (lf 131948912214094) (lf 1400971) (lf 1400971)) (lf 12953575599) (lf 1080992019110232232) (lf 3219847)) (node (node (lf 1253527) (lf 1153052356020912142) (lf 1253527) (lf 1253527)) (lf 51132727140421) (lf 141303419347177) (lf 11275583518)) (node (node (lf 1044936279962468516) (lf 936838887815643172) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 7986667543) (lf 3211529) (lf 112163071557696)) (node (lf 12416622771) (lf 1892581) (lf 3195205) (lf 1080947480969461784)))) (node (node (node (node (lf 1204363) (lf 963857187447930910) (lf 1204363) (lf 1204363)) (lf 1515577) (lf 7315693637) (lf 3391829)) (node (node (lf 95668115988618) (lf 882780298319101960) (lf 95668115988618) (lf 95668115988618)) (lf 46734412128261) (lf 16175177957) (lf 12886237248)) (node (node (lf 53330676293657) (lf 1153035863883120662) (lf 53330676293657) (lf 53330676293657)) (lf 7449731087) (lf 974963) (lf 1376334)) (node (node (lf 11068532865974057410602) (lf 1153035864822644772) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 761931) (lf 3277089) (lf 16107044942))) (node (node (node (lf 2617434119) (lf 1008901980485500974) (lf 2617434119) (lf 2617434119)) (lf 101716906541208) (lf 7449944167) (lf 3490145)) (node (node (lf 47830836387863) (lf 9076861008551869251592) (lf 47830836387863) (lf 47830836387863)) (lf 5436416069) (lf 7449731119) (lf 107212987547678)) (node (node (lf 88255274414894044026257412) (lf 1107976775717404704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12396716473473078755400) (lf 7852597305) (lf 98967723868206)) (node (node (lf 131403384971407) (lf 140750642249776) (lf 131403384971407) (lf 131403384971407)) (lf 794719) (lf 3457327) (lf 810740302104395800))) (node (node (node (lf 92919001325703) (lf 1008916274136809526) (lf 92919001325703) (lf 92919001325703)) (lf 4094074925) (lf 7584161895) (lf 3285391)) (node (node (lf 963853893275631750) (lf 9076536752677232869390) (lf 963853893275631750) (lf 963853893275631750)) (lf 15638077641) (lf 62129722695761) (lf 94568200896536)) (node (node (lf 1035920284480454790) (lf 1108013059601661984) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 16309182611) (lf 17248952513) (lf 117659824472116)) (node (node (lf 12148170899) (lf 9076861048134287851600) (lf 12148170899) (lf 12148170899)) (lf 12986944728738600452128) (lf 3473723) (lf 7084360455804573614104))) (node (node (node (lf 1417355) (lf 1108016358136594459) (lf 1417355) (lf 1417355)) (lf 35738221944865) (lf 13355938164705535279146) (lf 3408255)) (node (node (lf 1515673) (lf 6125057705276382412822) (lf 1515673) (lf 1515673)) (lf 130306155323595) (lf 1153054011731837160) (lf 10603642910)) (node (node (lf 1400875) (lf 1098968476816900132) (lf 1400875) (lf 1400875)) (lf 16577716439) (lf 3440907) (lf 123158187999296)) (node (lf 16443187381) (lf 1876131) (lf 3162439) (lf 783713200205316126)))) (node (node (node (node (lf 873787397950750854) (lf 109962437656630) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737953558553) (lf 6778560549) (lf 3424599)) (node (node (lf 1237139) (lf 7674674271766769500168) (lf 1237139) (lf 1237139)) (lf 125907840344261) (lf 15906676941) (lf 13691805772)) (node (node (lf 319523) (lf 1153052356557783062) (lf 319523) (lf 319523)) (lf 53331750412365) (lf 7986667575) (lf 16107503728)) (node (node (lf 1433647) (lf 9076843009546522525732) (lf 1433647) (lf 1433647)) (lf 778267) (lf 3309861) (lf 123159664394326))) (node (node (node (lf 10134560903) (lf 8265042160611307880494) (lf 10134560903) (lf 10134560903)) (lf 499763) (lf 909415) (lf 3309923)) (node (node (lf 47832447049751) (lf 1153003977508569102) (lf 47832447049751) (lf 47832447049751)) (lf 5436416009) (lf 131957436268774) (lf 107214463746100)) (node (node (lf 1026919682362613922) (lf 135247849455648) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1080987069898653896) (lf 206715971502136) (lf 112161863598126)) (node (node (lf 1071961176664260774) (lf 8560172056890246201400) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6376054815) (lf 3309873) (lf 6420241640352802766872))) (node (node (node (lf 92369178402950) (lf 117653516173366) (lf 92369178402950) (lf 92369178402950)) (lf 4362592287) (lf 132506789404841) (lf 3424627)) (node (node (lf 31338296188951) (lf 1107963581577953294) (lf 31338296188951) (lf 31338296188951)) (lf 1044949476249731208) (lf 13577312605488510795824) (lf 105563317338136)) (node (node (lf 128104447402149) (lf 140753461166112) (lf 128104447402149) (lf 128104447402149)) (lf 1531274456545771588) (lf 3162371) (lf 13422362678)) (node (node (lf 31339638579237) (lf 1153056760107286632) (lf 31339638579237) (lf 31339638579237)) (lf 17248821471) (lf 3375425) (lf 83568118644760))) (node (node (node (lf 1171471) (lf 7674521149379438624776) (lf 1171471) (lf 1171471)) (lf 11806208975238779502624) (lf 16040943819) (lf 3539327)) (node (node (lf 18144022421519) (lf 8781388851895389683734) (lf 18144022421519) (lf 18144022421519)) (lf 130306155323589) (lf 13651122103080490516530) (lf 10603839518)) (node (node (lf 11745468587) (lf 7674674287159932289060) (lf 11745468587) (lf 11745468587)) (lf 1108007568553951382) (lf 3244303) (lf 13422461000)) (node (lf 31339772698647) (lf 1892515) (lf 3342663) (lf 7084360459103108497438)))) (node (node (node (node (lf 1105927) (lf 1008916278968844360) (lf 1105927) (lf 1105927)) (lf 4362543157) (lf 15638241477) (lf 3440987)) (node (node (lf 1253523) (lf 7674728314962298044424) (lf 1253523) (lf 1253523)) (lf 125357748953282) (lf 1957999) (lf 14362894422)) (node (node (lf 1368227) (lf 828752495148040224) (lf 1368227) (lf 1368227)) (lf 62128917192783) (lf 16577872102) (lf 105564659515436)) (node (node (lf 61026184060943) (lf 828753594659766310) (lf 61026184060943) (lf 61026184060943)) (lf 1728715) (lf 3309863) (lf 6346391613663047041048))) (node (node (node (lf 11208417415) (lf 1008901980485746734) (lf 11208417415) (lf 11208417415)) (lf 417835) (lf 16040927463) (lf 3211625)) (node (node (lf 87421443301511) (lf 6125057700878335901710) (lf 87421443301511) (lf 87421443301511)) (lf 57729259970569) (lf 131957436235950) (lf 13086916662)) (node (node (lf 10847144912192639614982) (lf 936856480001851424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1080987069898653896) (lf 2097388) (lf 123156980039726)) (node (node (lf 35737416622125) (lf 1153049060304551992) (lf 35737416622125) (lf 35737416622125)) (lf 15101321431) (lf 3473717) (lf 6641611576436974796824))) (node (node (node (lf 109962438312073) (lf 1080973869248528456) (lf 109962438312073) (lf 109962438312073)) (lf 516151) (lf 1080992019110461640) (lf 3424633)) (node (node (lf 1261038683667218440) (lf 9076734911060837531662) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1053954476615417994) (lf 132507192107217) (lf 10201235480)) (node (node (lf 128105521160357) (lf 7674593222366639472676) (lf 128105521160357) (lf 128105521160357)) (lf 1761367) (lf 3449251) (lf 14362001462)) (node (node (lf 11363716799950966136882) (lf 1153056760509939822) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 876645) (lf 3506497) (lf 8855301930079440338968))) (node (node (node (lf 9961593097067773902854) (lf 936823494652723208) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 140750441922744) (lf 1941613) (lf 13087522846)) (node (node (lf 104464276177038) (lf 140747555078166) (lf 104464276177038) (lf 104464276177038)) (lf 1062963875027697860) (lf 1108019665060905138) (lf 131951999451166)) (node (node (lf 8633859947400709554314) (lf 8781532974780047196196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101141145) (lf 3211543) (lf 13690847308)) (node (lf 65424633258023) (lf 1990851) (lf 3490125) (lf 864777995108745246))))))
set_option maxRecDepth 524288 in
private def p20040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10141124a7b8cce18d41f24a2d823e053a21dc1ef0a15013621d8aa08097012c000804c8bcf006c14a451981ca292a255c4db087e12ea0e3c985038e1462112c28515d5071e0e38977044a257c578843d022e009c2f3813d032e011c54485670ada159433385d50cca18d42fb8a7b131a110457083f909ea0f94255898909b612ea2f3c0270b931664332856515e5089620d844302b62bfc23041c7804e2bc402385670ada15ac2b286670baa189c33286350bee167c0e3895f022e10f454d813d14f626342208ae109ea0f94255898909b62b7a0e3c02715e2011c2b586270b6e17242b685d50bee159c33385e70836047c2218225043205440cb8967038e07240c084c314f225ec14982e1093a0fe42388989086e0aa428b8a2d13190896112898d0a562b2c4c5422588862bfc4b38af1044a034c06c88f306e6292a112c41b14f225ec14a898f0a72262c282822495ff139c4c74a8f951e179a28cc9870a322612112caf904492bde08b843d027d14660138af1008e15b42ea85f70a3223cc560898d15ee257c57dc43d15b514662b586270b6e159c33385e70aca199457d897715ea14644af8afd8886293a57dcaf5131a10e453d852b12be262c20e896715f2110c08f896702a2065c0e481c70986120422f82c9052625ea57cc27112412bde221898f145a2b6c21b898909c228ca56dcadb05512bd61b985208a33263421e81170ace15b42b586670baa189c31a85f70b3e0aa409f813d0a32065c1f2846b08da262421f84c095e7011c578c01b15df25ec576c285083e2bae164829e952b045c06c81f7152a012a574c0db12412b9e4c48ae589c2263a571c19b027928b62918a2d06be262421b82a895c310f4154835f0a452b7e21e8117145a14841fc835f09720aa40cb85f515ae04f255cc8f30b3217bc55c8add8552263456dc35f0a4128260068a0895b307bc0524ad78c4e167a1cec39d05fd2b5608b8ab9027a26340cb8ad3888a28b41fc84b886e3111429383f909810db61b8836d07412b4653a863c959f067409e4acd8392131c4c38acb8a72263a564c0d712412b1e2148a7c958b0a145044ac381aa248255cc20515712b0621c836705512afe313856a957b03a401b805c9573045c55c45778cb215da55dc117027a2a4c0244ab9886600bc09f4ab782c60b5402f40d1858a107c22f40cd81a200240664ab5866a15341ed45a98caa16a2559c17103512ac62168138955f11c425c4aab87820412065c0970195180e25783110bf219a430148db8baa19122d3caab0b4d236604b80a491a7234c46d84d111b12ab6032808c81130194044452580ca01d2290c52107e61492555c6690cdd2aa608f844902a1192e133864a8ba719dc12085e30ba52a9e10486710b8b19842e24aa5850a10b41504aa380ca022a544c02715112a860fc813e953f099c13e4a9d8016100a54dc43d054d2a6601982a8952f047c2238402952b04fc549c4bf0ac92a4604e836d06a12a3e33385668b6b19642da4a8d88aa04f4545c4bf0c792a0e53d8a83008d182653a860895130a9c543c047150b17bc541c6650ac919ae335866d0c192a06004800f011529fe18f870e8c2319843084a7d850a0b2c14f4a7b822e16642f7813f0a2e0aa253cc2c908bd29de21f84608cbf0954139455f8abe197a53ac6650bdd04ae08a812a94e71b34111870894e303dc3734a6f8dc21b5405b86ca94db0ddc1c24a6b887e117a534c10304d60242533c2d9074a0baa530ca6107992996079825d015a03e2531c0f304c201f407d4a6184ee297e31786310bbd29761d183ca8ab714f429f84f90846100a2acc0050ab6156252dc47705bd296603482f100e90dd61ba83a094af0f3c52ac54914a727b431445818cc21602528c41f0531293e08f815b029d2936206812a835701ac0d580889497025c06745eb8c4e17aa2c9c6670b25292627c8522948f02641244a3f83e202922c2ca3f0b09280624f81ba8b1315842c4460594021812522c471096d290e224814e9483047c0a840c9812e032251fc66d0c51192e0bb81ba8c0319b430045c38cb2192a2b1c5630b8528f633385e68ac315843024a3b8cd2169a30cc6310c3128e62af8616946f179c333863e946b070c39a44d78ca6135a27dc4fb074116ee335866d0b7511a61f3851e88cf119c1f3846894670fcc1fc84b694630f9c1f484b6945f0ee44fb4a2d888a147a329c66b0cda194a515c3b90946150a514c22b04f9289e114827c944b04840918248944709d44f2854893d3128c4f44a218936150250fc03b011528760438104943717642dec6690b79286614382890741285e0e581de942b0d0c1ac4a1386860da2508c1770491283e3ba807d0de528360e582089417107422f4a0988520a7a25fc6650b3112f62a389e50469024625e83f1097d023e04780070121281e33b82730bc3158c2f04a05894a14542a24a0389460ee428a85429403195433949ff8a9227f60d486730b5f19542d749fb894a27e61de854893ef128c2a445ab8cda16aa4fac097002d27ce2eb89f18cda16124f7c6750b1718c42c549ed8cda19aa4f5c22704f927a612c83b90a92279e13b89e58cd619b42eb427b863e0eb41e7427987f20fa42a080a30a1508d613d823504f1278e07983b104ae03e21e9c2dd05fd0f461e9838b07a1278610b825304f1) (ReplayFast.packedGroup 6 0x132c22a404d9116009c02882b908620894026856b12ee03ac1af82a9040a08bc56188f306e6263429481ef131503ae07588f30ad625dc0268051012e02940f7898b15ea14a44c645998036011a075c0eb12be222c02882b9004e2a0c583456b81d6257c445802700a20ae4218856b11e616641b9835f131a2b341544599911601341128ae900a214bc4c5898f0a720e0c4c3854d09a21ed22b5c02700a20ae458640eb809a222c0138051057210c4112811f01d625dc2b5835f055217d431385b70b3223cc01f814f04620524223826d032e262426581c88b330144218888b0572009c2b5835f05522b0c102456b81d625dc2b5859911e515ae4458ac31116009c02882b9040a2b0458340eb9116009c02882b9086217241af82a915d20812026c88b004e014415c843101a60814154835f0c9a15b42b585650baa189c33286450b3e236c4af804d12ee03ac55c404d809a2c1a46dc05108620aa41af88c712ee03ac4798367131a112431a8a4908aa10244c548c780a210c4154835f0b911946296898c8c9b034c02882b9009518d602884c309a2132c55789868b930144297852d1316263427ac4f908921472112c051089a05b411288f302d200fc08f888b09ea0b5c1428599012e005c2d9c06906d91666075857d807e292a27ac02700a20ae4218803f023e14641af82a90bde19942b28097008e006c4bd8285053601c400b422591162b0c11244c78c86116e313856b008d11062b688db08a90896112888a853f236c2b642258046014421882b9040a2b0456e420580a20ae411241a589a21152028c599003e261414f888b006e00e401a88f312be231c08b843d00a210fc2208989131a06941878367040a1722028c967053e222c22d898500a2058c15684650836261c2338599006a231c01c895f006e23cc00f8ae70283066c21e8117061e131c32686510cb217542f9859d0afa0aac0a080b70105116e2cc829f111600e44af843d006a231c01b88f3003e26144bb8b0b0b4217542fb845b087e11044c4898d061e0d9c155445b92ce26145778599053e222c01c895f006e23cc4bb843d006a231c00f898503362c2c2d085d50bee194427a845b131a0d9c155830f13122b8402882ad130a2b9422f44f580a20ab44c2846708ca106c4c384c715cd116e2cc801f053e222c01b88f30072257c58585a10baa194401a88c7033610f44c284f50836116c4c385b3098f0c3c23684c7096113d62cc829f1116007c01b88f30072257c58585a10baa19442cd86670c6a00d4463819b087a045c005800d00a20ab44c2845f14f213d427c898b08260f944c784e109ce2b2253cc4c3080611ac56b8ae68c93199c32445c9828229e415545998b921662571c6590c99172602882ad130a2c142e4492181da01722d9ca311311166602882ad124216640e3888a8b33257c4bb896700660144156898500860acc0b2897b08ce107c2618465087e11044c4898d033a01342cc86650b662be40e4429f930a0144156829e95c3107457f45cb8cda172c1204921930a17240ae8051055a016a2e4c98500a20ab4445829f856625ec0a8c285083e0a7a028c151130a01442e4803912be00d401b801f12ce231c479819b087a03c408b816305aa2c040a08205131a110423283eb0a3d1f4e53e897a8b9326140a8888b0fa6257c21e892112ce00ec463801f0b922aea564c98908da261a55dc11715c5248644588f315862482549c0f5011d248654989210d992a4e4458af1003e01242b6856b0baa189c2fb859f003e23cc560898d08821f4c4af843d1242045c09e8ae112ce065c1fc819d131212ec22e86d89243014407587d312be222c00f80d315e20124479856d0baa17dc5608afb13191f4e445805101de00fc4798ac300a22bc401e88c702b6110c00f800b008a15b42ea85f71626262411782310296099c0d681e680a324840288039006e23cc4bb82d51592257c4bb88f303ee1f4a028c039006e0144027895f12ee23cc40bc1f7102d24864458977003e248401f803b12be231c5788ae9087a2aea490caf112ee007c4798a931242257a549c0d9152524864bb88f301b22bc400f803d118e248407b80450ad219642c6811104e2259a58ac41b08e2136c24e4b13886e0c3c1534abb9576066c4b34b1184d203fa587c0f704e20442549c04915262c2a586c43d15292c2e0fb8af6838f03b402c4151930a054444581c705aa2c12584c3c304d20412583c52113192c160b18aea96070a1414f4aeb81e201720e3caeb038e0b54069805c838f05744af82d512ee00cc0698ac911e6025c581804d038e2632581c43d00662c062d085d50bee0aa41af838495ff14ac4c54aeb95d62bfc47982d501d21b6257fc2d512be25dc579c1f70ead2bae0ae82d50e152b7e0fb813e949f0a145274ad7861e12c20f3c1e704912b3653c804d822e0132565c19701192a0e1028ac115ee29e656b85f4949f0bf414e43e185e60e820e3c373019d05464c28151038d0896542804a82a30f740138a83004e0894578804702a2257c1f0896682a308942028a7912ce009c5788047149e25dc08f856b0c4e16dc1128413131605440cb8aff15f22b34557ca4513110f861f083dd0ad6189c2cf813d032e06744c48aa189b62aba53cc97b15fe29e2541c4430882257c4c68af1150508964c3840f12f6)) (q (ReplayFast.packedGroup 6 0xa447c4083805a0c1421c82a70be615dc2bc88ef096223c447b819f010623d4336810b0a261f922bcc149019a065c32644b181ee0d9c405414d853a29e40a682d5123e248c296852f124e13d4492414d94f20b540a643df95220a9a0a6c4b1009a00b4182829d00720f7c4bc896904e215f44cb84490c6a053447a8a1d032e035c04185790b1e04422beca79059625f4026802d060a0ab421c852b054e26544cc85f30c1614e4330899105d20caa1efca79053a00e425882cb009a0ab433383df0af9199e182802d08620a9c2f98577089218d40a6819700520f7c478457d92c614b44b844b1809a00b4182829d14f20ab40ae8055059623141ef89790afa199a1efc02d060a10c426a82a70be629d4571863d131611544ba83df081214b4258898113062a344bf48c592d225944b184310a5a14bc1538aaf14ea2ada45fc609054d12c60cf84b08ccf29ac47a406780ce05fa014c02915990a7633388bf009a29e414e82ad11820b5446484d50596231421e898b0c7a29d425f813d032e04fc154840b0c62232c28b8371119d258613482808ccf01340768a790cce257455882d512c12ac60168305055a292e21884d5054e17cc3058ad08ccf29e4156804d01da2ac4333803714952b46564832c959f10fc20d84db08c12b3607b8082919b14b429788cd119d2b261e38382958723cc30483289583106c2304ab984ce09fa32bc02b0cad2ac615686230a422ac255bc63d13152ac6015865712e1278e11284d513c52abe26484d512da25c4546896e919b2a344664a9b88aa262c20488c5158e2332548c60906552a3627c8a8c951702c41544667860a199a541c41f14f929e6076838494d7035c36e48ef81fe09ac0a4466791de00ac33388f094cf110c5164a6389c2117a52dc15d0072016a528c763016e1e62527c74b043e1da2526c60b0bd127a60e289e894630f040804a1d91ea03dc49149e39516262a4c9ca3d0529263e21882a6844b00ac112498d886604f24c5c40b08a919b621884d5054e19a6304832c899b135426689928cb300dc32c4667887a066c31cc63911e5199621282988cc3135426989908cb303a402c4657931210f40cd86388cab28c4535464f94662a32323c553050518ee1828303119518e62fb85a1027918de223814c828300ac0a04631886629e20d2c4070349014614280508c5f03bc56c462780420892312c0251575188e0198a828c4300cc585461d822a293230dc31714cd03ee07980fa82530454094412f822a04ba096c115025903f607980fc81f303cc07c413d822e04f22f1c26b143915ce2f185728b8f178c2e345b98c6216e22b8c6310ae1184e318862e8bff18c430945d58c6217fa2c1c6310b0515b62ea856c8abb189c2ae45f58c4e17d22bdc6270af511be32a846e8aaf19542ab45fd8caa17f227bc66109ed106633084188b4719a42d1456f8cd215ba2fcc6690bf1173633685cc8b1f193c2c7460b8cb2182a2c6c6590b19073633381cc800b199400244f78cae13da237c64708dd106631d841887cb18e41f245d18c6e0f921cdc6250735173e310839a8b9b186c1cd45b98c460e6a2d1c61d073509062e882408aeb173c120456f8b9a09020e6c5b9039905d62d1817480c715bc03145738aea018a2b8c57300c5155e2b88062800b155c002455d8aba00124c4c43d00660c141534987805a2c4a4bdc0f1156d25de0198af692cf0474558495f85122a42479c0331535236e1438a5a918f0eec53147d3850a29420d5c03d035505fe090817e829b047c0a6414b823e052a16fc28705bd0a8608689e28273047409c4137823a04da09ac11d0269052608f814885370a1414d41d3850a0a82091c12303a50d46144835085330a1414c4635807e236a291c03f15f90a760168033117d014617c829c809b0144019895f009a18d401b852311b6263428a87068a470144019895f009a18d40ac85228f3b06cc04840bb8176005a326c0f5010518d6028803111e5187e2128a4e8bdf056401c814f823e111c0a7422f83aa0292028c04d00a203b411782ad056225ec1428ac70536262c1c283890a520efc4c6836b07c1131601c815911b508be3e9822f12be13144bb861f11e62a0c4c685ef0cca18f431a89668c8b03dc3ce463580a210c453c84551312130c2228ad50c6a16862ea85a08bdf014426289770c3e23cc541898d086217bc56d461f809a03b40288037012e2b644c58529131a0dcc28c44c58fa60144218852f0a5a262c4c6898f09f214e44c3864d11e6187c2d085d50bee1914154845506be131454689888c9b1f4c02680ed00a210c401b809706e62abc5468665131218f4326422f809a03b40288039118e25dc0ac88db131a14a44c581ef045d231e3e98051086214bc4c5898f118e17d431386430a72261c0d28966955f17bc154835f019d1f4e0268051080a102c3e94a8d888a147231ac0510862191431a4a79822e06742658a8c94af2a2c22a4a498a2a1f5a328c3af14ad15ae1cd856b06d1148e4bb80510ca20dcc224852294872b4422a46358c6a11524c2c39f06ed236e08f8a42911718ac307c6690c1d19362628454827f045c09f461f822e10cc56f4617807e2aa2026c04d12cd148e028852f0a4613e44c545c9822e2b3a2dbc39b0ad7185c330861e844b10cc55d420581b61b32075c40b085e) (q (ReplayFast.packedGroup 6 0x26c40698051088e25d41ef89d5133a011407389d9138215a42c6891313bb2c3c4a949d9883a056c53b499d883a0ab422f44fd89fa048a4ccc285002e01c40e9499793362656210815714ed1fa621581f1026d185e3f383170fd10f7e01488af1362238c4ca89cb132e00644cd8aa505f2185c1ef4997805222bc15c843111c62a2418289cf058625d44ee83d9067926562188029115e0ae44ba88e30042006c20580471512159c1828a3d139e0a4c17089dd07b20cea4bac029115e238c01084c312ea26541efc029115e008423c899b085a10c415c8aa505c22c0c16189cf060a0f7a4cac4c3005222bc4e582bf0036011c55f8643132310c44c5497580a22754270c4e113b911e621882b900321034220417f88f205fa467c029115e0ab415988cf08c523de00d804891930fe41f4850a8ccf008402344c585560122220c441008d0c362168b0280a301444ea8029115e0c3415682c1057e199c4e7432b8052011c457430d805222bc19589cf1192276402889d5085e00a4457802711ee0aa41af82a7061a0c2419589cf10da25d44ca89cb132217b42b6804901a613141c1499585862b124c8c40b132125d64ec8029115e009c02889d5085e23dc153830d06120aa4195805113aa276c20489cf10da25d431f8a3d1322272c17c82c3053525d602889d513b610244ec842f08aa132c4d848f78656273c01488af004e17dc2b68047005222bc464c0190036266c461c9cb085a0be40e9432b805222bc01389d900a2275421784c9060610e41538405081617cc4e5860b06560b840e94439885e132418188c8853b105c21c4051918627644d8829d1396107c47b89a3033a01444e748f7853a272c4ec8437005222bc4ba803d130e266c162801911ee273a162c41f00a30b14028429d93b210dc01488af004e26c4436801b1512011c184830d0606159c2b289cf147a12fc53a85c90552268c14e899b082e264614a8293074e0d0c17685fd0b9d0a76221842102ae0a724c3c15714cd25d64ba88e2930700a44578019133626060af842112ff07b409b4975805222bc4ba897d803625e657689ca92eb00a445789d9004218dc2b28a751186261a47cc1db11f118de01488af0c6e011a492c2b31395248e20b829291f3105409648f786062a2216ec2dd08f923d6156846691df036c4a948cf883e272a462c2cf08cd230e01488af0c6f0ab415b82b30c6d1ece01488af055703544a9429d918a1182014c029138203c414e8431087a27544d182d502c600e402e429d8052270414e897b13a90a764d887b3053a00e401a89a311c6089425f863d0056273c16882ab0562199e4e5859d85f20a6a155c9b10f660a7401c89a3006a238c11284bf0c7a00ac4e782d10b3e17d400f8029138203c4154835f098a0e1a14ec029138203c402c87b313620ab416882cb139e272c01586670c7a268c25f80330cae04f44718197155900ae26a82b508a900a614e82d50cb2244c0148a83139500a614e802902c2266c00e841705aa296c4d188c303ee00bc2cd8593025a088407686d4805300a414e82d500b62af401a891312a6238c5188a708053233c4e788ef11c60c14387829d119e273c16a88ef11c60c144d888c302ba268c015819b157616742cf85770bea00a41c3835f055523be14e82d5006a071a467c29d118a131414e80e985aa0cf2014c0e912a600a448948c994860a9a14ec8c9134600e44ea829d139e0b440e348cd852628dc22a48c993aa277414e89cf07b20b4429789db158e272c3d989b1056200cc31889d909ca0cf214ec52f13b62b1c4e589b11186135415d898b0c7a199c4d1829d11c619b601a80650391199e15d89b109aa262c31e8a75007219b41538031005a244c47180e90ccd230e461843113a9231627689dc918722e421e89a291730b5452d48b18c6a27723f2c2d502c22af2017c02f03ee04fa3d9c40b0812272c56389da8ccf11d433380568cdb26c426a843100720c0c18289d911c611d4041866782aa266a330c4210269193613389ea8c83164c31f84548b9310f42e4463b862e1b7231cc2f9139d18de4e789cb083e014231ac43f14c5185e26a89ce8b6b1de436c80af0de5163e21681348afb164c10a812c8af30b3402d44c587b22772258c52f13b511d600e840d08aa18fc51e859308730a4c09582a585c20604292422f803a08bc096429d8866278a0cec43d006606741818638839310f401984bf033f2b2c09e41918366111c5204083836618da02ac04d14f20a740418055032207244588039055a0b544648431054a230c26288cf06ce22e447785ef0c76067c3f2810b10150a960418a79009a0a7402a8191039222c445c80d7054a18ec3d942a585aa233446441c9916200c4156815d02b2232446188c10862135454d863d14ea0a9c466863a8323020c53c829d03220b544648635119e00e429685191185067e465863b099219a41524191810622e414e8a79055a01340ae81591192230c460843109aa09c454d86410b6a07240cb86170a5a233a02aca7900aa020c16a80f11192230c466804d0c761c3a033c19108ea019a0a7c4d5099225b20a6c17d0805020e53c804d029a020c16a8305005a0ab449180f114962472041ca7905aa0a740a684c502b200e453c82ad01e2053c026802d060a020c4b8899d130e067c2f985770af2) (ReplayFast.packedGroup 6 0xf263bc87570a361dd43b9877d0672128c18c890d0c9e242a1cdc6f302121b621b2c2650a8e0d8e4f780fa86570ee416c82aa85cf13ec28542db895e1522041c08306210aae2a48605062109be28a89de848314c4101c55f0ce107f62ea8674839316e433a41a18a7a14fc21181a10939066613382808323099c0dd4187831223820b9c51b0a8d052e12f80e58a2a151a068c22b0505020e2c480fc80c7110c0a540518c3219d2014c2df0741001636e86d100fa1b2a001c083000a000c21e89a302b60142001c24101a206640c8800302e600140418077005222bc4368063122626c4028815b13461314059c1150ace15942c984bf14ea04ac4bb82a70552061c0c1820303fa02cc2ba855905b6155a028c003005206640928005010601440b284e10f39018e028800300c607242b38593012e06640928005010600a40a889cb045e03940888164839303440c881c8848309040318051000a10fc202845e84830014270805081a30144002843f005203444574199933601440318005084222c20c8c005005225f4457415f807627d2031c0050592018a08bc43d0279018e4d88029115e272c00d800501061174156817300a210fc001807710da064401e803b1346244c08b843d0482159c2b28a3d0b2612fc53a862112ee04f447982a9138202cc0fe819703320d8c0af85590976266c16d846b082e29ec14a812d0a0613dc0314191939600a4457801b000601941208565000606440284241855a07260b9832a8323072404681b3134505ce0148027115d001601488af004e001209bc0990245001601488af000a006c4e58137133610b40c881ed02e5064609b899b085a27544e0852f13b607c40b9caa5022701cc09c4005805222bc4ea82b9000601441958565097e00144c689a3022300f40c84005832e04dc4cd8029115e275415c832b0aca29d421884bf05520aac2b4858d0106000c4a980051346054c4d889c104e22a4c088400593aa10c401488af05720cac2b28a7505520b9c1b184bf05560a9c1d985690b1a000c03b8051093e21b408b897704b607f405b80b3000a05cc4d882db0ae615c4303839b04820c441e4826f02250b9e4ea8029115e0ae4195856512260b9c1b28029115e244c21882b914ea0aa41af8003007614644e043658052020c107816a85cf000c01d819100a10aae1af81371336020c01488af05ce0d9448983df02a60aaa1efc029010614640b54365810600a445780d9016227044bb815313450b9e001803d0076268c48980b112ed04de04180030052049409b803d02d104de01481250106000c028806502d206cc046408381060f7c028800300fe268c21e8365005222bc09b899b0032009403b849f10da2a2402385670aca28f42c984bf14ea04ac0968977027a0aa412781cb04b605c41d982410ade16b40d481c108f2275416782c9139e272c1808293052a0b9c1a185b8810704dc4cd840d13aa0144202808287bf1c2c1b2c029115e0ae44ea8051087e00a445782b708b6233a09bc051005222bc09b82ad05720adc4ea89cf087e10840d1c4e308c504de028813713aa10840414137805222bc028800300fe268c01281a306ca1fa40f689db026e102421689cb003601242b38a3d052a03bc28287ae86cb27043f484b0834700a445781a3055723bc4e041a383da1ecc48981a3023a000c04b813707da06c60328016834700a445780030076244c1558003007600a445781a313aa0ae40d881ed06ca00a445780030346275415c805100fe268c0128137080a10b421589cb05ae276c00d88130092159c282899286cb00a445780030346275415c805100fe268c21e803b1226009403b849f10da0c4c1ef859f12ee012c2b3856514ea23cc154836506c602cc2b089cb05861c2a2b0ca3d004a045c00d840b0ab20a5414982db074e0c442b085ce87bf00a44578abf0092006c46141b180a2000c03f89a3087a244c01488af004a2a544e041a388420144041c4e114ed01fe01e8082800701fc01488af11c6008400189cb0036011c2b284bf03620f7c4d141a187f2142a03fc029115e2494001c1b1134600a445788e3004221b457689d50006266c00c807f008e0ab41608639053501fe2068019086600842b385650b2612fc30e812d0c4e263409f81cb049e06840d185cb0b4a063a001c1b113462bb44ea8433005222bc4718021085a2a9458182e105f20ab44e78989060a17cc2fb8a89158615dc2b6800300fe012c085895281a30adc15989cf1396138c06843df87be26c222dc4e3139d1056156845a87bf10f455d41b187be275431b89c11302266c1ef89d50c6e27040ad898312ea00a445788e3004206c42cb8abf11ea011a0d8c05112ea0f7c4ea8637138227644ed84150a46244c4c18029115e04ac15583df13aa18dc4e0815b12f225d44d880510f6a07043d681b107be275431b89c10a46244c0ad897911c6254c07f86448c6f0f7c4ea8029115e238c4d88021132a266c00c86370ad216344cb891301b227724cbc03f07be275401488af132a266c00c88e3004218dc2b3859311f2276c20e8979023e025c4cc89cb045f105c117499587be27544ba899500a125e61ef89d512f20f7c4ea8975005222bc4718021133a276c4cb80ef1381265e01488af0036014431b85670b2623e44cb499d805222bc00d88e30042)))) (q (q (ReplayFast.packedGroup 6 0x29e6081810500760232538c05705ad033e00780ce829300e40a4447d8bc209d20bcc17908f929ae111827494cf02dc1db80f8826704cc531c177032912ce25984b50805264e2198992837b0e3c0de4439856a10e2015c4310055296e0128a948b1b098c2c64a438756284a4cdc027133518e618b863886cb0ef41b241cd823607320bac11902e9248e1de8a4282e7097c0b944f5803a248a08bc033022d0dce1b984f493eb09a455541eb83d627d23e9c2cd0fa5295e2a0849709160e841a58402949b09a43bb4a4b874a0c941e74571875e0c7c2b84a4384ca151a0b9c3b502e507ee1de89f113da03e40fd8546872f0ebc1e641ff93da15242a2839703fe172a51bc3b7015e03e250ec1c30cbd283e1d883cf0ca218a424f89f10c9601dc07d4a018a9e0a024fdc3cd13f3294c2a344d7836e06ec03284d693ef00f4554420d826205b2105c20d0476082a4fac09909f92636012898c845f164c11749e3803a105c14a49dd806e025c07180ce92eb10944ba49db94ae04f24ecc01d082e04aa4ebc157133927560068a9c936310dc4d84979860625e24e7c1971541272e1828a889383102c1494625887a18924d8c30f1511260e20d89829347038c02b499d884e064c09a499b85660a9a4ccc0d90095265e1de80fa932b29341494993880e11522eec9f304e916a62d485dc93130ef42bb89ef14c9069614f81a485ef138c04842c7884a0b1c17b498389ce1182255c471095525f64be89830e3e07043b84983837e070c396497d8e3225f43a0427b84f616d62da862892fb07143994979886e2a224bbc15708c125d616182f688f3009c23c4631806618c2222c4dd088a29124a9c027055124962388a9685ef0bdc14c491389d2231219bc3d9066d22be5478046914f0ec42c2464184ae09d230ec6410c3921460a2844a909f17142ed40c7818a031c00b484982f606ea31cc3a50c71123e24784870805142628385090805211e1d785f314a60f323dac3f307ce142a3bcc3c3018204023bbc3c30182040a313c263095e27fa2c2c0fb073716141e640d193860acc453408381a2020c1cd458988e60b7a27bc265115d020e04186f309ee16243b242e3849a06fc31341e3863e0f2a072c1cb01ca16ec0f141bd87320b8c1ab41b9837a09140dc462782e2063a2dcc49305fd15ce1db85b889ef020c3b287770de6095c1de85730406144c1bd87788407151c10184f68ba30c6431344f7843e13da2d6c5131425068617d853e81a31d94041c5d101061bcc0d080d10e1512c62a784b081a31c8411580d10f6a028c42440d18b5a154406845ad84ca16b447783b1049e03cc41b883902e2233c428483784561ed22d6c0f304ca0ef412788ef106e213c0b888ce83431744379808303421dec1d880a30e8e16b41328721049e03cc39a8171119e1d5a100c31f0ee906863ab82010106174428a85510a7e14f421184c30146142c0d083f309f20bec22f89d30992275a100c5d10402211a485c5510501211e39a85ad91de1c2a100c6f3077a099404185d10e4203cc0e0817106f6283c45981a90b5a16c42d7858b0ce603f42a58201014615bc127884691670ef4132851b116523d6114827e91df08ac54f48e384ca27e2470c26113f50bb62fc860f05da0e641ac4371864a0dc246ac267144d06862a881a091a701f446a46078aa214fa2e8c6f30c0e1b64085877b11a6154429f82fb0ba1234e26185510672174221dc43b0505233e28a81cb0ba6151a461c513116b14c41018546916702dc2a588af93de03f2303c6f3115e1df42a981990e6a1dd403e808f0a7e174426f86069163145448d48af8ef6042c36c486d80ee2802426c1a90b1616c23dac54f05051ece21584270a811eb6114828281cb0ebc072479d82e207040c7464f891e296417346458476077a31cc2d905d918de1df83da8c4f096425183b906e117461ed83bf070915762ae85d089131244244840281130ed404446198a26185612c85468c0f12bc473408381061bca1b4c05106d118164f685f3875e052a2b1c5150a61020e04185630ec917561a1851306b219ac2a345cf876e27b42dcc265011116d64f685a5877609944fb458d894a15222b1c0730b120e6c3b985730eee0e9c3ab81cb04960dec3bc83430a0a087c1ac81df0ac618522c4c10d0ef515de1de814a8aeb09cc2eb89ed01c915ce05187468ae3128c1b84519876e02dc28b8a1286230b6425183108a0704ec103445b8a9a11aa044c5130a8d020e28c845b0a062a7c13e82450486130c14183bd04ca020c3ab85150a8e19c42e2870b0ae21d1c10a81cb0ae60824103844d01ee04ec0b3816b009e1dec0398773067e064c044832511a515c609885710a7206522b9c7570ac30ef413285608ae304c40f945198a32020a2b0c5150a8e155e338855f0a69140e041850305061466115870a8a07153c3be44f78a0a14c2270c5130a2a213226bc03d002d1316252837088b71314039855307ae116a262c083096303bc141408381061b62235c4950a7d118e28a824102950dc626b85488107042c3bd80d300e61dcc084876506e2020c22dc33907bf15441ed4083877a09942a983db05021dd4189826705b21cd43ab8a0f095e02b404143c98b120c421b8c3bf0b6a1de43ba8757019a146c1e485530502099c0478735141e12bc45983711169) (ReplayFast.packedGroup 6 0x55426089a1032e276a272c4b709ca137c29f48ad84b21b142a448a5915a22925c3c40b003a23325c2c3130b7212da456c2b1115929c61fa83ed001a0a1453846c18a2a1b025c1c26514a92e0614289c705622732538c46114e12de65bc869096ff1a9c18f869896fb19fc085867a969b1a9c19386928ee72d341928772913f0a14068c0d105620ae444f4b7b850e0a1427184db05fd2de6086867e96ef297c13a4b27862e0f3a357c3ad07621aba21dc54f0a7a0fb41ff843a81830f0c0608b2696eb141450a4b37802601d259acb37166a2262426c17100fa21325b9c28d127d298e24a8a6295cf09645734b3785722cda574c2b311012b9e1258ae715d12dc61318a548d8b294c1e545b9850e0a142dc45578a26155c0444289850e0a243624ae383962b8a362c3c107411ab6187869886c71b14356830506060d8a5b7cb6316d20a14157894696db0fd41f6845e96d727b416d4b6996be2d8c4a64b6784d6040a5b2c3f507fe14725b1c3d714312d8612c82748d8f0eb41d586c696bf0f5450c49d593aa02325acc3e707e21272575c03915d52d3e0118b4e951712fc53a8a8b027d2d3e00c80d90091296e2088b58934710f415b8a5a931f263c149429f8866135414f4037806e268a4c7ca8f169d00b60168305131d27761af89dc86130c242e6456b85b20e9c2b54599804e166242fc4af094a217a0d1c43f03452d7658286e30ede042437e4b5b860a1ce2324c6490905265620582bf0bcd0a7e22a829f169d264e26889928bef17dc2b68b4e89ef0ef427b4839894620e247bc2bf11ed20b6289882c8d83144c360432f85d2103c4ca832e93b700cc4ed4b59831204aa000c2af05d2103c15380010525276e21989da96af12943284ae184322b825aac3c104d2040a14ac01b081e0a52586cb0d0e292d4e01a805896a300640234b4f804a011a54cc43d153104be00e812e969b1df4190878693f30ebc4fc4773864e1dca5a5c5510a792d260e58aee968f07142c34b45838a09ca5a1c27514be0f425a0c54f10d92cfe1088272967b0f4452f8ae89677294c1e8448b843e281a16ec48b05b906be12581ae967301f41e445d382e2174c2c640fd84ba03f216dc26305b502ce01980b2941f0994507429d803a0a7226bcad509ad17561da85d481cb097c07248cf84be233a101c259040529561d78a55079907ce56281f2963b0bf458e4b378562225259ac2b3136d27e64fc83ce96670ebc30a4b31848607ca007c00f00e9048608e8120965f19ec0878690965b09643284b2b908e1bba594c69706421a4a593c28907fe0fd428f8376824304840ca4859874a0e8c42c4b25874a0e8c3c04b23883a10840f945ff8bfe177a590c3a5108d2c7e284854093f70ebc4fd46cd8d9a042c3734b1d884a074a1cdc3b1073603e258dc3ab07992c6658786f0962f139c16b4a6794ce1d52381c7030e112c4e15b819c961f1ba40df86ea961b1c2408686e6960b2c14085810f0de12c16365810d0dad16161d882570b091c0e58287029617086436a4b0784361d52067c007019d2c160df870081fb0edc05b80fc940f0964503808896030ffc1f6850a8b4f1e742d3858c93e704244f94aff839615ba091c22702452bf6503817295c702dc5714afb8496077a410c24b049a208257cc26b15ef01d42928848952f2b5c02c456f82e2093c2b7484f8396084c54b45ab84ca16ac04441d9801e02920c6ca3b0ade07640c642078396094c570884f040d2bd628b8530908b003c004808c90872bd4421884495eb087c10a884a93e709944f941dd83960772511c25914452b4612f8ad10a3602c455341ff93e227b40ff4af184962ba2568c3b515a128a61348a2895df02c45714ae984b206ba573c5d70a0727b404443658a2a097c10a81cb01e60ef44918365119e19c403b816f0b8a140c0da4ae586860d5a421c2191085280627c87b50a3d075e1348a00835f087c13a406b835e01aa0c5c23f03ae062a571c25f0a362a9c0b94ae184a609d20ffc26503fd299e12e8a6695bf099c5004add84b228ba56dc515048112f61298515077212f256ccaa3006a0b5a0dbc1bb036e00f45514ad7800e01d24cbc265132d284615684f493e709d44f98a108cc7127c03b81b88b8f171c3314ad58242047c0db436391c609941de836295a3146c2a5417f83de14f2035c06b02fd0b8e1718587849a09da06ec5870b020372566c50114292b2e1da8ac38a3605cc1a180b106d1109e0f98427026928de24985408b5719d42c58a3683f7098c2d581fa80af00d402b4abd85d213d20d4c263094a06a2513c269144d2aee1c9860f06b12ade2aa853e956307bc2a042ab87720aaa49ac93715a624d2502c25b140912de1fa83fb096d11ae2a7846a955f144c1b24aad820600ec0824aa9955a03fa550c4af12a92a761a883a09537098c04444918b8a082a099c49102652a5e056820894230ef453245a9812224d20c7c47f031d0b8e2d482e28ab728642ad486d892614fa16dc3b905b511f623e867683ff238c436899683f707fc0d340bf83f611f205dc0bf0175016e01a805a839f073c5084087810e2a5a53cc10500ca29e20a6c24702992a5e0428016826b04d40f945838b06177a426c8c704c2213254ac9f101f5178e2f180711527028400b414d944a05341244a91826205a2544c1d10491)) (q (ReplayFast.packedGroup 6 0x484137456f8cc619021fec54107de1004558850a87ef0c8c5b9426f8d4a0ff41fb8401144a1a3c133868d0d0a12e4252856f0d42154428f826e8adf1a4433e8a25077a099c342868d0d6a19d42c5856f0d3219e22b7ca2504ce1a1435a86750c2619bc348867d077a03cc346825101461a6c34481cb0ade1a0c0398695064a2972347c68f0d5a19f45128251077a1abc33c80a30d121a6c282868d0a2a1aac2dd85468d5f04244c4868c8d5b1a3c51286a507fa0fdc200826b0d0a1a3425c81c3094a147c28a89b28d5708440e58afa8243125409046a980fa129c18c88dc88770c1421d46638bae27c44f686628d4f0ec453246a3876216e2331c9970cc6238a2a4c3af0a911a7e26d896c8d3b12bc03e88b28d33042c532469783960fb2349c24f01e60ef40b888ce8d2309a4512468b8a02077a2a1c5430469080634582010ef91a2e193831b0f1d185e28a87608a131b9418f86dc83770f1c0dd86170fc506ee18f83250fc106d60dd850903691a1e0dd8ad5010d19fe134890a8bbb02dc10a851704ba283207cc5dd01f10b76175839906ad05f60be82dc8cf71b1416d466984d6184232fc28d074e0d72245c24b0915192e0df865e8c3b14142ea4583875616e21acc50506b1150e52f83cc86030c0418185a30cde150a070c0e10b0609d2308c3c11556003408140dd81ba03e2300cb39118d17ee12c89fa8bef10f42fb89528bc7006c15e898e83eb0f045558103039b01940064095812a07d40e6857f017116e61d183cc88e72c740e984290a81057e239806905bd012e15b804a801b00340af457d801a2c7a2aec00d152502ee00680ba8a3b00342f14087801a021a0a6c00d0299135e00684d68a1300344924489801a1222279c00d14ad12ce00684b2818f0034063448f801a123a275c00d0a11100e0068402802f003400b44b7857a2af209fc433004a006425b813f09d6086c02444eb881a15f42b344b7804a103400c859b0b3e164c55f812d0442012221dc2b50cd200b21fac0310871038e04b80e3045d0f1610b89f2870300945a8436389aa11e2151c4d1081e00740c4861c8513217c41c8834850b2a6400c85f6836300340d8401380261ec410f87ae802708841118810801b0fd400980a3050a145435d800d0d6d030616d89ef118d003606086a30876003412588731679004e06086a30876004c35786150cea184c142800d07a20c4c59485b916990a16060801307ea0df41e28a18822b045420b801d0ab9030625b8013001a2dbc1b18b6880270a241fa80c107020fd407680a305120a14580853d0a82004c2758b16801b0034144869d001a0fd41bd869f09e60ef421d800d096e020c1fa80a30a26080c15186b889e700341fa80a306f610ec35886b3138e1aa2272c51304050036351843b001a2de41fa80c10d3e1b1c34e85130406028c34544b786fe0fd21ffc6110bf50c261da834307460f2c31489ed0a8e150c11e830887eb12dc35184e516be2dbc1fa83ff0d261a641bc851d0d3e144c5b186ac89cb12dc351800d0d2219ec08482890cfd12de0068691096e2864272869f078619fc34c82590d3a0e8c2c2830f14a9139612c851313f60e8c34e44b7801a2cba21dc00d0d210c46125821d04e90a1e2578a54838f0c9c049c6c50b1900561e083da80271554006c00d01261a8c0098697074a071c21d86a7002a12dc1d783cf0c5227b4300858d0d0e192c03b83110d31003650c84b7001a004c0e3843b0d4e024c34c833b09460a1c35584e513a1004e0398014801b10ec353801501261a8c25b800d00262dfc34c808b0c961a1c27984a711ba01cc19d46b5875e1632355ca4d0d81174e1318b5689cb0fd41ff8a4d0a390fee36285f2838f005404986a300e6268200acb3701260fec35184e50a822c0400a8b7d156209a413e4015802a2864049843b07f61ad40e344e585f600520e3c3130d460f4431489ed038e1a8c18983d10c5227b427283a30be61af413d86aa89cb17cc35f446194a629721fdc0150026028c03a82fb160215021f6c2630ba5071e2f986c2802b00540e3809307f60fd41f683ff050a004c2728a1906fa039c07682d708c223bc4ea8b11078900563648014850f024c3518b7d07862dfc25b86a70d321a7c2518b65050d1b2604986a316fa286435ac3c30705005600a86a709cb2d0459b40158986024c3518b7f0986071c25b8a711292139400a826713d602920e3c1c70d250a1e28989d0838f0a1c0e38b6d0d6a227a0e3c00d038d1ad604986a306360c9c3644287966e1a4c143828505fe024c351800d038e1ad4439c31b0d311ad6142889f09ce22aa049c55101251ab625b89d30606277a049c19901261a9c0068013011a27d427286990d5a13ce27986868d5b12dc47344f380fa19fa272c4a509461ad2049ca1907820f541df8199096e0fd400683ff09e60a0c4bd851d14821b040068013012612dc27289b3134a23944e8819b16b51396006801301261ab446b88df10e62c4c46844b789ca1a8c25b801308b615344368074938f144c1da8202915b16dc50944e589ca127c4e389cd075e1a5c34883a51159273621d84b6938f13944d0c697062e1a62455c9c7056622aa328c25f0ca113965c282e1096e130c1fd83f5050e0a145bd84e505fe13744e389cd170210c42058b87009a2674466801b1156) (q (ReplayFast.packedGroup 6 0x256c29c89590a5e24ec1ec85f706be03bc1c14001805600fc49b8001009224ba000c023129e10c449b802b0046253c00084d5007d0006000802f128a008c4a7840b08aa233431e82e114ea00744a582e9000600b445d84750a4a064c493401d85a200aa000c023129e00bc4a2801d124e05543f4899d12b2000c21785ef12aa00ac000803f85a2252a000c023129e00bc0008944805724dc011894f086200bc4a2803f110a006c0258a3d13820b84205805b0056262c4a584c3066e256a02dc431004e18f43218a75157e254c47b835f01a60e12025c9370c7e17c42b3802f128a00fc4428023129e102c013843100560aa447b894b06be034c0258386807f00fc4978039124200fc49789370046253c218802f128a055449382a30006056449d852f12b214e44ad403f807e000c011894f005e251420589370c622554024894b09be0cf4025c3d912b50126011894f005e2514205802b03b618f201fc02f128a008c4a78433081600fc22a863d03b624da01fc023129e134449b403387f21272011c023125e012c02488850fca23ac16a8033007e008c4978981102e24ea019c033007f01244428023016624ba019c03f00922214019892708420ab40178945055e252c0d1805b12aa22ec187802300922214497893b0fca23ac0fb8818807f008c497804b00922214156816301e2008c497802f128a10843f2846500ba23ac21f8035126e0abc4aa88bb1296050401f4049804624bc0258049130224ea024c023125e00940178945003621ac019892701c601fc2cd859f147a2afc2fa804901a603644758097147e256454c88f308260ecc14985e705b20e9c1a988ac81c700bc159894480ff008c4978025005e251400d88af004624bc012802f128a006c5438023125e045c0cb8621153223cc03f800309562a8203fc3b3005e251400d886b081e0a5414983430ad500ce0958023805e2514011815d110a0acc01789450046055c493815d110a006c0ad893b126e047c03f8567147a164c27a8a5b13b2038c17080030302252c58a803280ff00bc4a2801b0cce2d3c03f40e3805e25140118157124e24dc0ae88850036296c4ec800303020bec58a852512aa26c445d403f9226000a019c97912a9008e01980e3129600bc4a2801b057a00fc47580230252249c4c087e91276256406c8413008a159c51e829305d2275c001412981c6252c01f88eb004600bc4a282bd0036110c0238567147a12dc001898312b500fe01f8987124e025c017894501c6252c15e801b004e011c2b380e7045d038e46284ed12b500ce45c8884805f00bc01940b382c2012a017c129005e0b2c442402f805e00ce576894e805f04a4161802f129602cc5528926805f00bc4978129055a0a5c019894b0166249c0a8813d007a00fc49d88bb11d600b4542899881670d8c49b4033858604a2017c0b3006600bc49381ed00e6259a059caa5009700bc4934033926e04a4156804b089a010c49d892f02d604fc49387e9006501fe47581cd1175012e49d807f02a200fc025407f816625542188129089a010c493816d003201fc45d80e30586252a0a8c937023e10b409e893b02a2012e47580d9086204a415682c3163a252c00181a50095054604b801700e22a9209ec15312fd02ce01381290586252c21c8407016504a656289590a5e04a449d8ac512b2102409e8151005e24bc0ac8937110a006414d861f05c2000c52d84d1031216542c985c30c7e12141f1845482a304f409581590572221209ec13d110a0ae4017892f023e2b144ac8b030c3e20741f383e90a0a15f4409413d8d0604ae017892e82530c3449340e3856e272a059cb1d000500be0178936806714bc4ac402f816600cc0178885056e0acc095894a805f00cc15680b3087a038c4a2801d055e252c4bd893b005e166c2c98a5b13b223e4001818112b213a417d8b59141500be017865911d5038e01982ad02a202ca019c0b300662214094894b01c604ae162894481c702cc01988850252252c16980e308d900ce019812b129500ce00c80b3087a00cc0ce8955070210fc2b385650b2612fc52d813d139e000a095c01901660b144a28417044a15942c885e50cce04ac27a82a51175089621e8033097e172409e8955032e0bda059c94f081a0a74112888500320a7c059894a844b0a740948224853b253c15a82259296253c05982ad056216744a240b3881a10f4019886b044a221400c829d097e18944c688bb032e0194046803b11d62a2c0598048853b00642b28046844b103421e81db0b22179431e845509a2000c4ad82c7128a00744f1812d0a0a14e44ac41db897e19b411288ba8253195c45d8129129e1034015866d0c7904a632b88bb006a19b42c885e5053a2514166861f0af2000c0b18411031224ec09481db158a2562071c0e30be2277454c446d92f623ac579893a885f14bc49d400185d211b4264842f08160c0c24180010c9217c2241c46d0bd2170c241468f80d20bc446d468d843e198a103c24b040d0b8e0df82e28c330ebc30c468984262d22342c0250b9107d651281f48d070564575402d856a00b2097c417025d0536122814c82bf0bd40af418d849e063233ec2150481081e1088206819f033c03a42e384aa0b8a2c2c10d0b0912f610c84bc831708dc0c5425d84ba213a33cc5cf0c51198e5bb83cc8243) (ReplayFast.packedGroup 6 0x10240498794881301cc12d846b081210b61be87728813096c2358105083a0ec452e862913da2384204432b865617ca215c37d010510a6130807d061910760398b250dea1bac23586ff08270ebc200440985b61e3a12dc10504b6043437c86eb00e61bd41d786f705cf0c5c23082da84b7041403986f10e6609843b4807d05cd065618b8768820b0f0c0ca808584d60414081808500fd06560ca83c304d229e20cac19504b6043c36884130811106e03780168827095403986db00ee0c3436e425b881201dc399875504b601cc173440987860404201c06f00fd0b9e3998767061a1da20cac0a305ce1ddc12283c303290b9e1e385550786028c201419580e612542a08279032a01bc21582df05cd100e29f853d02be126417344018d6a0c9436241378a2a2a9c2f9403383d604dc2a083eb00650ffe26b8a33026d0ff600480a487f7153443643ef81ce28c21f1c5050a6d0f2613581f4831728ec0c541db843a076a1c6c53d0a82137457b438794be0e5a1c0c4a715650d961d783fa86c7027c07f806f01750d76248867085d70a34175422b876208aa1adc51510590d5e0988194867b145442b433780ee029c51842f787b2251a0e7c17704d604cc54480b3039e1a1a106c227041908ae1d6880a80c301843a7822b0eda1e2c3af879107721454101406181460bdc115876d00c21b8408486fb078207d4135875f0a421cf428a83370f32070c252809113650cde55a838484570bdc2a88283066e08ac389433785ee15443af867f0df61b8406680ad0a4222c2195c5150cf90c3e13580a3013e021c07f80bb02f6212412481eb026e14f42a084dd14650bde3cb82f70e9e1d7c2f985150cfa14143c8430d895e0c5c19542f781460e0a163c17f050503e61d78317016b0b64463807d095e0f22030c06107721e2a030c0610df602d43cb867f0eda07d4135875f0e7a03e43cc81e90386163412586770e9e178405189e10dc103e603086fb016a1e5c0fa826b0e7a19fc3b6845b01f21ca20f4c2590386279c2c640f9859a1e2a05ac0b50f321e2c18684a3063e19443af40b5861a1e2c03086fb05ee12542a082c70eda02d439e826b14c605dc124807303d21e0c3a780f9164d0bde17b830d87461e4217bc0610df60b1c3b687290f160b3439e826b04b2093417b8783062e2cb424f8af685ef0b1c3b680610df60bdc183c09f01fe01c405d42f78dc20b4e1118662859b096412682db037e279a163c06103ae1bea05ac0b5040f0c5c2578b2c82970c7c2518b2c81f318cc2f08af0816b01cc3c140818bae0c1c54a406180c21cf4060878a80c302d4030874f01021ca412782c700c21d3c0408729049e2b7c3b6875f042215bc09d8515040d0206030874f01021e64166826705a6242c3cb40818e9e116c23587970eda2bc42eb86050ebd0186030872905ee018439483bd01021db4126814b0ebd018607c80730ebe1db4186879900c2085c05186e0861b116c3cb8b25108d0b1e3cc81c5058e1db217bc799038a03e43b6414b8296279457042cd8eda0184108875e816b099405a874f05ee1db41258277059a175a17bc0b50332153c3cc82f70aa20b4c3cb42f78e9e1ca412782c685a7099c1de817700e607fc3c1862914950b364f685770ebd0b1e13383650ebd08a62a9819882eb15440cc40818a9e020455c40f9953e0206114808080c307140cb875f00c21d3c05ac0a3010302043704061877a095c079824b0396288c32080f90942128c2eb80b513e2172c0308996810326243af406180c202042bd81748553297c57042a582122bc2083c3c300fe041a151ca1b0d550a7e0388016853b107420d8540853305c40084275958a187c2a0426f8a2a097612e85c504dd076e125850503b609d20d1c3c3161209a40d140ff84d6021c07f42958a260884298426f8ce2248a112c2eb07fe0d5a105c8e3060e265a0edc5ff02a90736037812a83630a6433284290a75069628a8762833708241058237033609ca0d1c00b020506761268272805b148401641618b4605820c4c3190555060e23f854082c319bc0444157947219c42b9415586b60e341ae41538a0214da0a8c2b9056627220a0c4d90ca6238a09fc219043608543e7413d849a2d12005c00b039904ae00586688253002c3084121801606c2006c00b0019047e005857c823b002c2ae40eb8016156a05dc00b0175038e005851c810f002c04340d980161222063c00b09e502ce00584b280ff002c063405d8016123a02dc00b09d501260058402802f002c00b403f895e2132008c26313fd002e340811f00160474137803f00220ff40b3804902c9004613781210022124c03a404b877a118a024c45d00b100fe09083ef08020044051850b146e01d2017c183119d00b628b8000805706fc0b8825505b612bc4fe402582e206a2011c5150001007628980018046253c01789450562000449b40038862266a000c001110a00bc4a280030c862afc2cc4003803a24bc011894f005e25140758955088e009400184710056130c01681b3097500b6011894f005613544a5895b07b2130c01789450002221400d88bb0cce159c51e89c105c20cea015c023129e00bc4c88944804b008c4a7802f128a102c268843108a900760008885004a00bc4a2801b098e008c4a78001110a00bc4a2801b08160a7c4a589930006))))) (q (q (q (ReplayFast.packedGroup 6 0x7a05fc1d70d9602fc0eb80930d9e1b9424081fd0db902fe05f8413003d06ee3de84f30ec502fe0eb80bf037618a44f68923074a126413d81a483770ec41d281bb079d02fe0eb84010126112c13283b1074a0f3c4fc86cf09ae093405f86d483af07fc0eb842f0216024c3748481064a0ebc1d283cb0c5617e431c86f683af075c20e83a5165510760ff83c708ea18a4049801f13da238c24f826715ed07fe00f81ff08272b7c58241ff83ae024c1d2841308021bc41d786e904b207fa209c62913e2024c1d283b114ca1004132871d03fe1d52200cadf003d054e0a9854083af0ebc1d283cc81cb184c2d8401f83ae039400f8317834610b20ebc1d701ca007c0d1844683fb16940fe863883af075c00f831708022c2403b80930dca1ad433985af004a1b3a200c401074a104a200c31703ae1eac21487e6862f007c0d183af074a1004072810b03ae0e9420e8317101910761d783cb0c5227b425041d781ca007c0eb854f0a7e14f4235847f0a02156c3db8283041e05fc3e087bf049e072c0ef85bf0bfa10722adc54f0a7a140429f847f08d6068c08587eb0506083c0bf87ef0fda093c0e581df0b7e17f431c87f2883b18e43e341d7803e075c20e801f0a9e0394085853d0a021bbc10d853795b617ca20ec41d0d95081e257894881f3098c57f40e581ca03e4103883b107a0c7c1e8862913da17cc41442078a6e0e8c43082db0cea184c1e8831f040d14de131828704c6218c2528a5481cb03e400f80e50f8a075c3f889891051039607c801f03ae098c29b80c101c914de3f088071312214a250c2db101903e607c8317094103e607c853f08fe14dc1d283af079e18a44f682db094114de1d283af079e18ac2fc86390e7103e61d2801f0a9e03e40d1801e8a630eb4298413784be04da298c3a5164d00960e080248a3b09344f4402d86be00b2188c10f062113fe049806086030ee41804495856e25e20c6c4950a81060e2808183031903963f880e5050d07fe12682d2803f007c28e81ff021e1b6a0ffc01f0efe024c28e84ff0e6d007e00f83170a3a07fc08786dc83ff0e9400f83170a3a024c39c81ff0e4a095412683af14c114760ca801e89b3016c29e4207874a0e8c432419b84462d0a00fc4d9003e081c39b819b0efe13fe1668722840f081c39c819b09b2081c1d283ad164e18cc2f082590da213fc1268a6a89ff007c38c4207874a007c26c819b040e0ebc1e786330bc21c9427ac255037e161a103c3a5040d13ce1268ae089d708642f989e5061b0934325419b89b20434087819b0f421e9c1d687a505ce1ea20cdc4d9021e0f0c36886d50dba1b6c10c82550a2a0c3416d80770ce219dc08085c50bc2029c0cd44d98eaa1d9c1d2836489af14543e844c98f1e129439c44c7894a2172250c75b16421dfa0ffc739037e1c920cac1950ecd024e00f84a10332007c2a78092818b07fc59540938126007c25080c500e6073c5928a0f16551286250846b003d12ce12f84b2896f1d6c2578730890b0e9424244b384c61cc2244c4a516e103e625984890ba61e3c07c878689671bfc2e986ea894301cc0628093039e2c9424488470ba61d8a244c7410dd6117e13d873882430a7422f40c58912007c13483c302062ab40628120893317cc3eb4029891a00a2234c4a30f8d0fae1f584688923248c3d0446382d6118c0b2448f807a00d40b544899612007a242c3250ba5120e1e68b6b0c5111de453807d0ed104be0c08929025e2c744a344758aaa0f1c19d81cf129911b612c866288c7108422f4435845a02a449e41f183e20ac457441f192820ae443e41cf839e0c7c18b8786839f1e3c192877e82971ccc4638768827f2c2c36b40c384462c1a05ec0c3017a106a08ac48d11921502036c47700da0b7a054c115027e02a208ac13f0446087c3e640a98fa20884420401f80e62c942318093072e18cc2f0801f039e14542fd401f81460f1c082814b08c6024c0398b25014207bc0f8841b003e17ec28a83970c5617e412c8a55086a1bbc3ad87590daa229c1cd84a90c36143c11180790152045448f414b88c6024c0398b25072e18cc2f085fb029614540e7caf10e85052e2318073164a024c4238b25075e1d643ae875b02960b9c3b181cf0e61118e0398767074a024c4238754817f096431480bf0c6511863c083170f11112e31d86da86230964188440985aa112a0a8c15111490bb61a584fe835f18cc2f081ae83c30d3405241058a7a150424a8554810b0f0c04240e587460e944044099863e1bda049c10501ca024c5828a9f04ce05dc124809903ce0292072c09301ca0bb40728073081204343b8876b0ece0c9405181e10e8910260728073020a1bd437f86f9064a028c0f086ec85db235413381770492027c1ff425b9466135a0f0c50507460f1c1d7855514ba14fc315847f05d90396235809301ca04343b580a314c61d1409285050eaa17cc0e582150cde16f40f040e5820a024c37886f90146298c37681250496141407286ee81270414204844700e610b412d8093064a10be37f810b0dc9024e0828073085a0e941d7842f01261bfa223c6eb02161b4212dc46b04b510be085841c885b1b6c08586f4883b10a436e440984b601cc082841d076211ac21684090e761d0452e82650c5227b45178738881301cc12d846b085a041420e83b1164a) (ReplayFast.packedGroup 6 0x24c58783870469143e40083a304c6143c27a8a548a1f12bc3ff44f581462c12254c0c110cd08d612a8587046a088c3cf409981321bfa248c31f0f11111e39780a3034e111c37583b109521f242dc862913da124428a87c089531bac1d884a909d716e439d44a98dd618a44f886a709ea0e8c415441d874a07e20d3c1a7095210743978a270e6511d623a8740883b13ac28784a903461d0403085130e76107439c450f89d6140e5a0831689eb211c39844eb8952069c39944a989d612a40d3874514521c121f2c5a107c913ce13488d907fa2aa2263c4af098d0dc60e0837089d7028c254c1a70951135e25784c88953129436b831704c612a4030876b0ed2144c1d18309063e1dc451b84b98a021752254c3c7062e024c25c84a9156d12e651b85010ed20b6c338855f0eaa12b610d8562895311fc4be82630ee215c43b444a5878e12060d1838286370eb418d83ca86e30ebc252848106e10d6e290835b0001128610c8536893b0e8c169441d863e0c220d3c1a70e5e069c20e4475863e1ce220ec0a3083a0c5c12680730e3110761d782590da2043c16982e787461cea0d3c41d0e9611d41d682db095e19c43398677147216bc2f0874d05ce069c3a480730e3511d63698223062e11d4166871b09fe288428081d0883b028c20e8073062d1076143810f0d9e13ac36a4287850e0e8c24c428784aa10740df82870e4912663c482cd0e4d10761d78a61083a093436741f99636140c31441f7837e1c9a0d3c3af04aa06fc0b8801100ee1de40d3830d00c21d0c0fb81f91485123628d817300a2290a23ec1730eb907ee0fd830c88eb043c36944718bba171c57a444b895212b453d438180fa0e0221ac3430b6e14620eec24b0a2a07742dd8614885b153c3d640b5877a02d21fbcb591581035e1fb80db01ae21e21fbc89b01aa240218ac26505c50bae53b896c848f19f42a340f981f219ba022c2ad0089090610f8814823f125c08f422982da04e63d9813883a3144c1208a9a836b091c0e881b483eb16f42ec830c812b03cc4f685cb1246143c04a419984b22bf20a8c21f0279046608c811b0b9500b601686e302a219fc36d819903ea154c1df822906f20f6c04183130d961b7c36e80050da20eec16c860305d507d60cc8551077e0f6c1bc833883331b6c0cc8061045219fc1da86df0d961b7436880f304ca072616c84af039106662a88b4b0c0e0c540cc848d050605fc3da84b903e90c565a586070846154424e8471033207d60fa86e4807f12bc01f41c9874e144c1a181c90a9507d6290842d13be144c18a41518dae07d4371802d0db605441e0854d08b62ad41ed83850a4a29641b68a3082a31b7c1d382590a9a116c239853f0a7a2b5c28085d500c20efc1ed8ab500b213a40a88082866f05c40df8626862b14543ed42ab82e206fc11cc3bd055507d636d86d7005a1b8c18a86e507ee0cdc0fa826b08d202443e384350f82128c03b8a31080608e4030433787ee070c12a81a90da908e61af85170a4226ca0d4c219140a19dc2f086730b5e19c42e28515143a08e411b81a9066e082221ac7c704b2062616c84a303110fde36b86db07ee1b2a214c0890cd62b921fbc6e50dba2b7433785f904ae0b641de80f307ee01841bc808305d61b7a1fbc1610dbd0c5636d86e50dae04bc36784810ba21b72175c3a705b20c541754161874e0582171c3a70c390aae257807d002106ee10f830c807f01f4155402d807e1b8c01682290cfe06ec365403f8dc600b422d803e83f7175c4f682db0db906ee36880c10db900fe37181bb007d07c60bd807483771b5c36783c90d9609340dd85d715c21b520ddc9ed1246145436a41618686058201fc6e3005a1b4436b803f0782153429f8ab5002a2a5c4ba86d909d207c201fc6cf037e1b2c01f86dc832711f430a402d8dc600b40ba81930f9615444b084290f55064e0ba8551086900b601681930f7a06ec3e587df059a1f9a0ddc1930fbe0f243d581bb13da112a0ddc5d70375064e0c981fb0f721f0c25281c109ae24d20fdc19305c61f143dd81c5049a13d42eb8171094a07ec3ea42e383260b8c3db84a5038616a2171c193038a1204171849883271b5c1e481930d9e096428e8b470bae27b4524892283271e7c28e87a6825f0714367402d8dca1b6c09783d9005a11cc36f806107ee0de436c413183261502016c02d0da904be23a853f091a14f409884a100de04bc1f982df0f6a02841bc83d5153910d6048842d12ad04c64a683190db904be0cb893909e6255c265895108ce110c4988117086a166c0ea81310b2604ba279c43f0672254426a894c894314fc246853d00b610d224cc7c30ba21f1a23ac93908d31b440e186d6889715dc3ee442d894a11a2214c0c10fcd10761118542882719d430981cf0795054e22684e702a507fe0b980b103fd10062578ad0879f02c405786ee86d30e941c343258a2617ea0ebc325079618a431589ed03ae1da21b0c4a30ed10c5e00f8ac883ff146c1b441fd8ec61ad439841d785b228ac5178361047a168a00ec5210039007e00f86db003e075c1118093021e07fc126882303fa211a0ffc10f16c2175c4f685f30eb107f61d1882683af075c00f876683af075c00f831683af068c00f86f504ca007c20081cf0f0e0f4431489ed145e1dfa05fc24d04961c6a00fc0bf010a)) (q (ReplayFast.packedGroup 6 0x1ec07d83a501c602e4086817b0bbe184c298874a82f704341268ae10e8501ee03d80fb0022038c376836915e101ee00880fb00f61be40a8c127085504e61d7846c824f0e94190828d023218ac1e583950726089208cc5f90c1e0b7207dc0fb009e2c9407180b90e9103ee02780110de9025615180948173093412b810d02f902561298b3e80f7018400883af009e038c5928325021a1bb403cc4e50df1013e03c804f075e01ec31489ed0be61d5203dc5b90ed501e603c804f00221ba439383b104ae16e407181af0e3501e609c824d009e038c0a8835f00f201ec351878880f718cc2f08a4f0c8101e606980e300f201ec04a85d680f70ec407185b900f502560bd83d080f30934314862d0c660aa42f0807900f72bc43a640798762095c4f880fb13da15241858b3301e6093408c807900f609dc32082a1074617341a38345017215fc2ac844b0522049c57880950a5614b40c2841882a301842e786290b06065209cc04f0022038c1d786ed15e2177c30985b90df1013e008804f0e3e0434374407d86fa0182027c1ad01c606ac3a2824f0ed2054400883c7092604e43b582790a82027c1d185050f6a0a7c13285d500c206cc586804f011e1ccc260817100fa12bc11c81871195013e027814302ca1d541078a1683671704309831b085506ae0d581ad8022038c08686ed021a1be428284a10ddd05460a881ad0ee21da43b5831f076216d452e41ad82a206ae00886f082a3004408686f90746038c37f86ed049a02641d783cb043e141431586330b7a17840ef823b02a105ee4f889ed0415039613081c102f603941c0417d87621a320bdc3ad03c504de10a81cb026d03e6125817c802300440bd81ab0a4a1de403081a70a421c9c3c0873b09661d7407c81ad06e2146c438854f0f2906b639381ad0e7506ae0bd81a700220ebc39387890e760b6c33b85e1036601840d5831f0f2a2d040dd876a836729340d6c76b031e1d720d5c2db0cea184c1e5839101f105ee0718033860e09ac04f807502f6092427e838d0065004600885250ef2018418781a7074606ac2598173096e152205dc4c9095e128c3a04011860e038c09c809f053e06b40308a4d0ef201dc01e803501760ebc399871f0ed205c425780110e1225f40b2862f146d02ee0d68061013e0a7c1e1807101760c1c0d383af0746038c0d983cb062606d42498a3714020df4504805a836b0df410041b3874618a431589ed0c1e2ccc286837706820d620d6c1b3060e069c1d181b5168206b40a68474835706ac33741ad875e0e8c0d641b5829a1cca0d9c307034e0ebc27241ad83360f2a0d5c60f16e9066e4458b74831f05c40df824b042207d418686ab0bb2140451d818f0a8105062828140833312643b5419595ce1d320c8c62b032a0f2a0bec21103310536131861c81f31d7407c847c8283085457a41078a0a08540e840ff8dbe042c37c40e3820e028c0358317010f07541158b0501c6014c04383a90012018407f80a702821b5c3aa8ac30ed50506087838f0dbd04b61ae8172820f041c05184a4823f145429a4107814601ac0ea822b0c9a1b32050c4a30281020629f848709b101ae051800c80b70bfc1ce8984803b17cc383400d801a007427f400d862e003404080a1146e1404083811f04b20754115850700d602cc0be805b00a604b41d184a10fb104b60a383c70b0a0e6c4fd8077014e14341c484090081047e25087a2820f2d0436b4081823e2624083812d0746088c4c482650762209412686411446066c0408854825b0ec44c4826505a6093438e4107820e1d5208fc0a1020e003408f83a3100228dc28084a10ff9047e1d7800d01420f34316855f146e14040a64107968200360068316818f0064096406b87ce0fa408f405380e20472006c3c7014201ac2aa8389018e24e40298107126200341568ac906be07b45518929006a0a144434107814207541158143154500361e380a100d6155449e8939018e014c1c48a8100e2005c0068035091e23b444382cf13462532029c3c707120ab403585551592075411588bd00e204740a18053126201041b6865705e22532063c3c700d615541188a73127901ae035801d00c101ae0ea822b018e19340ea822b04ce028403581ab036606da035c0a11502015c0ea822b04ce2a7c0838ab105fa26740f3806b090624ac43f804d129224fc4998685045e166a063c1d50456099c14081d504561934063414d895a1bba063c1d50456099c0c88541092e06d4213824902f6047408382f5035a06e40a6814705da0dbc06341ad878e06b41c4836d055a1114241800111d2188c49541918a722ac40ea8a9f045505360c881b9028e053209acb230269120e53f8716803b0d7c00e447787a212443ca40a1850e0282083c2fb156102860ea822b00c2007c043c26b0142021c0388106871f123436a422b84560a1e1af8ac8845701840518287003e08ac2238b4101260e1c08586e50d9e07040b882390db90e1e1d88387071e0e8c2548789094e0c7c300438784c2229c03e84c917050a1e051822b088e069c1438b41003d0a1e37c83a3046b1bdc1d7867b063e1bfa115c061034e13d411584470146024c143422b8456111c1c383a304690e1e060885a846b098423b422b888e069c27a8235101e0e8c405822b090508d627a80a30a1e08d41d186f8846b) (q (ReplayFast.packedGroup 6 0x19bc33a860f0c260f2c2308acd0209007e0e1848a8023131c060400d801a0f1c008846b168200740d9838280230ebc00f8011010a018403586d701ca01cc51b80870e3e14043a285130442093c14a865b0cba27b42de86450a8d01ae1b1801c80230014378876b160a0994008401f8e6601ac0d3807b00c2007c0d9407b8e6601ac0d387550d1205cc36b866f030e183c3b58b2516e901ae13180050ed62c14008c3a3003a024c0c684b900c10036006806b03460044564406b8022038c03586ed0dde001404c832a80d70044002842f00d6018404980c50126038c002810b0da606bc12786d501e6099c1d7807b119e05bc13e8249148e096c09140c581c60ebc06286ed0dd61b2c37786e90d6a084c0e5824f0b4e19bc23f85bd0d161502062c0e3075e0014079810b035e1b4c36886d5049e1a5a04cc50501fd01ee366800480d70044002835f01c601ac08586d30daa29bc09b406b8dda1b2c34486ee8023007404f818701460044133817707fe0922008c01d0126018459283af082605cc0fe400d800a0ebc0068b050dae039403980710e3e004403083c3010a01fc080873312fa01dc26382988023003436b80e5010e1d143448754801b1dc41d7801d00e6024c592876703ae0182002c00d04b20ebc00280e500e6004409380bf093a1d32006c00d0022001409380d3078e12043a2400d800a039400680730022049c376807b0e8a02fc1e287428023004400283110bbe184c1e8831300d603941d785db0abe08741258a23093e124c436815309e101ae00283af00220c442ef86130b72175c4f6879515ba1e22008c01100d601ee0a8800480d70044002800d0346034c564400d875e00342dc8476801b18a44f6800d07461e5437c85a50f11003631489ed0be61d8c0068b2a8023004400280e5003f28dc280832b0ea900463b887550ed6097c1d1836114a9003613d875a800b007c002800d003a06b40358005003a06b41b18073002218a45928396802327c44f68010803f01ec04c81ad00c21b7c36e801f03460e8c5a086cb04f61b9204cc0990dbe1b741d183430a2607e4184823d06010266002801d00d70d8c035407b80f606b436b86df0496087c1d1813880f707540a581bb0b0618a44f689f1000a00741b1801080d701ac0c386df00f61b2a035cb25163618a44f6806b003a15cc365406b800a099c0bb80c4802318640da400580d602641d7806b002200140d380fb0622177c30984ea81f70044399406b80d60d7c008835a818320cc251883080d700440d686d080230044035809981320012035c011000a069c1d7806b09fe03042dc8198818318a431989ed0bc20b6c18887688133034c0d381d509e501ae0ea819b0375004600280990022068c0304011813200440c386dd16820b6c2848b3a8023001404c8263018211ac008806a81830f1c048833b039e135c4a44099800a026427f80fa8133001404c80c101f5052e57386d681f7004436786d7059a1b72060c005034e07540c68501032902661d78005034e026404883af000a069c1e381b70676073c12581e9040e1e3a04cc1870dae06443724005800a1bac002809902961b2c06084ff0dd21bdc16681510de10306002814b0d9603ec3768263013203040a886e9163205c20a5c00504c60074060c4ff03f20e9403986f480d7039420e86da800b060c04c8b4100d6124c2a08501038e007413283b1000a0304223873b0da21ccc125849c800b02640c184930a822d040358501038e00743c4826507620e8c2dc88a70c5218cc4f885e102960014152874a838f13fc0cac19503771d34573876a830706cc0308265164a07e20b8c17104c62a6c11081f90cde07441c8818281330ebc0dd86ff0dd6163433a861301320f420ddc3870e820b9c22f41b78ee21d9c2428732836b299c3784195874606542c1409b813602920d9c01f012600720a5c14b0de106be00e86ce835b13fc00e400d801a1b4a0d5c77f0d3a1d620cdc3ab0b720e8c0cd4195911628520c8c24b03d1061e039801c810f021c006412d8a3604b20c2c22107c505ee1da81fe82a3034c2814141876a16b2093c0d3001903ee0ea822a81cb034c18b401d803a1c9c00e80fb0a0a0cac38e404f906e1c4200ec0e3003a1d3400886f9009e093c1d880f30e2223bc39d8171119e1d7203dc6790b05007602784b101c6013c00e8011024e039403d807c81cb0e8c3a98141088e03943a5414191de1c12093c3a30dce23bc11a86ea803b013c1d18011003a020c385883711de1df42448734803b013c00880e3024e007441b8b410e1900761d1814102a208041d883a3079618a431689ed0abe00741b28762803b114c1f1821503fa23bc00e41518ea60c9c1b2874282830e8c37f86e711de1bac1d78489038e020a03dc3a316ea173c306404f8282061403d804f10b2054407183af06fa0f34315860f0e8a1dac3b285050cbd05060a8807b009e2164008817b079a18a44f6806101c615cc0bd83cd0c5a157c03087f7100205043fc4185809e01ec3b34151809e01ec008876701c606140a8876a830b1dac3b383a500c205ec3a28b750c1e06420bec505042a11c20bdc3ab0762200a05cc2bf088101ee0be80b9021a01ec0c2817b04ae04340d7418580f603ea0bec07b009e1c8a0bdc5310e4903ee071871a817301ec00886e880f7) (ReplayFast.packedGroup 6 0x3d606882af056e2282072c551058d035e136809e81731e5405c8343003a1d8c0bd86e48173039405c86ff01ae19fc3b840d781721bfc03080d701c316cc03f40d781ca018405c86ff02960f0408080e10ec61b9405c86ff01ca0f04080806500ee14541e4874101ea09b43c78a690176211404683b9066e0b6c0528035007a1cb433880d70abe08c429a844d1521038607280b90dfe1d8c032851507921e5400089f715a60384126824b0e5a1d4c039811d0f0e11cc01a80bb1106250c496828d051e17da070c7630a2a03d4070414b86f603920a0c5011169038607083b90f1d03d610c876281c309640c940b981ca02e437280dd803a0dec03040b981ea09bc3b140ab8a0a0874084825704960ef4578820301ba17642ed81db01c2144405585bd0abe006c0f28185082e02e209ec1a1067103d63a980a30dca03d44c4876281eb1d4c07a8109027903d6072877116961dc407a81a5124503d607a85010cde19c430785810abe1e543b1851501ca1d4c05186e506f202b410d81550efa14cc15f80de81eb03942a8852114a20184289875301ea246c05180cc827b028c372413984aa026209bc51306790146289814100a228aa093c223140d0496057857300a20502091c9ed0b4a02fa087c00d021202f2086c06b020e031408780ed00f603bc477810c821f01ac08780c1020e031434980ee821f01ac0778107018a0124086c0bd01f60972083c1a3020d042e05e80ef0d1201aa083c061003a19fc1c14105801a086407740ff860a039a079c2bd01e500b60518005800a00b207dc0050c2d03e6002843a81e7001419740ef800a1d82076c0050e7d039e002832881cb00143cd40e3800a0cb2062c0050df90306002872a817f00143c640bd800a1b8a053c01d00c1027e051802e812b10844bb405b88c6119a027c01d00c214943bc402f803a01841bd802e809728bc33b85e1027900be0768095053a01f4581802f0a7a14fc3da812109d203bc027402f812a00bc2a084e70aa900be04a807d0f6a0484276829d0a1613e429c85011606012400e806101ce016c2928779000a210c017804a812b03bc076804900fa09d4114809f166a001440f407d803a01f2017c005014e1d4439586fd0ec203cc1de8095005e0772025c005100a012c42540a7800a2082027c04f000a26e44de889d057a1dea04fc0050482206a049c0050ede1cac0df873e810f00143bd404f800a210a024c025009203bc54f4049803a01841bd802508d601cc00e806106fa0cfc526808f0122001439f87850f361bf4354878c806705e40244025803a01841bd8005001a0094039801d00c202f41b187510dfa092c10f878d07760414280803314c604940ee8760806700143c683bb04ae1e142aa879b06760c640c484a3121e03dc5114025800a1d4439f876f0f2614143c682db0cde16f43558760803b028c00e8025009e024c012808700e60fec0198753017e1c6c0e28a0704321d0a043c093004a00cc1bf8086812700cc3a240878e921d1c3a68259051a0e9c214403380660074012804f813e099c2a88b4b0c5e09fa019c08701260074019804e81270edc043821f15c6024a043c0870049024e272875c810f00743aa821507922b8c3784025800a1d44012801d11de01ee002871480cf144c13288b480670d8c019401f8a7a14fc3da815f003d009600283b500cd007600e80a30e5e009403d867f0146007437687430d3a1d2a012c093003a01ec043825501461d0c01287530133070c0d44093814600743a2408780f6028c00e86ed0e8a03cc1db82610e9a15cc337860f010e1c6c155874a810f01cc22d87490ea605841d381bd038610a417284c480f70074051806a80f300143c9406b800a1d4202ec525146100961e0854d08b6005429e864f0a7d007e27d805c803b001400e801f0e7e19fc39d89c70e65007e00e8025003e0fec22d852507dd007e03c807300d6007c012407980d60d7c290851301220ed405d886f00f2080c3c04079876a095403c80f903861e540e4878e80f30b8c3ae401f803a19fc00f406b803a009433f8755020e1daa012c005003a0ed4012806780ce1dba012c00504c60ed43c9878d095e144c282854b0cde19c4339860f147216bc50a8141074e029c3c28b1100e62d0403b872b004a1e6a027c3b500f1007e4be848a803b007c00e86eb076e013a00fc06b003e00740ea854d08b614f429f815f0846142c27d83a9091613940fb406b800a007437e83b700cf00142728792803f007400f83b5009f139439d401f803a0ed403c801f076e13943ca401d803a01ac5a0804f0dd60ed407987370e721cec39882d9074e10d2027c8370dce03cc2a7853d03d614fc033824904a220dc5a083b50356013c0e4870e80d7007403d806b000a021c3fa883f02fa20ba043c00500e61bf40798005076a1e4c3cd872b0b1a093c0e085050cde0fb40c581d080d70074035807b8aa22d2c04f862f050501ae00287930e7e01ac3c2401d803a01ec1fd800c80f701cc4be808f0de2024439987690176234a035c3a7029900763b586f1062a1d9a006c76f000b0074002800d021e0434365806b00c201ec04286d080f70014006810f003a09b403580610366021c36986d50422024c0fd86ce80d70a1c00ec00d003a024c0308619003a024c006826d00e62c9403083ab078e)))) (q (q (ReplayFast.packedGroup 6 0x94039803700e20cc417c83d9020e04ac381805280df0094038812b11b228c41fe808c809f26a44cf89a70bc62232012c10700de0094027406f801a01bc02e80750b66033a02bc1d900e900de01b8057146101be0068073020e0094002870700de04a4386825101ce018403f8a3100ee1c3c0c4845b0171039e56587108033006402340d181a224fa06cc0d91151038e1ec800c81b303bc4e240d3935a03bc44840d181de21fa061c0f510f9008e01180c3020203f444c4023936a225c01189ba8187225406989b6811f0ef4032c2190ae90156077889c80a726bc0778892809b014c006404588d202e2019c0d9006500ee19a800c8063134c0614021804221f40768880804303ec0778940802f005c022800c802f005c0108969009a00c4267896b006b2c740214031809a00844b4803101f22302018c03112ba005c444804d004225a40138043163a25ac2038439022225b2018c065002e008409d8169111225a421980e701c600341bf8043163a25ac20381230c7a12fc4c681970462023c046803b16a9005e07380e3001a0de41bf802112d20b2c02a8965006a102c2188017024618f402b8065097e05644ae8031033d005e071800d06f2015401a804d004225a406884cf12e625ac1eb806100ca005c222897106ce23c404e83a105ea01b2073c0e301ce00341bc805506fe015c010896901c6039c1658965081600341bc8963009a059c296852f12e225bc1b98a8d11e20fd44b640e792c6038c006837f004205b44448205123900c6018800b11e1038e010896901c603b44b240e381c6039c44480f112c600844b48ac70a5e25ba073c02101f625a2071c0e3008a0e22071c02112d203cc02640218042222416a80e3008a008444480e712f6258c07484ed05060412074c021111203a4073c02111120b54071c04d01be2a0c4b240218042013416780ef058a2592022c3d912e5008601380f50592259400d8021001a0dfc07183dd087a25740ad8963029204642f6856d01ce01120a4c2e1000a039e06d891c81c703d4010845901c60b244b2801b004e011c24a85670aca25b451e8a751336039c08c8141863202e2073c40f148a25aa014c60901cd008648e80f5001a0dfc07182c912ca050406a80db11e2258c04b852300162574460862f087a008417082e912d60fdc560806f07e6257c29e83d70051050600d80f5004e011400285670ad20b8451e860b0232039c202830305d5038e07a82c912ca130c06180e312d610dc34f40e3898603d4061896b09b625b418180e30c12266a031c0630292010a09fc00d077e018400e86d70ed600341df80610a260f0437883a9015e055c5094047855a011a091c2ad08a9039e15680e681c70ab40714119855a0a4a086c2ad054d008e15f802282170c740114101857a008a07ec2bb004503ee15c802281eb0adc01140f3856a008a077c2b3004503b6158802281bf0abc01140d38582008a068c4cd0201003e004800e80430adc010404b84b2012a062c17703e1030e00d80f2812b110c04a4029893600a2060c073000902fe198800c816f0e9c08c4053800a014c17d860680a7001402986d500c2146c08380cd0a421b2c05b890d02e619d42c580fd060a1b7203dc023002608cc02f807a817b114c01140ad8646008a055c3c10019024e25a845710a10216199800c80f703d415782b7112901e6061813e80d7163c0f9404385ae0344011402f851a008a006c0ef005e024c02180a3098602f40068217029a097c28a8555028214f2021c0ef04be024c01781070146031405e80fb015a086c491866f0ce228ec2c085c50abe082411b84ad0a6a037c280807b089a010c2a0864d041a11fc076879d018100be0498079021a0034035802f017a08741258259015609cc0e180ed010a042c03040ab821a02fc006407980d60434006802f017a087412580c516ba19042eb8123021a003403c806b005e02f405580c4817f175c4f680be810f0ed44614067876e019a041c25f02a1014e1df802b8aa206841ef4023810e008c2a8802b0ec9008e01580230106041c3b2402380561d9429e828302fe1d5c50080228057014c043802b049a02e422d87208057034c015815281a7021c1fd80530ef900ae12c802b010e0f243ab80d315c214542eb800113da15140a783fb0511053e1e4814f0782149403a8a3100d20dd204cc51300c1014e04c80730e4200ac0294099810e1d5c12c802b02a60f2451a8099097a20d20a9c6f30eae00ac1368989013e0012015c083010e0f24136802b013e0e12015c083010e00ac0708a30805701dc0a987350eea00ac390415384b21d5c04180870e6a026422d877c82a3086c28a84ad116a19741c58aba829f116c144410f8b560182029c51d0ee900960518024801f014c00740d38a42138400040bf95ba02fa049c0930172034c05e842d0219034e049809f0179024e05c80d3021e031400680ef04a6085c0a6809301f622d430a85010cee06342f0819d0181024e00680930a0203bc129821701f622d40a6c3b9017d024e29e8541031a28dc26e8af90125043e05c854f01a6258406240d3821e034c163810c821f0534069c0ef01a6043c4c4414d8a9e02e20a5c0af01621fea080c14f12d1026e04d83a081ff13dc2d240f5936a0acc44b402180420c1445f82b701fd034607a82b501a1) (q (ReplayFast.packedGroup 6 0x245a01ac313019203cc3e989108067018c03582cb11da00cc02986df0dba018402880b880670b2448882c3121e21ec06d890500660a5c01a890f122a133c23c88fb03da044a019caa503a623ec2128479099e2452004c039020e01ac00480e304ea027c0618043009e03840698033008a033a019c0bb01aa00cc06c4039827a005201bc3cf00c100ce06f88a280470b840114025817e017a010c0991365007e20680c6801f274407189de801b016c003806b001a01dc0298384801b016c003801500d6003407480cd0a4204dc030814b1235003600682590446016c003807700c2021c280853c801b016c00380150ffe01dc030812510b5002e19c8007803e01ac00380ab010a002c5b38103001a2114122841b007a0294003800f00d600ec004835709d22a4200fc06b0076001c04b8385080601c2004c65916a6025a003c01f15be001c00f802114b201a408e8008804301ac01d838500f6038c01c8037003e02141d0809b06d614fc04084e9012600940104007806e007c01f8007010a00cc1cf88db05be16241f8807b01c600ec03580cb09dd00ce003807b010a00ec03583a101360e141b6834b00ea01040998147016600ca01fc00700f600e401b806b010a00ec045803f09c601b4010809b0a4a2a44012403f80f6038c01c8037003e021401d806b007e0e8404d838506d60d2c29281330066024c1188a7300a900fe003807b010a00ec16f83f107f20e7c50f806b0a3e29b201cc08500760a6a01bc03709be01ac01d805f003e021454b80c506ae002201bc01f00d600ec5a981b90072016200fc06b010a00141898017016a007c02b81090e6600fc3b4401f8dd6021437b806b000a007c37882db0cee1784111830d00dd007e37b806b000a012401b82830dda083c37781cb08020184041801e816b021400b806b000a00ec05a86eb0dee03443788049006e0a0c376820f095e1bbc0e5840100c2020c0f083a105361be4347802f1285034605a86f70dd60b34037c06f0dd102d6042801700760c4c02d81b1013a00bc39d80b50f11030e06180d081d3012403b40e781ce01ac002802d00c601843c48acb0eb5039e0a080168183030436e40e582ba2d4c0dc40dd921e03f448840d381a6241c077887681a703d4069408b807a022a069c0df10e9033e06780d28187037c06140cf81be03d444740cb8242001c1d0808505be11ec52c83e908ca0d5c1fe40c99212037c48740c1821602e202ec01701720c643b4400d80ba0032029c053001900ae015800c815b0fec00640a987be0032051c1cd0019027e1e4800c813b0bdc0064015802a003204bca310019020e1df800c80ff0f5c006407b87aa0032031c3790019016e2a6800c8093154c006402987b6003200cca11151e0062011c303086e00a2009c43f09560f4c25d4009801a016c024807f0466073400480630196008c516801308920124039807b0009018e02483fc801301241fe841b00b6008c004834d012e28b400683bf08920dda02dc06f001a008c0a2814300fe01240e680a9045a018c02d841b069a02741a7852700f5016e00681cd00fe018c0248023045a05140a180830a420fac1bc8b0300b2048402183d900b5020e024822d01520324006807b077e0dda03dc08300c1018e02480c080b702a403140238046016c006804906f20ff402c405b801a012403f822d015201cc00281cd00b5008e006804900fe08b40548073000a0734011805b80c20334290808280470034024807f045a02a4039845b077e0de408a847300b601ec23383d90046078446c80eb06ed016e0068379009201fc116845b02d6059402d87b50261020e28983cf1205008e006808307b20a6c01140838f6a14f2016c02d002d01fe0ba800c805300a4086407194b20db2016c0ad0171005e0388749002e00dc3b3401780e21d240518005005a005c37a89890eb100b60388749002e1bd4084802c80e3005c37a806b000a09bc3ac4017802e041c3b340178eb2005c3a4800d00e20f2439b4017805a00343c0875907921cdc0418139002d01c60068139031e02e422d872280cf01c403380710e3e01fc00680cf0212027c37440cf819e1ba44c4871c819f01c438f807f001a027e2a680b907921c6409c871c80ff01c438f809f0d9e0074030807f001a0de4111800d0c6e068429e8ac50e4e1c8c017817f137101fe29e853f084601c4006809f003a01841df850b119213ec03b82ef03b20b7a03bc637001901c6038890b001901c638e851504d21ba41de8251006e1c6c0388246803b003403b871f003a1c6c3938343011a01fc38e826704d21c6437485190e0228e411386710c8e281405c408d8aa2003203fc01d0e3623d438e817b0d9d01de38e826d013e1b3c565872680cf027c367401d80ce00743674067844201c4006867f00ce1ba2038c00d0a022d2a02bc06f001a0ccc035803700ad01be22d800c80d70374006403f84ca00fa031c9bf01da26e201fc2d9007d015602a89b88093028c024405386fe0fec002404f853a18d201bc0e5001900960518005004a04243844025801e1b9a00bc5010172153429e400f801a041c04f802500e60f041708107006e01c4094812b048601bc0078053002a08c400b806b07c20bcc2c7837906a213ec59840178e06090c03180430cc204d453980170a7226ac208804e80a7) (ReplayFast.packedGroup 5 0x88c00b802d005e02dc32e80190ddd006e1a1817b0ddd005600980050212043c0038013000a042400b847300c600b4017809d127d003e00a80670146002404c8521000e004c07380bb0122003a00ac0070026001411180b9038a0934503800900c1004e00380150172004c0398067038a002404f80bb012214840104009800e0022009c0070036004c05c80bd002a01ac00e80c10dba0284039812e803b001c00d80b9002a0034084807300ce14743ad401b800e02e400a806b0d961bdc111804b00e6019a009c06300c201ac00a8073003a001c12680b9038a006c36580130da9006e003824d017207140934015802a041c00d4019800e006405c401b80d6001c3aa801f01721da450186710abe001c3aa801b0171007e03e80630dae0184565876a803701e400cc0bd023d0056000806b002a00ac3784015800e000405c802b0dae1d543b58acb002a018403180bc802b086c2b0401384be023a008c25f00c900360848988800f0004003805b0051000600080830156000a000c083014e000400680ad00090036008800d0106018405580af019a148403c851312050006008808300c20054041852100c2144c00080110106018405c801301ee1b7402886de802b2abc0088083015602e400986dd14de03fa009c109027d00460418061015604fc36582590446021c280807f0a79003603f817f0459000e00180370019000e03580cd011a000a004c06300110036035804c8007004c488800d121e000c05f801110f603bc1628908802301ac009891100060034487802502c6241405f88ff000e19544768283122e09c40728010802700344878003017e03b417c890880070034487801500d601ec168800511da21ec06d8905000623ec0f681d901360b7c2c488c90a75000e03580150066242400181d9002627640c0807480270034487801505a221ec01380331212006c20a859680070054006890f05a221ec009891100c60184035800511da036c4828033121221a40ea81ef003e24642c885970a5229d42f58003132a284416c83b306a6284c1aa85b6802b0034005890e802700344878007059e0ce2006c00d1212004c00a841f01ea29f443d4015802603cc4884013801a00cc484400d86260a2c00a800d05c200d416a887b003600c422e802700460064023891711f6159404a84bf11fa045c0cb8012806300d447f801505aa21ec01889150072005401a82d5004621ea01ac28b06260322011c02700460036006801505aa00d40064015802a244426a88fe802b0c4c06e8911051600ec00a8ad8807703e445b4039959e245a006c28b0626005c174891501ce003402184db0606))) (q (ReplayFast.packedGroup 2 0x2b2c3aa40098012003c3ae4009801e0044030801301ae001400680090df10046003801301ae001400880b8801f035c00740118162094c111817b15de155c1da8089025a0e641a4823f046e046c2278451002219cc0e184cb09a2045c23783e4801f003c0098005002a006400d80608033018c0038013000a) (q (ReplayFast.packedGroup 1 0x1400580a8800b001c00980090ed61da405c84a300ba00140308063000e004c00b80b9001602f4017829b138619544e240058012004c03580050ed6) (ReplayFast.packedGroup 0 0x40318005020e000a000c0010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20040 : (runProg 6 (evenMask 217) (s20040,get4 s20040 0) p20040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s20040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5261 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1376,(R u113 Z2519 113),Z3680⟩,⟨⟨(R Z323 u8 8),(R Z6787 u80 80),(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),Z2750,(R (R (R Z3986 u8 8) u20 20) u72 72)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7349,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u35 Z1978 35),Z2946,(R (R (R Z4784 u8 8) u20 20) u72 72)⟩,⟨⟨Z1095,Z7528,Z1095,Z1095⟩,(R (R u108 (R Z2289 u106 106) 108) u124 124),Z3434,(R (R (R Z4869 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5438,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u60 Z1429 60),(R u113 Z2552 113),Z3738⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z6842,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,(R (R Z1763 u66 66) u106 106),(R u63 Z2789 63),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7403 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2041,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z1160,(R Z7611 u64 64),Z1160,Z1160⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3506,Z4923⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z5587 u91 91),(R Z139 u99 99),(R Z139 u99 99)⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2603 113),Z3795⟩,⟨⟨Z545,(R Z7083 u88 88),Z545,Z545⟩,Z1837,(R (R Z2839 u103 103) u127 127),(R Z4492 u91 91)⟩,⟨⟨Z962,(R Z7447 u80 80),Z962,Z962⟩,Z2083,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z1205,Z7725,Z1205,Z1205⟩,(R u109 Z2412 109),Z3569,(R Z4967 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5789 u103 103) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u29 Z1567 29),(R Z2676 u124 124),Z3861⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z7163,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1924,Z2871,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1031,Z7495,Z1031,Z1031⟩,(R u35 Z2203 35),Z3335,(R (R (R Z4844 u8 8) u72 72) u91 91)⟩,⟨(R Z1331 u10 10),(R u49 Z2494 49),Z3619,(R Z5021 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5278 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1383,(R u49 Z2524 49),Z3689⟩,⟨⟨(R Z347 u72 72),(R Z6794 u88 88),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u113 (R u65 Z1705 65) 113),Z2764,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z783,(R Z7361 u64 64),Z783,Z783⟩,(R u35 Z1989 35),(R u126 Z2990 126),(R (R (R Z4788 u8 8) u20 20) u72 72)⟩,⟨⟨Z1108,Z7542,Z1108,Z1108⟩,(R (R u108 (R Z2294 u106 106) 108) u124 124),Z3464,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5523 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1451,(R u113 Z2556 113),Z3758⟩,⟨⟨Z513,Z6859,Z513,Z513⟩,(R u35 (R Z1789 u33 33) 35),(R u63 Z2801 63),Z4204⟩,⟨⟨(R Z905 u20 20),(R (R Z7410 u64 64) u80 80),(R Z905 u20 20),(R Z905 u20 20)⟩,(R Z2052 u8 8),(R u60 Z3054 60),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z1172,(R Z7635 u88 88),Z1172,Z1172⟩,Z2382,Z3531,(R Z4930 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5613,(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R u113 Z2616 113),Z3811⟩,⟨⟨(R Z559 u91 91),Z7089,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u108 Z1858 108),Z2846,(R Z4636 u103 103)⟩,⟨⟨(R Z983 u91 91),(R Z7464 u80 80),(R Z983 u91 91),(R Z983 u91 91)⟩,(R u45 Z2095 45),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R Z7758 u64 64),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,Z2450,Z3586,(R Z4972 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z6289 u64 64),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u93 Z1582 93),(R Z2680 u124 124),Z3875⟩,⟨⟨(R u108 Z600 108),(R Z7299 u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1936,Z2878,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z1038 u88 88),(R Z7506 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2212 u44 44),Z3353,(R (R (R Z4851 u8 8) u72 72) u103 103)⟩,⟨Z1342,(R u113 Z2507 113),Z3635,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5341 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1414,(R u49 Z2529 49),Z3710⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z6821 u88 88),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1732,Z2773,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z7387 u64 64),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,Z2001,(R u63 (R u60 Z3004 60) 63),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106)⟩,⟨⟨(R u70 Z1131 70),Z7552,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u45 Z2301 45),Z3488,(R (R (R Z4883 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z5534 u103 103),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,(R (R Z1464 u91 91) u124 124),(R u49 (R u35 Z2578 35) 49),Z3763⟩,⟨⟨Z522,Z7054,Z522,Z522⟩,(R u35 Z1821 35),Z2810,(R Z4228 u106 106)⟩,⟨⟨Z920,(R (R Z7422 u64 64) u80 80),Z920,Z920⟩,Z2067,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4814 u8 8) u72 72) u91 91)⟩,⟨⟨Z1192,(R Z7680 u88 88),Z1192,Z1192⟩,(R u45 Z2386 45),Z3542,(R Z4941 u20 20)⟩⟩,⟨⟨⟨Z176,(R Z5668 u91 91),Z176,Z176⟩,Z1553,(R u60 Z2639 60),Z3825⟩,⟨⟨(R Z563 u91 91),Z7105,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u108 Z1862 108),Z2853,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R Z988 u91 91),(R (R Z7478 u64 64) u80 80),(R Z988 u91 91),(R Z988 u91 91)⟩,(R Z2133 u106 106),(R u126 Z3306 126),(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),Z7813,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2460 u44 44) u64 64),Z3595,(R Z4991 u91 91)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R Z6709 u64 64),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,Z1623,(R u113 Z2708 113),Z3883⟩,⟨⟨(R u108 Z611 108),(R Z7308 u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u70 Z1954 70),(R Z2889 u88 88),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),(R Z7510 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z2222 108),Z3366,(R (R Z4855 u8 8) u72 72)⟩,⟨(R u74 Z1353 74),(R u113 Z2511 113),Z3644,Z5226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5355 u20 20) u91 91) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u60 Z1420 60),Z2548,Z3722⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z6833,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1759 u106 106),(R u126 Z2778 126),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7396 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2033,Z3015,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1149,(R Z7556 u64 64),Z1149,Z1149⟩,(R u45 Z2306 45),Z3498,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5547,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1470 29),(R u49 (R u35 Z2589 35) 49),Z3774⟩,⟨⟨Z536,(R Z7068 u80 80),Z536,Z536⟩,(R u35 Z1828 35),(R Z2835 u127 127),(R Z4440 u103 103)⟩,⟨⟨(R Z934 u66 66),(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z934 u66 66),(R Z934 u66 66)⟩,(R (R Z2079 u72 72) u103 103),(R u126 Z3195 126),(R (R (R Z4818 u8 8) u72 72) u103 103)⟩,⟨⟨(R Z1197 u88 88),(R Z7696 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u63 (R u45 Z2396 45) 63),Z3555,Z4955⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R Z5718 u106 106),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u63 (R u29 Z1557 29) 63),Z2664,Z3854⟩,⟨⟨Z573,Z7146,Z573,Z573⟩,(R u45 Z1873 45),(R Z2865 u64 64),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z1023,(R Z7486 u80 80),Z1023,Z1023⟩,(R (R Z2159 u10 10) u44 44),Z3319,(R (R (R Z4840 u8 8) u72 72) u91 91)⟩,⟨⟨Z1316,Z7844,Z1316,Z1316⟩,(R u108 Z2478 108),Z3615,(R (R Z4995 u91 91) u106 106)⟩⟩,⟨⟨⟨Z315,Z6775,Z315,Z315⟩,(R Z1631 u64 64),(R u113 Z2720 113),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z747,Z7318,Z747,Z747⟩,(R u70 Z1963 70),(R u113 Z2921 113),(R (R (R Z4777 u8 8) u72 72) u106 106)⟩,⟨⟨(R u93 Z1077 93),Z7516,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u108 Z2273 108),Z3386,(R (R Z4862 u8 8) u72 72)⟩,⟨Z1369,(R u113 Z2515 113),Z3672,(R Z5247 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5262,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1377,(R u113 Z2521 113),Z3682⟩,⟨⟨(R Z325 u8 8),(R Z6789 u80 80),(R Z325 u8 8),(R Z325 u8 8)⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z2755 u62 62),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z7351,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u35 Z1983 35),Z2956,(R (R (R Z4785 u8 8) u20 20) u72 72)⟩,⟨⟨Z1096,Z7529,Z1096,Z1096⟩,(R (R u108 (R Z2291 u106 106) 108) u124 124),Z3437,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5445 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u60 Z1432 60),(R u113 Z2553 113),Z3739⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z6844,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,(R u35 Z1770 35),(R u63 Z2795 63),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7405 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2042,(R (R Z3049 u91 91) u124 124),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1165,Z7625,Z1165,Z1165⟩,(R u45 Z2330 45),Z3524,(R Z4925 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5593 u91 91),Z141,Z141⟩,(R u93 Z1489 93),(R u113 Z2605 113),Z3799⟩,⟨⟨Z547,Z7084,Z547,Z547⟩,(R u108 Z1855 108),Z2840,(R Z4500 u91 91)⟩,⟨⟨Z968,(R Z7449 u80 80),Z968,Z968⟩,(R u45 Z2084 45),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4826 u8 8) u72 72) u91 91)⟩,⟨⟨Z1210,Z7742,Z1210,Z1210⟩,(R u109 Z2421 109),Z3570,Z4968⟩⟩,⟨⟨⟨(R Z218 u6 6),(R Z5792 u103 103),(R Z218 u6 6),(R Z218 u6 6)⟩,(R u63 (R u29 Z1568 29) 63),Z2677,Z3864⟩,⟨⟨(R u74 Z593 74),Z7165,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1925,Z2872,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z1035,(R Z7501 u88 88),Z1035,Z1035⟩,(R u35 Z2204 35),Z3339,(R (R (R Z4845 u8 8) u72 72) u91 91)⟩,⟨(R Z1332 u10 10),(R u49 Z2495 49),Z3620,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5286 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1384,(R u49 Z2525 49),Z3691⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6798,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1712,(R u126 Z2768 126),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z784,Z7373,Z784,Z784⟩,Z1993,(R (R Z2996 u106 106) u124 124),(R (R (R Z4789 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z1116 u6 6),Z7543,(R Z1116 u6 6),(R Z1116 u6 6)⟩,(R u45 Z2297 45),Z3465,(R (R (R Z4877 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5525 u91 91) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1456,(R u113 Z2557 113),Z3759⟩,⟨⟨Z517,(R Z6862 u64 64),Z517,Z517⟩,(R u35 (R Z1791 u33 33) 35),Z2803,(R Z4208 u91 91)⟩,⟨⟨(R Z906 u20 20),(R Z7415 u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z2053 u8 8),(R u60 Z3056 60),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z1186,(R Z7638 u88 88),Z1186,Z1186⟩,(R u45 Z2383 45),Z3536,Z4933⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z5658 u91 91),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R u29 Z1501 29),(R Z2626 u99 99),Z3813⟩,⟨⟨Z560,Z7091,Z560,Z560⟩,(R u108 Z1859 108),Z2847,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R Z984 u91 91),(R Z7466 u80 80),(R Z984 u91 91),(R Z984 u91 91)⟩,(R u109 Z2121 109),(R u63 (R Z3237 u61 61) 63),(R (R (R Z4830 u8 8) u72 72) u103 103)⟩,⟨⟨(R u29 Z1255 29),Z7761,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2456 u44 44) u64 64),Z3589,Z4975⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6341 u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1593 93),Z2681,Z3880⟩,⟨⟨(R u108 Z601 108),(R Z7305 u80 80),(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z1946 u6 6),Z2880,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R Z1040 u88 88),(R Z7507 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u108 Z2218 108),Z3357,(R (R (R Z4852 u8 8) u72 72) u106 106)⟩,⟨(R u74 Z1343 74),(R u113 Z2508 113),Z3639,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5342 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1416,(R u49 Z2530 49),Z3713⟩,⟨⟨(R Z352 u103 103),(R (R Z6828 u64 64) u88 88),(R Z352 u103 103),(R Z352 u103 103)⟩,(R Z1735 u33 33),(R u126 Z2774 126),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z7390,(R Z802 u8 8),(R Z802 u8 8)⟩,Z2030,(R u63 (R u60 Z3005 60) 63),(R (R (R Z4793 u8 8) u20 20) u72 72)⟩,⟨⟨(R u70 Z1140 70),Z7553,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u45 Z2302 45),Z3489,(R (R (R Z4884 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z5538,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R Z1465 u124 124),(R u49 Z2579 49),Z3764⟩,⟨⟨Z528,Z7064,Z528,Z528⟩,(R u35 Z1822 35),Z2817,Z4232⟩,⟨⟨Z927,(R (R Z7426 u80 80) u88 88),Z927,Z927⟩,Z2070,(R u60 (R Z3076 u44 44) 60),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1193,(R Z7683 u88 88),Z1193,Z1193⟩,(R u45 Z2393 45),Z3545,(R (R Z4944 u20 20) u103 103)⟩⟩,⟨⟨⟨Z177,(R (R Z5672 u91 91) u103 103),Z177,Z177⟩,(R u29 Z1554 29),(R u60 Z2645 60),Z3826⟩,⟨⟨Z565,(R Z7110 u88 88),Z565,Z565⟩,Z1863,Z2856,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1017,(R Z7481 u80 80),Z1017,Z1017⟩,Z2144,Z3310,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R Z1304 u91 91),(R Z7817 u64 64),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R (R Z2461 u44 44) u64 64),Z3596,(R Z4992 u91 91)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z6746,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,(R Z1628 u64 64),(R u113 Z2713 113),Z3884⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7312,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u70 Z1957 70),(R Z2891 u88 88),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u29 Z1056 29),(R (R Z7511 u64 64) u88 88),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u108 Z2225 108),Z3368,(R (R Z4859 u8 8) u72 72)⟩,⟨(R Z1355 u94 94),(R u113 Z2512 113),Z3645,(R Z5227 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5368 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u60 Z1423 60),(R u113 Z2549 113),Z3733⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6835,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R Z1760 u66 66) u106 106),(R u126 Z2780 126),(R (R (R Z4022 u8 8) u72 72) u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7397 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2035,(R u63 Z3018 63),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z1154,Z7559,Z1154,Z1154⟩,(R (R u45 Z2312 45) u61 61),Z3500,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5551 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1473 29),(R u49 Z2590 49),Z3778⟩,⟨⟨Z539,(R Z7080 u80 80),Z539,Z539⟩,Z1830,(R Z2836 u103 103),(R Z4476 u91 91)⟩,⟨⟨Z936,(R Z7442 u80 80),Z936,Z936⟩,(R (R Z2080 u72 72) u103 103),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z4819 u8 8) u72 72) u106 106)⟩,⟨⟨(R Z1198 u88 88),Z7706,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2397 45),Z3563,Z4957⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z5725 u103 103) u106 106),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u29 Z1564 29),Z2667,Z3858⟩,⟨⟨Z582,Z7147,Z582,Z582⟩,(R u45 Z1886 45),Z2867,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z1024,(R (R Z7488 u64 64) u80 80),Z1024,Z1024⟩,(R (R Z2160 u10 10) u44 44),Z3320,(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103)⟩,⟨⟨Z1322,Z7846,Z1322,Z1322⟩,(R (R Z2485 u80 80) u110 110),Z3616,(R Z4996 u91 91)⟩⟩,⟨⟨⟨Z318,(R Z6778 u64 64),Z318,Z318⟩,(R Z1632 u64 64),(R u113 Z2726 113),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z748,(R Z7319 u64 64),Z748,Z748⟩,(R u70 Z1966 70),(R u113 Z2927 113),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),Z7523,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u108 Z2275 108),Z3388,(R (R Z4863 u8 8) u72 72)⟩,⟨Z1370,(R u113 Z2516 113),Z3674,(R (R Z5250 u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5263,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,Z1380,Z2522,Z3684⟩,⟨⟨Z340,(R Z6791 u80 80),Z340,Z340⟩,(R u113 (R u65 Z1695 65) 113),Z2757,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z7352 u64 64),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u35 Z1984 35),(R u60 Z2962 60),(R (R (R Z4786 u8 8) u20 20) u72 72)⟩,⟨⟨Z1099,Z7540,Z1099,Z1099⟩,(R (R u108 (R Z2292 u106 106) 108) u124 124),Z3460,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5447 u91 91) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1434 u20 20),(R u113 Z2554 113),Z3741⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z6847 u64 64),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,(R u35 (R Z1786 u33 33) 35),(R u63 Z2796 63),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z883,(R Z7408 u80 80),Z883,Z883⟩,Z2044,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z4805 u8 8) u72 72) u103 103)⟩,⟨⟨Z1167,Z7628,Z1167,Z1167⟩,(R u45 Z2331 45),Z3527,Z4928⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5603,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u93 Z1490 93),(R u113 Z2612 113),Z3800⟩,⟨⟨Z551,Z7085,Z551,Z551⟩,Z1856,Z2841,(R Z4560 u103 103)⟩,⟨⟨Z969,(R Z7451 u80 80),Z969,Z969⟩,(R u45 Z2089 45),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1216,Z7744,Z1216,Z1216⟩,(R (R Z2433 u103 103) u127 127),Z3575,Z4970⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5798 u106 106),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R u63 (R u29 Z1569 29) 63),(R Z2678 u124 124),Z3866⟩,⟨⟨(R u74 Z594 74),Z7168,(R u74 Z594 74),(R u74 Z594 74)⟩,Z1930,Z2874,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R Z1036 u88 88),(R Z7502 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u35 Z2207 35),Z3351,(R (R Z4849 u8 8) u72 72)⟩,⟨(R Z1333 u10 10),(R u49 (R Z2505 u33 33) 49),Z3632,(R Z5030 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5288 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1385,(R u49 Z2526 49),Z3707⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6818 u88 88),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1723,(R u126 Z2769 126),(R (R (R Z4002 u8 8) u72 72) u91 91)⟩,⟨⟨Z787,Z7375,Z787,Z787⟩,(R u35 Z1994 35),Z2999,(R (R (R Z4790 u8 8) u20 20) u72 72)⟩,⟨⟨Z1117,Z7544,Z1117,Z1117⟩,(R u45 Z2298 45),Z3471,(R (R (R Z4878 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z5526 u91 91),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,(R (R Z1462 u91 91) u124 124),(R u113 Z2558 113),Z3760⟩,⟨⟨Z518,(R Z6873 u64 64),Z518,Z518⟩,Z1818,(R u63 Z2804 63),Z4216⟩,⟨⟨(R Z907 u20 20),(R Z7419 u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R Z2055 u8 8),(R u60 Z3061 60),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z1187,(R Z7644 u88 88),Z1187,Z1187⟩,(R u45 Z2384 45),Z3538,(R Z4938 u20 20)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z5666 u91 91),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,(R u29 Z1502 29),Z2628,Z3821⟩,⟨⟨(R Z561 u91 91),Z7092,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1860,Z2850,(R (R (R Z4735 u8 8) u20 20) u72 72)⟩,⟨⟨Z985,(R (R Z7467 u64 64) u80 80),Z985,Z985⟩,(R u109 Z2122 109),(R u126 Z3304 126),(R (R (R Z4831 u8 8) u72 72) u106 106)⟩,⟨⟨Z1278,(R Z7807 u64 64),Z1278,Z1278⟩,(R (R Z2458 u44 44) u64 64),Z3591,(R Z4979 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6681,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1606,(R u49 Z2682 49),Z3881⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z7306 u64 64) u80 80),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R Z1948 u6 6),Z2883,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R Z1041 u88 88),(R Z7508 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u108 Z2219 108),Z3359,(R (R Z4853 u8 8) u72 72)⟩,⟨(R u74 Z1347 74),(R u113 Z2509 113),Z3641,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5347 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u60 Z1417 60),(R u49 Z2531 49),Z3715⟩,⟨⟨(R u1 Z420 1),Z6829,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1736 u33 33),(R u126 Z2775 126),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7391 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2031,(R u63 (R u60 Z3006 60) 63),(R (R (R Z4794 u8 8) u20 20) u72 72)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z7554,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u45 Z2303 45),Z3491,(R (R (R Z4885 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5543 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1468 29),(R u49 Z2586 49),Z3767⟩,⟨⟨Z529,Z7066,Z529,Z529⟩,(R u35 Z1824 35),Z2820,(R Z4392 u103 103)⟩,⟨⟨(R Z932 u66 66),(R (R Z7430 u80 80) u88 88),(R Z932 u66 66),(R Z932 u66 66)⟩,Z2073,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R Z1195 u88 88),Z7689,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3547,(R Z4948 u20 20)⟩⟩,⟨⟨⟨Z187,(R (R (R Z5680 u91 91) u103 103) u106 106),Z187,Z187⟩,(R u29 Z1555 29),(R Z2651 u20 20),Z3830⟩,⟨⟨Z570,(R Z7114 u88 88),Z570,Z570⟩,(R u108 Z1864 108),Z2859,(R (R (R Z4739 u8 8) u72 72) u91 91)⟩,⟨⟨Z1018,(R Z7484 u80 80),Z1018,Z1018⟩,Z2153,(R (R Z3315 u124 124) u127 127),(R (R (R Z4838 u8 8) u72 72) u91 91)⟩,⟨⟨Z1307,Z7835,Z1307,Z1307⟩,(R u108 Z2466 108),Z3613,(R Z4993 u91 91)⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u72 72),Z6769,(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R u70 (R Z296 u66 66) 70) u72 72)⟩,(R Z1629 u64 64),(R u113 Z2714 113),Z3885⟩,⟨⟨Z724,Z7314,Z724,Z724⟩,(R u70 Z1960 70),Z2893,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z1065,Z7512,Z1065,Z1065⟩,Z2231,Z3370,(R (R (R Z4860 u8 8) u72 72) u103 103)⟩,⟨Z1363,(R u113 Z2513 113),Z3649,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5375 u20 20) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1425,(R u113 Z2550 113),Z3735⟩,⟨⟨(R u65 Z447 65),(R Z6838 u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1761 u66 66),Z2783,(R (R (R Z4024 u8 8) u72 72) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7399 u80 80) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2036,(R (R Z3046 u124 124) u127 127),(R (R (R Z4801 u8 8) u72 72) u91 91)⟩,⟨⟨Z1155,Z7562,Z1155,Z1155⟩,(R u109 Z2319 109),Z3501,(R Z4921 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5555,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1475 29),(R u49 (R u35 Z2591 35) 49),Z3793⟩,⟨⟨Z542,(R (R Z7081 u64 64) u80 80),Z542,Z542⟩,Z1831,(R (R Z2837 u103 103) u127 127),(R (R Z4484 u91 91) u103 103)⟩,⟨⟨(R Z959 u20 20),(R (R Z7443 u64 64) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,(R (R Z2081 u72 72) u103 103),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R Z1199 u88 88),(R Z7711 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u63 (R u45 Z2398 45) 63),Z3564,Z4962⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5728 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u29 Z1565 29),Z2673,Z3859⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z7148,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R u109 Z1905 109),Z2868,(R (R (R Z4743 u8 8) u72 72) u103 103)⟩,⟨⟨Z1025,(R Z7489 u88 88),Z1025,Z1025⟩,(R (R Z2162 u10 10) u44 44),Z3325,(R (R (R (R Z4842 u8 8) u72 72) u91 91) u106 106)⟩,⟨⟨Z1329,(R Z7848 u64 64),Z1329,Z1329⟩,(R u49 Z2490 49),Z3617,(R Z4998 u91 91)⟩⟩,⟨⟨⟨Z320,(R Z6783 u80 80),Z320,Z320⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z2731 u125 125),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z750,(R Z7331 u64 64),Z750,Z750⟩,(R u70 Z1969 70),(R u113 Z2928 113),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),Z7525,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z2277 108),Z3390,(R (R Z4864 u8 8) u72 72)⟩,⟨Z1374,(R u113 Z2517 113),Z3675,(R (R Z5251 u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5277 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1382,(R u49 Z2523 49),Z3688⟩,⟨⟨Z343,(R (R Z6792 u64 64) u80 80),Z343,Z343⟩,(R u113 (R u65 Z1704 65) 113),(R u126 Z2762 126),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R Z776 u77 77),Z7354,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1987,(R u126 Z2979 126),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u91 91)⟩,⟨⟨Z1106,Z7541,Z1106,Z1106⟩,(R (R u108 Z2293 108) u124 124),Z3463,(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z5474 u106 106),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,Z1450,(R u113 Z2555 113),Z3756⟩,⟨⟨Z512,Z6857,Z512,Z512⟩,(R u35 (R Z1788 u33 33) 35),Z2797,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z902,(R Z7409 u80 80),Z902,Z902⟩,Z2047,(R (R Z3051 u91 91) u127 127),(R (R (R Z4806 u8 8) u72 72) u106 106)⟩,⟨⟨Z1170,(R Z7633 u88 88),Z1170,Z1170⟩,(R u45 Z2334 45),Z3528,(R Z4929 u103 103)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5611,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u93 Z1493 93),(R u113 Z2614 113),Z3806⟩,⟨⟨Z556,Z7087,Z556,Z556⟩,Z1857,Z2844,(R Z4628 u103 103)⟩,⟨⟨Z981,(R (R Z7452 u64 64) u80 80),Z981,Z981⟩,(R u45 Z2090 45),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R Z7747 u64 64),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,Z2435,Z3579,(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5819 u103 103) u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u93 Z1581 93),(R Z2679 u124 124),Z3868⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z7169 u64 64),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,Z1935,Z2877,(R (R (R Z4768 u8 8) u20 20) u72 72)⟩,⟨⟨(R Z1037 u88 88),(R Z7504 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u35 Z2209 35),Z3352,(R (R Z4850 u8 8) u72 72)⟩,⟨(R u74 Z1336 74),(R u113 Z2506 113),Z3633,(R Z5032 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5292 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1413,(R u49 Z2528 49),Z3708⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z6819 u88 88),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1730,(R u126 Z2771 126),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z796,(R Z7376 u64 64),Z796,Z796⟩,(R u35 Z1996 35),(R u63 (R u60 Z3000 60) 63),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103)⟩,⟨⟨(R Z1119 u6 6),(R Z7545 u64 64),(R Z1119 u6 6),(R Z1119 u6 6)⟩,(R u45 Z2299 45),Z3472,(R (R (R Z4879 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5527 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1463 u91 91) u124 124),(R u49 Z2576 49),Z3762⟩,⟨⟨Z519,Z6876,Z519,Z519⟩,(R u35 Z1819 35),(R u63 Z2807 63),(R Z4224 u103 103)⟩,⟨⟨Z908,(R Z7421 u80 80),Z908,Z908⟩,(R Z2056 u8 8),(R u60 Z3067 60),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1190,(R (R Z7651 u64 64) u88 88),Z1190,Z1190⟩,(R u63 (R u45 Z2385 45) 63),Z3540,(R Z4939 u20 20)⟩⟩,⟨⟨⟨Z175,(R Z5667 u91 91),Z175,Z175⟩,(R u29 Z1505 29),(R u60 Z2633 60),Z3823⟩,⟨⟨(R Z562 u91 91),Z7093,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u108 Z1861 108),Z2852,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R Z986 u91 91),(R Z7477 u80 80),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u109 Z2128 109),(R u126 Z3305 126),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z7810,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2459 u64 64),Z3594,Z4980⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z6693,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,Z1620,(R Z2705 u61 61),Z3882⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z7307,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1953,(R Z2888 u88 88),(R (R (R Z4772 u8 8) u72 72) u91 91)⟩,⟨⟨Z1042,(R Z7509 u88 88),Z1042,Z1042⟩,(R u108 Z2221 108),Z3365,(R (R Z4854 u8 8) u72 72)⟩,⟨(R u74 Z1349 74),(R u113 Z2510 113),Z3642,(R Z5223 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z5353 u20 20) u91 91),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1419,(R u49 Z2532 49),Z3719⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6831,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1750,(R u126 Z2777 126),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7394 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2032,(R u60 Z3009 60),(R (R (R Z4795 u8 8) u20 20) u72 72)⟩,⟨⟨Z1148,Z7555,Z1148,Z1148⟩,(R u45 Z2305 45),Z3495,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5546,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1469 29),(R u49 (R u35 Z2587 35) 49),Z3773⟩,⟨⟨Z531,(R Z7067 u64 64),Z531,Z531⟩,(R u35 Z1825 35),(R (R Z2834 u103 103) u127 127),(R Z4424 u91 91)⟩,⟨⟨(R Z933 u66 66),(R (R Z7432 u80 80) u88 88),(R Z933 u66 66),(R Z933 u66 66)⟩,(R Z2077 u103 103),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R Z1196 u88 88),Z7691,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2395 45),Z3550,Z4952⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z5681 u91 91) u103 103),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u29 Z1556 29),Z2661,Z3837⟩,⟨⟨Z571,(R Z7116 u88 88),Z571,Z571⟩,(R Z1867 u99 99),(R Z2864 u64 64),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1019,(R (R Z7485 u64 64) u80 80),Z1019,Z1019⟩,(R (R Z2158 u10 10) u44 44),Z3317,(R (R (R Z4839 u8 8) u72 72) u91 91)⟩,⟨⟨Z1309,(R Z7842 u64 64),Z1309,Z1309⟩,(R u108 Z2467 108),Z3614,(R (R Z4994 u91 91) u103 103)⟩⟩,⟨⟨⟨Z300,Z6771,Z300,Z300⟩,(R Z1630 u64 64),(R u113 Z2719 113),Z3886⟩,⟨⟨Z729,Z7316,Z729,Z729⟩,Z1962,(R Z2916 u61 61),(R (R (R Z4776 u8 8) u72 72) u103 103)⟩,⟨⟨(R u93 Z1070 93),Z7514,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2241 u99 99),Z3385,(R (R (R Z4861 u8 8) u72 72) u106 106)⟩,⟨Z1368,(R u113 Z2514 113),Z3651,Z5236⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5377 u20 20),Z88,Z88⟩,(R u60 Z1426 60),(R u113 Z2551 113),Z3737⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z6840,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,(R (R Z1762 u66 66) u106 106),Z2787,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7400 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2038,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1158,(R Z7567 u88 88),Z1158,Z1158⟩,(R u109 Z2322 109),Z3505,Z4922⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5567 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1477 29),(R u113 Z2602 113),Z3794⟩,⟨⟨Z543,Z7082,Z543,Z543⟩,Z1834,(R (R Z2838 u103 103) u127 127),(R (R Z4488 u91 91) u106 106)⟩,⟨⟨(R Z960 u20 20),(R Z7445 u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2082 u72 72),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z1203,(R Z7722 u64 64),Z1203,Z1203⟩,(R u109 Z2409 109),Z3568,Z4966⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z5764 u103 103),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R u63 (R u29 Z1566 29) 63),(R Z2675 u124 124),Z3860⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z7150,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R Z1920 u103 103),Z2869,(R (R (R Z4744 u8 8) u72 72) u106 106)⟩,⟨⟨Z1030,Z7493,Z1030,Z1030⟩,Z2189,Z3333,(R (R (R Z4843 u8 8) u72 72) u91 91)⟩,⟨⟨(R Z1330 u10 10),(R Z7851 u64 64),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u49 Z2491 49),Z3618,Z5008⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6785 u80 80),(R Z322 u8 8),(R Z322 u8 8)⟩,(R (R Z1655 u80 80) u94 94),Z2734,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z7342 u64 64) u88 88),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1971 u110 110),(R Z2942 u125 125),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z1091,Z7527,Z1091,Z1091⟩,(R u108 Z2286 108),Z3424,(R (R (R Z4868 u8 8) u72 72) u103 103)⟩,⟨Z1375,(R u113 Z2518 113),Z3677,(R Z5260 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20040 ok20040)
