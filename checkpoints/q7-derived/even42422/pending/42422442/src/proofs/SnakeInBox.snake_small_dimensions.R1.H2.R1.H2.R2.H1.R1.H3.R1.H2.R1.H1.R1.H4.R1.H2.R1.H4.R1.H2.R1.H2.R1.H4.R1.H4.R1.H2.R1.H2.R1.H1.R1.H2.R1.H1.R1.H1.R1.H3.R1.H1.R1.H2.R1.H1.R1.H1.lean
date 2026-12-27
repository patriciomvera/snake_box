import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s15672 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7969822176946659196936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 93091568025198314593337364) (lf 15101305037) (lf 131954482479182)) (node (node (lf 86321394720907) (lf 118760544075846) (lf 86321394720907) (lf 86321394720907)) (lf 4094074909) (lf 13282160193960349040680) (lf 8855301932278463594524)) (node (lf 954848892909928580) (lf 15638143175) (lf 7852597305) (lf 13690830888)) (node (lf 125906229502117) (lf 134704738771141) (lf 3408225) (lf 954863184882860086))) (node (node (node (lf 9463472261) (lf 82473304375316) (lf 9463472261) (lf 9463472261)) (lf 135802102669491) (lf 1843297) (lf 954848892573876252)) (node (node (lf 7526974222789667537028) (lf 107764488110136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4228243487) (lf 13429734147099646853164) (lf 86869740421150)) (node (lf 819742003734659206) (lf 1053954476615417994) (lf 3514795) (lf 100067101294636)) (node (lf 8486322024707295297670) (lf 65426780905495) (lf 3187075) (lf 12885917760))) (node (node (node (lf 9597689991) (lf 1228822) (lf 9597689991) (lf 9597689991)) (lf 3825655849) (lf 1990851) (lf 12080775220)) (node (node (lf 711647915559436422) (lf 9076689898154307928120) (lf 711647915559436422) (lf 711647915559436422)) (lf 1597507) (lf 16577896691) (lf 864777998195752990)) (node (lf 1261056277933637652) (lf 5302181903) (lf 3359023) (lf 7896026214343152943150)) (node (lf 15772016811) (lf 729175) (lf 963856087936163868) (lf 123159530176596))) (node (node (node (lf 79174032212100) (lf 134151425392676) (lf 79174032212100) (lf 79174032212100)) (lf 12886417588) (lf 7047274567) (lf 7895918118056491204636)) (node (lf 14161207443) (lf 14295801989) (lf 7986798679) (lf 918828887084204072)) (node (lf 1288081174635470870) (lf 16309215443) (lf 3211591) (lf 8265060178308352278580)) (node (lf 131403384938639) (lf 1810635) (lf 954868679756505152) (lf 82472499068936)))) (node (node (node (node (lf 1597573) (lf 108861046964236) (lf 1597573) (lf 1597573)) (lf 101716973625493) (lf 14832738461) (lf 1008922877850550356)) (node (node (lf 112710479093899) (lf 134155988795496) (lf 112710479093899) (lf 112710479093899)) (lf 8389107741) (lf 909419) (lf 10469621788)) (node (lf 1237015) (lf 14564237449) (lf 1693418338862694456) (lf 15033172008)) (node (lf 1026919682161262724) (lf 8117540287063797563540) (lf 3539297) (lf 131953610063926))) (node (node (node (lf 10000375941) (lf 101165002326036) (lf 10000375941) (lf 10000375941)) (lf 135802102669479) (lf 123709958095064) (lf 819742003264143390)) (node (node (lf 7527046286980976582788) (lf 130854232637496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12819292335) (lf 132507192058031) (lf 8855211861385427648542)) (node (lf 963870386419851398) (lf 630797) (lf 3326217) (lf 105564659515436)) (node (lf 31338833174537) (lf 119311441748119) (lf 3416479) (lf 8855446073854818779212))) (node (node (node (lf 10134610055) (lf 91269531746326) (lf 10134610055) (lf 10134610055)) (lf 3825639465) (lf 7047258149) (lf 112159850725452)) (node (node (lf 783713206178758790) (lf 9003056044246666379320) (lf 783713206178758790) (lf 783713206178758790)) (lf 680003) (lf 2007157) (lf 112160789856286)) (node (lf 1286173) (lf 7583948877) (lf 3522871) (lf 864786794288775214)) (node (lf 95119232770189) (lf 123709622509781) (lf 10603749406) (lf 123159664394326))) (node (node (node (lf 11476770955) (lf 1622086) (lf 11476770955) (lf 11476770955)) (lf 1564861) (lf 16577798375) (lf 10469310492)) (node (lf 3557007381) (lf 56630687948871) (lf 135805928259798) (lf 11543085096)) (node (lf 104464276177038) (lf 1744981) (lf 3244369) (lf 12080234548)) (node (lf 1071961176664260750) (lf 122060556353738) (lf 112163272900684) (lf 90169080578056)))) (node (node (node (node (lf 1204363) (lf 7969876222341210996748) (lf 1204363) (lf 1204363)) (lf 9002857885867424759956) (lf 6510338079) (lf 14362001475)) (node (node (lf 95118293082253) (lf 118758262374436) (lf 95118293082253) (lf 95118293082253)) (lf 12685058221) (lf 130857655943338) (lf 116558702215196)) (node (lf 5838921751) (lf 118760544960648) (lf 16175079617) (lf 7084333445201925619756)) (node (lf 56628003282983) (lf 9003002018649834291348) (lf 3309929) (lf 8265096213702441074752))) (node (node (node (lf 13221666949) (lf 107762072190996) (lf 13221666949) (lf 13221666949)) (lf 9076653869361651925158) (lf 1990885) (lf 1179688)) (node (node (lf 87420906365067) (lf 127557845188696) (lf 87420906365067) (lf 87420906365067)) (lf 1441187619047702584) (lf 131407344877742) (lf 7822203200455068467230)) (node (lf 3825393673) (lf 120960038027460) (lf 3375389) (lf 116559775957036)) (node (lf 57728185999397) (lf 8191327264458147414166) (lf 3383707) (lf 13691224140))) (node (node (node (lf 13355901063) (lf 7305739397988488773654) (lf 13355901063) (lf 13355901063)) (lf 4362543145) (lf 6778560549) (lf 14228258900)) (node (node (lf 79724123619464) (lf 9076770969544670511172) (lf 79724123619464) (lf 79724123619464)) (lf 1728707) (lf 7852433461) (lf 116558836432926)) (node (lf 103914386137229) (lf 184725470298188) (lf 3408193) (lf 954858786836348974)) (node (lf 103365704237196) (lf 123159866687700) (lf 918841537910636588) (lf 131956428636256))) (node (node (node (lf 13624500363) (lf 2015350) (lf 13624500363) (lf 13624500363)) (lf 1564843) (lf 16040911047) (lf 783712105391308828)) (node (lf 99516339626131) (lf 12027736550504384708614) (lf 135805122822326) (lf 12080021544)) (node (lf 999903581552427150) (lf 64327135043605) (lf 3424597) (lf 1008905280899776564)) (node (lf 12282405043) (lf 8389402717) (lf 963882483530252364) (lf 127552476479496)))) (node (node (node (node (lf 4630585349) (lf 130851414065166) (lf 4630585349) (lf 4630585349)) (lf 93696104703966975552176150) (lf 15101321431) (lf 1015875)) (node (node (lf 112710479093893) (lf 118758396592166) (lf 112710479093893) (lf 112710479093893)) (lf 4362592303) (lf 8389533741) (lf 123155772080156)) (node (lf 100615985488007) (lf 127557845942408) (lf 3162371) (lf 8855247897879028072492)) (node (lf 127005875364007) (lf 65426915254295) (lf 3408249) (lf 8855401031261475225664))) (node (node (node (lf 4764803079) (lf 7969822183543728963604) (lf 4764803079) (lf 4764803079)) (lf 9076653868811560468630) (lf 1990887) (lf 11678122030)) (node (node (lf 96217938927759) (lf 134156391448686) (lf 96217938927759) (lf 96217938927759)) (lf 175926223028280) (lf 925801) (lf 8855256897381701435422)) (node (lf 5972860937) (lf 990904631520952460) (lf 3522845) (lf 123156845821996)) (node (lf 11745468587) (lf 5973401685) (lf 1179715) (lf 16107044942))) (node (node (node (lf 2751537159) (lf 101166076067876) (lf 2751537159) (lf 2751537159)) (lf 105565532897460) (lf 16443547845) (lf 1179772)) (node (node (lf 10134659219) (lf 9076870059731589120088) (lf 10134659219) (lf 10134659219)) (lf 14295867589) (lf 134706416615604) (lf 123155906297886)) (node (lf 120958896808076) (lf 5839167571) (lf 3178821) (lf 11677958190)) (node (lf 96218744414351) (lf 680011) (lf 12080144436) (lf 81372987424776))) (node (node (node (lf 42333143932939) (lf 134152767569976) (lf 42333143932939) (lf 42333143932939)) (lf 4362575925) (lf 15503777959) (lf 98966515908636)) (node (lf 117108525670533) (lf 1035945575395639430) (lf 7986815065) (lf 1080969471201902632)) (node (lf 1400995) (lf 102762974726246480931749908) (lf 3359067) (lf 12080611380)) (node (lf 16308953267) (lf 8389369933) (lf 13691805772) (lf 101164197019656))))) (node (node (node (node (node (lf 1106053) (lf 1146892) (lf 1106053) (lf 1106053)) (lf 93091568025198314593222676) (lf 15101304989) (lf 639043)) (node (node (lf 95117487743115) (lf 130855172161606) (lf 95117487743115) (lf 95117487743115)) (lf 8389107765) (lf 16175145191) (lf 864776898684125212)) (node (lf 954862087519248530) (lf 14564253833) (lf 7852466233) (lf 639016)) (node (lf 810742502000967812) (lf 134704738771093) (lf 3440993) (lf 116560447045686))) (node (node (node (lf 10000343173) (lf 6789077440436839301140) (lf 10000343173) (lf 10000343173)) (lf 105015777091751) (lf 1585320401457348696) (lf 85771571658780)) (node (node (lf 7527046280383705464964) (lf 108863999754296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12953575607) (lf 62129856700463) (lf 10603528222)) (node (lf 963857191810515078) (lf 5167996941) (lf 3547567) (lf 7527136367765052981292)) (node (lf 31338833174565) (lf 103366625961301253300994070) (lf 3219847) (lf 13690847308))) (node (node (node (lf 10134560903) (lf 101165136543766) (lf 10134560903) (lf 10134560903)) (lf 466999) (lf 8929278100447367282850) (lf 864791193677463606)) (node (node (lf 783705509597364358) (lf 8560262128882793775160) (lf 783705509597364358) (lf 783705509597364358)) (lf 565315) (lf 16443662547) (lf 105563719991326)) (node (lf 10330573028832359645192) (lf 7449731087) (lf 3408175) (lf 100067235512366)) (node (lf 8633859947400709554314) (lf 6510288981) (lf 1080971123422527516) (lf 1080980467123880020))) (node (node (node (lf 1006739467) (lf 1359910) (lf 1006739467) (lf 1006739467)) (lf 516157) (lf 6912794663) (lf 711654511353249820)) (node (lf 945853788350218387) (lf 117111747289221) (lf 7986667575) (lf 1008900880973791272)) (node (lf 1288081174635470862) (lf 14430134419) (lf 3359055) (lf 8855355988668131672116)) (node (lf 855780147877691534) (lf 1827027) (lf 963875879145463872) (lf 6789077433839769534472)))) (node (node (node (node (lf 1138823) (lf 118756651761676) (lf 1138823) (lf 1138823)) (lf 134702591025317) (lf 1826911) (lf 14227767363)) (node (node (lf 86321394720901) (lf 91270471270436) (lf 86321394720901) (lf 86321394720901)) (lf 12953559221) (lf 16040943819) (lf 8265096193911231774748)) (node (lf 3691241495) (lf 15637979273) (lf 1693418338057388088) (lf 131949717749800)) (node (lf 8412526040113556504708) (lf 9003002018649834406036) (lf 3162467) (lf 12214829110))) (node (node (node (lf 11074117765) (lf 107762072190996) (lf 11074117765) (lf 11074117765)) (lf 135801968418967) (lf 106994141370981130044981282) (lf 86871083286558)) (node (node (lf 1171471) (lf 134152767569976) (lf 1171471) (lf 1171471)) (lf 12819292319) (lf 131957436268774) (lf 774706005648179230)) (node (lf 1543675913) (lf 5167947789) (lf 3244301) (lf 8265060173910305767468)) (node (lf 57728185999399) (lf 122610110881943) (lf 3441021) (lf 1008918475039309900))) (node (node (node (lf 11208351879) (lf 130851950936086) (lf 11208351879) (lf 11208351879)) (lf 3825639465) (lf 958565) (lf 13691387980)) (node (node (lf 79724190736521) (lf 9076843020541638803512) (lf 79724190736521) (lf 79724190736521)) (lf 1614019) (lf 8389566579) (lf 10603839518)) (node (lf 1279072875734867988) (lf 7584096335) (lf 3391803) (lf 105564793733166)) (node (lf 846771849111306380) (lf 14564384981) (lf 13087522846) (lf 131955757547606))) (node (node (node (lf 13624254603) (lf 1769560) (lf 13624254603) (lf 13624254603)) (lf 1548467) (lf 15638257863) (lf 6715389547731715719196)) (node (lf 5704491029) (lf 47834057990151) (lf 135805928259766) (lf 819754091852234792)) (node (lf 122056462221454) (lf 64327403610181) (lf 3293521) (lf 8265096207105371308084)) (node (lf 1071961176664227982) (lf 1810525) (lf 954875276826345539) (lf 1114120)))) (node (node (node (node (lf 7158066364012550996100) (lf 9076680866765797359628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9002839869819446395028) (lf 6376054863) (lf 15033172035)) (node (node (lf 112710479126669) (lf 127554355527716) (lf 112710479126669) (lf 112710479126669)) (lf 12685058205) (lf 8389484621) (lf 963856090486456348)) (node (lf 100615985488019) (lf 127556637982856) (lf 1966304) (lf 95669054717996)) (node (lf 30239724199943) (lf 1761367) (lf 3342697) (lf 8855392024062220468288))) (node (node (node (lf 13221798021) (lf 108861583835156) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925142) (lf 1876163) (lf 94567664304172)) (node (node (lf 96216999387275) (lf 135254426697816) (lf 96216999387275) (lf 96216999387275)) (lf 1441187619047702584) (lf 1974385) (lf 783713204902936606)) (node (lf 5972877321) (lf 990904631520952460) (lf 3391773) (lf 117659287601196)) (node (lf 57727112224777) (lf 9076798002144061571222) (lf 112163272884259) (lf 14227767374))) (node (node (node (lf 13356032135) (lf 7969822184643240591382) (lf 13356032135) (lf 13356032135)) (lf 532537) (lf 16443580645) (lf 14362476630)) (node (node (lf 9731948684) (lf 9076770970644182138950) (lf 9731948684) (lf 9731948684)) (lf 1613893) (lf 68727329169461) (lf 963857189998084126)) (node (lf 103364630315148) (lf 184725470445646) (lf 3506497) (lf 116559910174766)) (node (lf 103365704188044) (lf 778333) (lf 11677491246) (lf 15033401440))) (node (node (node (lf 909820592747806859) (lf 118759604551736) (lf 909820592747806859) (lf 909820592747806859)) (lf 1466539) (lf 16040911015) (lf 95667980976156)) (node (lf 117108525670547) (lf 15503909063) (lf 7986913385) (lf 864791188308672552)) (node (lf 319523) (lf 102762974726248130400632900) (lf 3359063) (lf 123157382692916)) (node (lf 12148170899) (lf 6510321693) (lf 1008918479804039244) (lf 130851011411976)))) (node (node (node (node (lf 4630618117) (lf 101164599672846) (lf 4630618117) (lf 4630618117)) (lf 93696104730989123407757334) (lf 15101321375) (lf 1597564)) (node (node (lf 112711552835717) (lf 127554489745446) (lf 112711552835717) (lf 112711552835717)) (lf 4362592287) (lf 7583932461) (lf 1080949680798302236)) (node (lf 118208171532423) (lf 5302231115) (lf 3187075) (lf 810742499248603180)) (node (lf 819750800901554310) (lf 65426781003847) (lf 3424633) (lf 117660629778496))) (node (node (node (lf 4764852231) (lf 9002839851673342902292) (lf 4764852231) (lf 4764852231)) (lf 1515577) (lf 1892547) (lf 864790094165835828)) (node (node (lf 96217938911371) (lf 9002893914660080746552) (lf 96217938911371) (lf 96217938911371)) (lf 175926223011896) (lf 16175194345) (lf 100066161770526)) (node (lf 5973155861) (lf 120960037978252) (lf 3359007) (lf 131952938975276)) (node (lf 11611234443) (lf 5973401685) (lf 1597584) (lf 1015886))) (node (node (node (lf 1188972292462395396) (lf 118758262374436) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 105565532897460) (lf 16443547813) (lf 711654505716105244)) (node (node (lf 12013707411) (lf 9076897081329353392216) (lf 12013707411) (lf 12013707411)) (lf 15369609413) (lf 134706416484532) (lf 1080950780309930014)) (node (lf 990895282651824268) (lf 14430150867) (lf 3195205) (lf 7084369478396991160372)) (node (lf 131403384971431) (lf 1558297154291384394) (lf 12214255651) (lf 81372987424776))) (node (node (node (lf 42333143932933) (lf 118760409858116) (lf 42333143932933) (lf 42333143932933)) (lf 4362575917) (lf 1908841) (lf 7822239228152575868956)) (node (lf 117110136348821) (lf 14564253893) (lf 7986815033) (lf 12885426216)) (node (lf 1466531) (lf 102762974726248130400518164) (lf 3391835) (lf 105565330604086)) (node (lf 8929043885775664726162) (lf 6241755165) (lf 116561319460942) (lf 118756383326216))))) (node (node (node (node (node (lf 1138821) (lf 107761535320076) (lf 1138821) (lf 1138821)) (lf 101716973740197) (lf 14832804045) (lf 1597518)) (node (node (lf 112709673787531) (lf 127557845188696) (lf 112709673787531) (lf 112709673787531)) (lf 4094009373) (lf 16175145189) (lf 105563585773596)) (node (lf 954862087049461892) (lf 15637995657) (lf 7047159865) (lf 14362001448)) (node (lf 1026919682631049378) (lf 134704470204565) (lf 3490145) (lf 117659958689846))) (node (node (node (lf 11074084997) (lf 7969669061156398088212) (lf 11074084997) (lf 11074084997)) (lf 105015777091735) (lf 15101321433) (lf 10470162460)) (node (node (lf 7527046286980976582794) (lf 118759604551736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12953575599) (lf 61029808201775) (lf 7084324430306089467934)) (node (lf 963870386419851410) (lf 630853) (lf 3522823) (lf 7896071249239915102252)) (node (lf 22542605918217) (lf 103367511432038939215151126) (lf 3375485) (lf 116561923440716))) (node (node (node (lf 11208302727) (lf 118757322850326) (lf 11208302727) (lf 11208302727)) (lf 4362543157) (lf 860261) (lf 12214992950)) (node (node (lf 783713206245908618) (lf 9002983986652628320312) (lf 783713206245908618) (lf 783713206245908618)) (lf 581699) (lf 16577880243) (lf 8855355976573503766558)) (node (lf 1261056277933637640) (lf 100949364644899552838074382) (lf 3424565) (lf 7527136368864564609070)) (node (lf 1417261) (lf 729173) (lf 10469531676) (lf 131955623329876))) (node (node (node (lf 5033271307) (lf 1507384) (lf 5033271307) (lf 5033271307)) (lf 516147) (lf 108203214782563847118569510) (lf 86871887822876)) (node (lf 1220629) (lf 125908377182341) (lf 135805995245751) (lf 1080958476085461032)) (node (lf 10551960982613777367054) (lf 16309182611) (lf 3178833) (lf 918833288352202804)) (node (lf 1071961176664260774) (lf 1827019) (lf 12885426211) (lf 7969669054559328321544)))) (node (node (node (node (lf 1204359) (lf 130851279847436) (lf 1204359) (lf 1204359)) (lf 6936804533563976614036) (lf 6510338135) (lf 14228676692)) (node (node (lf 95117487743109) (lf 101166076067876) (lf 95117487743109) (lf 95117487743109)) (lf 12953559213) (lf 16040943787) (lf 8855392004271011168284)) (node (lf 5838725143) (lf 15638143113) (lf 1693417238545760312) (lf 16107044904)) (node (lf 30239724216359) (lf 9002984002601856041108) (lf 3309923) (lf 112163071557696))) (node (node (node (lf 13221601413) (lf 118757188632596) (lf 13221601413) (lf 13221601413)) (lf 135801968320663) (lf 1892581) (lf 10604380190)) (node (node (lf 43433863536647) (lf 135252279214136) (lf 43433863536647) (lf 43433863536647)) (lf 12819226783) (lf 131957436268718) (lf 94568603549726)) (node (lf 3825393685) (lf 112713566560397) (lf 3408153) (lf 112161729380396)) (node (lf 57727112241161) (lf 135804116066455) (lf 3506557) (lf 123158993305676))) (node (node (node (lf 13355835527) (lf 134150485868566) (lf 13355835527) (lf 13355835527)) (lf 466997) (lf 827461) (lf 1179726)) (node (node (lf 79724123619464) (lf 9076870042139403075640) (lf 79724123619464) (lf 79724123619464)) (lf 1630403) (lf 8389566549) (lf 7896161313535881281566)) (node (lf 1279072875734867980) (lf 7584096333) (lf 3350935) (lf 112161863598126)) (node (lf 103365704237220) (lf 15101272279) (lf 123158389325864) (lf 14362312790))) (node (node (node (lf 11476787339) (lf 1900648) (lf 11476787339) (lf 11476787339)) (lf 1548459) (lf 15638257831) (lf 94568469331996)) (node (lf 5704687637) (lf 12027664488512300269574) (lf 135805928128694) (lf 864790088797028392)) (node (lf 122058542669974) (lf 48933972254741) (lf 3375445) (lf 116560312827956)) (node (lf 8781505959233624260750) (lf 6510321749) (lf 954875284275494988) (lf 101164197019656)))) (node (node (node (node (lf 1089541) (lf 1163278) (lf 1089541) (lf 1089541)) (lf 9002857884217955877012) (lf 6376054815) (lf 15033983072)) (node (node (lf 112711552868493) (lf 9002839860469435924516) (lf 112711552868493) (lf 112711552868493)) (lf 12684992669) (lf 8389484589) (lf 117658213859356)) (node (lf 118208171532435) (lf 1044953874094915720) (lf 1966272) (lf 7527082324569524437036)) (node (lf 56628540203047) (lf 65426915254343) (lf 3244397) (lf 954868682440998976))) (node (node (node (lf 1105927) (lf 127553281785876) (lf 1105927) (lf 1105927)) (lf 9076626847213796245654) (lf 1876131) (lf 94567664681004)) (node (node (lf 87420906365063) (lf 134155988795496) (lf 87420906365063) (lf 87420906365063)) (lf 1441187619047702584) (lf 925807) (lf 95668115193886)) (node (lf 5973155863) (lf 112713499443340) (lf 3440925) (lf 8855446056262632734764)) (node (lf 57728185999369) (lf 9076798001593970114710) (lf 116557896908867) (lf 14362001486))) (node (node (node (lf 7305658333200028598407) (lf 9076626829067826954262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 466985) (lf 15638241477) (lf 15033565280)) (node (node (lf 9731948680) (lf 9003056061838852423768) (lf 9731948680) (lf 9731948680)) (lf 11953940565911115702338) (lf 134705544077493) (lf 117658348077086)) (node (lf 120956816359564) (lf 184725470445644) (lf 3522881) (lf 117659421818926)) (node (lf 11142112669538808283150) (lf 761939) (lf 918841538447507508) (lf 16107143280))) (node (node (node (lf 1155085) (lf 127555697705016) (lf 1155085) (lf 1155085)) (lf 104466222563498) (lf 16577781959) (lf 8264952078723155656732)) (node (lf 117110136283283) (lf 14430036103) (lf 7986913369) (lf 12214255656)) (node (lf 1351843) (lf 102762974726248130400632852) (lf 3408215) (lf 1080962874937835572)) (node (lf 16308936883) (lf 8389369941) (lf 1080976073842098252) (lf 90169080578056)))) (node (node (node (node (lf 4630683653) (lf 7305739393590442262542) (lf 4630683653) (lf 4630683653)) (lf 101717107957927) (lf 14967038111) (lf 774704907478728732)) (node (node (lf 112711552966797) (lf 9002983976757023670310) (lf 112711552966797) (lf 112711552966797)) (lf 4228309039) (lf 8389435469) (lf 131951865233436)) (node (lf 118209782210711) (lf 15772262603) (lf 3293443) (lf 98967589650476)) (node (lf 1035923583015338118) (lf 47834326425623) (lf 3449251) (lf 123158187999296))) (node (node (node (lf 4765048839) (lf 9002893894868871446548) (lf 4765048839) (lf 4765048839)) (lf 4362543159) (lf 1892515) (lf 954862086713409588)) (node (node (lf 96217938911367) (lf 7969885253729721565240) (lf 96217938911367) (lf 96217938911367)) (lf 12953559225) (lf 16175186152) (lf 7822284265248361283614)) (node (lf 5973155849) (lf 6375989319) (lf 3408159) (lf 11543740460)) (node (lf 15772000427) (lf 6510288983) (lf 918841536836894748) (lf 117661971955796))) (node (node (node (lf 9731907719) (lf 127554355527716) (lf 9731907719) (lf 9731907719)) (lf 12416630964) (lf 15369543845) (lf 7084261378811794538524)) (node (node (lf 14161191059) (lf 9076897090125446414440) (lf 14161191059) (lf 14161191059)) (lf 13758931077) (lf 134705476960436) (lf 131951999451166)) (node (lf 1302559) (lf 16309199059) (lf 3227973) (lf 100067638165556)) (node (lf 131403384971407) (lf 1827037) (lf 12214362166) (lf 6789068426640514777096))) (node (node (node (lf 42334217805837) (lf 130855037943876) (lf 42334217805837) (lf 42334217805837)) (lf 4362575901) (lf 7047274537) (lf 819740902410338332)) (node (lf 117110136283269) (lf 15637995717) (lf 7986683961) (lf 1008918473160097832)) (node (lf 29140078370853) (lf 119311307530389) (lf 3318163) (lf 112162400469046)) (node (lf 1482805) (lf 8389369885) (lf 117653516173379) (lf 127552476479496))))) (node (node (node (node (node (lf 1204357) (lf 101164465455116) (lf 1204357) (lf 1204357)) (lf 103916265447589) (lf 14832803997) (lf 963886874261880899)) (node (node (lf 95118293049483) (lf 134154915053656) (lf 95118293049483) (lf 95118293049483)) (lf 8389107757) (lf 131957033582820) (lf 112160655638556)) (node (lf 954862087519248516) (lf 15638143173) (lf 1693418338862825528) (lf 123153624596520)) (node (lf 1026915284114751620) (lf 9003002018649834406084) (lf 3514795) (lf 123157516910646))) (node (node (node (lf 13221568645) (lf 1212436) (lf 13221568645) (lf 13221568645)) (lf 101717107859607) (lf 15101305049) (lf 86871082598430)) (node (node (lf 7527046286980775231620) (lf 127555697705016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12953575583) (lf 132507192090799) (lf 7527046288075924013086)) (node (lf 963870385950048390) (lf 5167947789) (lf 3211529) (lf 8855301941074556616748)) (node (lf 57727112241189) (lf 103367511432038939215052822) (lf 3391869) (lf 117661435084876))) (node (node (node (lf 13355786375) (lf 130851950936086) (lf 13355786375) (lf 13355786375)) (lf 4362543157) (lf 7047258181) (lf 12886081600)) (node (node (lf 783713206245908614) (lf 9076770962947600744504) (lf 783713206245908614) (lf 783713206245908614)) (lf 614467) (lf 1108019665060905138) (lf 918821193724297246)) (node (lf 1261056277933621256) (lf 6510207053) (lf 3359031) (lf 7822284274044454305838)) (node (lf 3020201997) (lf 794713) (lf 13087506460) (lf 14228095060))) (node (node (node (lf 9597722763) (lf 1605700) (lf 9597722763) (lf 9597722763)) (lf 1414164371881738282) (lf 16040927463) (lf 1008892084880736284)) (node (lf 1946329107) (lf 8412670172895966150788) (lf 135805189939383) (lf 94566321848360)) (node (lf 105014031999119) (lf 8929188018558074372242) (lf 3211601) (lf 112162266251316)) (node (lf 1071952929991475342) (lf 1728715) (lf 12885450816) (lf 9002686722688942260232)))) (node (node (node (node (lf 1597575) (lf 7231952416195958210572) (lf 1597575) (lf 1597575)) (lf 9002857885867424759972) (lf 6510338127) (lf 1008923977362178134)) (node (node (lf 112709673787525) (lf 108862657576996) (lf 112709673787525) (lf 112709673787525)) (lf 12953559197) (lf 15772246187) (lf 954848891231698972)) (node (lf 5838659591) (lf 127557845958852) (lf 1711436585662906428) (lf 1015848)) (node (lf 25841275035655) (lf 9003002017000365523092) (lf 3359079) (lf 12885540928))) (node (node (node (lf 11074183301) (lf 134150351650836) (lf 11074183301) (lf 11074183301)) (lf 7010591510958326464662) (lf 1925349) (lf 105562780467240)) (node (node (lf 43433863667727) (lf 108864805060676) (lf 43433863667727) (lf 43433863667727)) (lf 1581121) (lf 131957436235950) (lf 7084333437505344225310)) (node (lf 5972877333) (lf 121509793800333) (lf 3424537) (lf 11543363628)) (node (lf 31338833158153) (lf 9076798002144061571270) (lf 3539325) (lf 131955086458956))) (node (node (node (lf 11208417415) (lf 135249997512726) (lf 11208417415) (lf 11208417415)) (lf 4362543145) (lf 7852564549) (lf 116557897236564)) (node (node (lf 79724123619464) (lf 9076897063737167347768) (lf 79724123619464) (lf 79724123619464)) (lf 1663171) (lf 8389566517) (lf 954849990743326750)) (node (lf 10478164998020038557708) (lf 184724396556364) (lf 3375425) (lf 11677581358)) (node (lf 95119165653132) (lf 15101272277) (lf 1335336) (lf 1080987064193646688))) (node (node (node (lf 13624270987) (lf 1949806) (lf 13624270987) (lf 13624270987)) (lf 1564851) (lf 16577847527) (lf 7084333436405832597532)) (node (lf 46732801187861) (lf 12027736546106338197510) (lf 1112522164304265398) (lf 1008905279020367912)) (node (lf 122058542669966) (lf 64327403610133) (lf 3391829) (lf 117659824472116)) (node (lf 1466419) (lf 6510321741) (lf 963882476215304259) (lf 118756383326216)))) (node (node (node (node (lf 2483101701) (lf 108861181181966) (lf 2483101701) (lf 2483101701)) (lf 9002857885867424645268) (lf 6375989279) (lf 16107044931)) (node (node (lf 95118293049477) (lf 101166210285606) (lf 95118293049477) (lf 95118293049477)) (lf 4362592311) (lf 8389533773) (lf 1008892086760243228)) (node (lf 118209782145171) (lf 127557845958792) (lf 1835200) (lf 8264952087519248678956)) (node (lf 100617059360903) (lf 48934106488855) (lf 3252619) (lf 116561118134336))) (node (node (node (lf 2617319431) (lf 134150351650836) (lf 2617319431) (lf 2617319431)) (lf 9076653869361651826838) (lf 1925351) (lf 11543904300)) (node (node (lf 96216999387271) (lf 135255500439656) (lf 96216999387271) (lf 96216999387271)) (lf 175926223028284) (lf 7584211049) (lf 98966650126366)) (node (lf 3825377289) (lf 120960038027404) (lf 3490077) (lf 1008900882853265452)) (node (lf 3154485291) (lf 1777753) (lf 117657408553027) (lf 15033172046))) (node (node (node (lf 1122313) (lf 1343524) (lf 1122313) (lf 1122313)) (lf 106115288719541) (lf 15638241445) (lf 16107307120)) (node (node (lf 9731932296) (lf 9076843038133824847960) (lf 9731932296) (lf 9731932296)) (lf 11953940561512599404548) (lf 134706416615636) (lf 1008893186271871006)) (node (lf 120958896808084) (lf 1728595) (lf 3547567) (lf 123156980039726)) (node (lf 11142328850567594852390) (lf 778323) (lf 954862082686738484) (lf 5534689829625983565832))) (node (node (node (lf 24740957888523) (lf 130854232637496) (lf 24740957888523) (lf 24740957888523)) (lf 1548349) (lf 16577781927) (lf 810733703155580956)) (node (lf 99516339626117) (lf 15503777927) (lf 7986913337) (lf 1008911876090232872)) (node (lf 1368227) (lf 102762974708232082422267924) (lf 3424599) (lf 131953475846196)) (node (lf 12282388627) (lf 6241820701) (lf 13690830915) (lf 91268592222216)))) (node (node (node (node (lf 4630814725) (lf 8781478919489890746382) (lf 4630814725) (lf 4630814725)) (lf 101717107957911) (lf 123160269340830) (lf 810733704497758236)) (node (node (lf 6346382602072256233604) (lf 9076770953051996094502) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228309023) (lf 8389238829) (lf 10469998620)) (node (lf 118209782145159) (lf 13758980235) (lf 3449251) (lf 819749698503360556)) (node (lf 1035927981061849222) (lf 65426781003799) (lf 3539321) (lf 1080969472007602240))) (node (node (node (lf 79187223900077411688054791) (lf 9002983966861419020308) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4362543159) (lf 1990891) (lf 98965711192116)) (node (node (lf 6420178585566483398790) (lf 8781541992974418231352) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106115624304824) (lf 7986913395) (lf 8855301933377975222302)) (node (lf 1261038683465875464) (lf 7449731143) (lf 3440927) (lf 98967723868206)) (node (lf 11745452171) (lf 6510288983) (lf 954848888547205148) (lf 1008922873085821012))) (node (node (node (lf 9731907717) (lf 130852890460196) (lf 9731907717) (lf 9731907717)) (lf 12886417590) (lf 1099005867796758692) (lf 7822131141761518780444)) (node (lf 12013723795) (lf 15369674949) (lf 2023543) (lf 10604216350)) (node (lf 1288081172555022350) (lf 14295916691) (lf 3162439) (lf 105565196386356)) (node (lf 131404458746023) (lf 1810643) (lf 918839882200670272) (lf 7969660047360073564168))) (node (node (node (lf 9887797121270128132100) (lf 134153572876356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8389140541) (lf 7584161833) (lf 100066027552796)) (node (lf 810733704834072708) (lf 13356277897) (lf 7852597337) (lf 112158508154920)) (node (lf 99517413499013) (lf 121510599237781) (lf 3375457) (lf 12214452278)) (node (lf 93091568025198314593337380) (lf 15101305045) (lf 117660831105102) (lf 130851011411976))))))
set_option maxRecDepth 524288 in
private def p15672 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa444814991812a0cd24c7c46d08ae26364b9819d0312076c0c3498b88ba06224c4c27103a1261e22e818691df010c030433b804a060a19ac33507c20cea2bcc0d911de164a1bfc1e10af10df61bf837c92db108c28c858091ef11dc0ce435d83f20d720e0c1c108850e161c282e6891b1234034c069038522264868466910b14bc1a8403d807a157c1a745b184da056210fc21f024d11c6238892a8b53100419844478036111a2d0c28f02ad167615381688af707cc07144b18af62232178c01b08c2111c25882f08b2f0e241f383328b1f0f94214452f8a4a1572196c41b02d501ae035832d0a5d0bbe23082ee86a7157c1a94447864e111a2c6c0810025161e48789368b0b0aac4ac457d880605522bdc8930356222a2bcc473033915a6442888889eb13cc27a42d585860b52178c2c505e1155e15688f685db0b14176403f8aae00fa2a4c5570a9114e62ab85388a97161c2c2451d8afa14722a2c59d0a8914662d4851884cf16a413344658b6211921edc5b107b5151e2d885468a4b165c2b440018b420002232c58f08c910ae2c6842a87b715e41ed45198af60f6a133c54b04cd00fe292803e80031464000451d8a3a0002231c3c912d9062e0ba818a807b00f4231452f859e14ba458c417116126161528906838705e40e1419d82ee0672190c2cf064106260ba8188830b05d40c2418782ea061a0cdc17703350b9e16582e683f705ec0fd436785a20d9a0c1c175030512b614484ac845b013c116498384e609c4118498186b60eba477c0b10025074e2038104839f073c13681d28b47011c49541df80c2009c18741db855223ba0cfc04502ee168c23981db03be067a4bfc31f066d067e0cf8963843a09d249bc46f09d108b60bb822d126d23e620489628adf16a42b742b191f20ac2494c053125125f603583e890bb0134495454d88ee13a2294c5290a9a12021bec37d07d10e460bb885c871b0e341ef839092f7101c0aa497988d2121a4bbc27303c5128613681e2891312242504975843e09d2197c32f065a0fa24b9c177033d25c6299853c8ab7070413a45278a4e156a2b0c4c109d112c6491856087570f9419843a9887e12c211bc3ab07520fa211ac23504de08da4b7c0070006048210bc0030245084e10b826b042525b61ff8921883210a242ec05312411fc613f827904f61c6a3f4c02100c2002c0514129825220a409c8872825304dc09e882c824b04a40068124835f1fa43f8885d035e21d23f8c1b3036a21623f4c7f10fda06c43f4496b82ea00ac0c14969853610442bb496792ce20b4439812d1089259e4b38829026a20824b3c13b025e210a4b2c0d901fd13761ff83cf0851136e26e843109b5258e0088089095d2586200833a92bf055406c84ae831711740c5495d80ce027a4adc4b10979256620d816e92af0aa4117459381b2048a2a6c54d0b2513c603380a289db13b421c84f091eb23d41f448db81e6236a4aac2a51261254e16583ff08020b9a46dc40702ad233e20d84289187019c050435d86ba131a456c0670181229645288ac8a0b05e40dd80128a030a9415f446388c60bbe16282ee89ff141428084ff118d1416467850511b513de0f8827489eb13dc27a88c292a300c4080463f82ee11cc22145a388e601140ce456b8ad618fc266863c8ad7133c268864e8a4f168c29345658afa15aa2afc55f0ac9253e0068011018125360dc81e292970dcc4a4c5ab0ae316742b8446788ce121a4a3c27d0569166e2d585090a3f147c2cd42d785860b5a2afc5a10abd251642b886d034e218a223c2c3088e0b5a261c4c307d102a606c8100814b029400280a88aef15dc2114943880a0b6419948b7853e042c0b048b1854202bc0b14577856e0e962c285870aa5041e1d285770a7d040e0818007020d14be245832085f3014417c43ad8b3a14ba17cc2cd075a11d417c48ad9162229c27e88b6914b22b445284fb116522b628284f9115925060fc8274927f07c4118493d8022048a49dc0d9024d24e606d8274923701bc060453b923614ea18ac177033e11b423c8314926724cc29d493788ee067a0d0c177034124d62018520926716c42bf40f981f203cc0094931837207a2497c405071124b623a892b859a0be2494c2cd08f20be2295c5970a55158e2d885628b2b165c2ca49278982135a492c4010665248e2d1855a924311e40cf45738b6215ca48fc5330b0124762d38580923716c42d245778a3e15da48cc409122f0a3c0ac4915851a240a29bc4090a6d244e26782830a1d24460dc81e4910b221427f850110e5221643a85031109222643c88870a0a2222487c439087e12aa486c42d085e12aa485c2bb0b59242603a8902920f0a3415f48fd850223f20f6c27303d924160bc817b04e9240e0dc81d092030c7c1f448ff8092030247ec3fd11f7133c28748f98aa214ce2d485328567155415948f7817a05ba47ac0e102d923ce16782d107d123c61dc835906e923be0f888ed83720a4413a458b87fa052a2aac5a70aa112be0ac815505260412256c3fd0a1d031e2568437095d0316062800b018d148e29185548a37146c2c5842a8a8316c42a048eb81b2004a1c5c35b0715169e2d485a691d3153c473c5b10a75239603a81d091c70a2c15f48e18522073229bc09d0a430a540ac42bb8a4214da15cc2bb04c60ae246fc31d0661) (q (ReplayFast.packedGroup 6 0x126c3e7472b8e6a125c39547358f521cd23dfc4d10f7d2b6e0fc823095b30aa448840a18022001c050468b81da1a2a56bc245056226f256ac10301d620a2564c3fd15912abe14b878682e30aac0b84535955e14d2569c24705692b4613682be959f07340158456831300940c4445388a6121c21c84d895932b2447e49098a662422566c42d09b12426484899a829714cc0a54acb8066262a564c5ad057626f2563c007001a0182562c2d105960e1a106c02b00520832561c7871583138c3e44abf809a01041894abd8016000c051492f85c603f44974339880a0ce41f3838e95770a2c28047a9893e1ea2179c2f3062d13be21f843709dd2ae61e5835b0b3f0b6449745498a92167a55bc04f03cd05e60bc817703c9201e44681c7100d2ad61ad83cb080a0b641c341198232044c009447388e6013c0f14ab3805200ac109447383d2078c2398972956300140304a0988120a4c50442b784f60ada29fc53f155f0eb40a0445b841a116c1084aad850e27024f8ca6b04e906560118100832706540c989f0824301240904aab805a2572551c3f715452aa619288c4954703ac1e2837a93b70a9c0b7496f81d625ba0b8c41d023a05c2471c2a711c526ae0d8889a820f105408348939356051a445c3f715451fd63fa889313b61ff23fac7f5035a06cc4454aa7890612f2552c3f704fa2a8e075814a9543010402281e28def094c12a86f68feb1fd40d387f6953f03ac478458b8512162a54ec1f1045d2a6e1d68144952701d45494a9982da01240b74a9780c22a540118152952b00840304a4b84e6072a4f6c407149525be144858b0a7227b2477c96f11dd2a4e15d899a9523010c0934a8f8ade14b2546c02304252a2e15688ec951304240b64a59880e2962543c297047a0ad2542c54f057105ee0bd8a6e93cf0f744f34a6d837a09d2534c27f14d20ada04ec09d14d92a0e0f988ec92170ff4144890b029529c605e8a70936713341e289b2941303dc504490b921612b2540c4d7042129fe07880f700250cc6202833094fb0a6c1298997147529ee16c833494f323a40b14a7780ea266a53ac27304da0702539c27304da083a538c0bb00251cae24c872a94df07cc0094a4d880a0b645268386948301145204a6d8812056a535c31d063e070a26ac15709aa05620e0c905038209d2534c5510b4e28e226ac029014507d60fa827485bf0b7c26a845e94cf0a4452e4a65932e22da531c011024d168e18c85a3061d2986022819a86630b641984a5f82fe073a52ec1cd14b7081413a4a5981f6056a522c4071489295e29182b494ab12b407284c90719294e4738a518536058a527c295013a074227dc29309f529361f3833094970a4407d809d02b5292612782b8946f0a4c0ab4a1f8522060450ec1b90399129e25384a9088523e600288f89393105450f49bd8502272200bc1b3002d087e06f821e935b0a1450e499b851228da462c01f133513fe14a89ac89f7101c4de445788ae062227cc2a712b113ce27f84f309f613e4462438588b20e124c3c033130d062e019818a943b0fec50e4a4787e60a041e38423123e2862522c15702b2019c07c49d585120ff429985a7029627542564a4387ea03ac144814a948301040f34a3f881a0fcc2114a3d84a60ae2083c10702c128ee20a810d02c1273e0f281e900ce273a51cc27f138128de1fe814c843710240ac42198436099410c438580620e1251ac043127528ce02480c8946300b418c4a2f80ae035a30fc0ed01d6187a516c057062528ae01480ce945314bc16b4a27809603224cbc8e90569149e0298996802f00e400b405b85ae149c02d4a2588222812195c32b05ad288e236819c94430a6c15a4a1f821a057a50ec07d0299286e16882cd076128661f989c8942f0b7418c411b822a046c0094a15837e07a2509c2cb059e0cc2508c2ab083a04740b64a0f881a1e6a506c319062211ac4954a0b855604640b44a098132056a503c3e707ca0eca502c163126724cc21141eb84c208ca0f3c1eb04e2079a4c1c98303c9280e049815494030fc448949ff8096066a4fac9f50b5527f6259851293ab03944ea49fb832e09722cdc59b09592466049891883ff05f40ff49f984ca07fa4fbc3d706e927d62b8837493e7065c4ab49f18a3a10aa4f7c4c9095927b62d789be93d7100421449e9811a020c00949e787ca0cda4f2c2b30a1d26ce1fa85091366143a4f1c3e7066d278604a80d684030a0c10049df8806055a4ecc29513b127761af80e293b7069444d49d9880626b2100c2010a8a16ac28749d786b60ec24eac4c90421274e2c7833693a311fc28349cf8096004a4e6c09503a1272e1fa8912936f0ab44db49c981d2052a4e3c5a71225271610a82730399270e03a814e93830fd4266850e937f133425649bd81f6055a4ddc2a503d126e620185a0936f02e44ac49b5817207a24d9c51f0b55061622d8184936316ac4d7c51f0a1926b60488158935714cc29649a98546095c47143838706136a4d3c02f0305269622b81849347100c0ac49a188ae23ae01281868adb0124475437987b615b41bc499f883a05b21bfc04b06fd267614782be931b10740b7446788ae119a294c45d00662632224c45d00660b9a00bc461002e1124294805a931f00cc4c7499b88a20b5a4ccc1f10465265e23c819c932b07c415482329327) (ReplayFast.packedGroup 6 0x172e0008a748b8f000452245c38002273a253c001094d046e000811a81f3000407c45bd800227a22bcc0010af1141600085048887000431f43538002110a009c00100250bbe1a982ee89a70fd426945bb91ee08cc0cd45b38b6616ec38a84970e3116ee24f84990ec516ce3b2871b09361dd22d1c40f148d16563da875509461f2a2c6c245074900ce01989871326262a2b9c001010a24ca2acc00101161632296c8430fda04ac414452b849a094c3764217800e085a28dc4c115b5143619483251021141e15689b489d709fc4b444b1883a003a244c289029d069e152891083470a1444540098962069c0d189aa800300040048614889f0fd41ac80ed09a5110653b80d2834f225c0d388a6875f094c57842cb851a0eba0b8c0b902e1000600082cb0bf110ee15784338842145a165c3470c09003e05c800e800300042dd82cb0b8d0006000861a875f00740cf8984874f04dc41243a595d623a4510439d911603ac4494387874a0ad21b4c9c70b010d46202838e8667024406942cf89a223c2100c247099e09fc48982010b5e099452b42cb859e0b2c204809306650d2e0498a5886570dac41642eb8aaa2882168c4090126056a0afc28b02bd0b362048a0285831334108c27f13c9057e0f88257042104fe13f8a86823b239c0af40098012186a087c419076101fe153898c803f223c0e38808803b0a944a6400f855a05ba004c0010012003c20084030b7a125c2e1400f80fe0024214841900390026000801f00fe0b341658311061e26842e3800f00122764030401f80fe12cc21082cd0596043c18784bb10fa217c00f8a28821f0b34434833f0c090196156816c80c70a2c0f8825713a9007621d84330596121c2d140018002007408e806300ca182403fc427084a23ca032c11d003a0f3c30a4063886611041b484d70596133443f401d823a0edc1fe801d068e17a42c0813f079625bc2fd401d823a0ff400e858112de0eba00ec2cb0a66266c03a83350bf1000608e83fd05960c944b7838705a20ebc2c08533133601d419a834b023a0edc192896f070e0b441fe83af0afe16042d384ad089e0b2c299899b00ea0cd4195855d0b2a17b41e585ff0be2132c2c580e70b6614942958559003a160c28f83ad0ae60b04259835100021224031400180ee1254000851b021e0bac27083a680c70b2c299899b00ea0cd450c85d50ac604741db83fd059a174403f806300ca2a141a283db04760e6c1ce8ae7028a11ec51643af876e108c09f840f079617ea1c3c11d079e172c2f642d18c1217cc2028a12827f17fc211411d823a0e1c4b7860c823b0b2c166830f023a13ac2cc852d08f60c4402b85cd12de182412a82d101ca162c09f81470a7204241e085af0c1e12b450d84c907ba2b12168c2cd05960b441c6838909920f74283850d09be0f041d7860e8b97100450944eb859613aa08ec2cb023a18042c084eb8a66169c41785e9133612b403a8335099a17b208ec40b082217fc50d82cd09d604742e545ff881e10342ff460187fa17d61e384228bd314cc1a6c32913350d2e1a585e9069a18021a5c347069617d2417c5330b4e29542c5438785960b441ff8387071220ae26480e512150e1e16582d1070d0dbe0108a308447088c4b14315862a0aa4511436d851e2912195c44d06550dae1b6882b06d620ba1b6c36f06da21fa586c3ff085106c643681b110c92c2e2108512891312d42444a9581962a52177c03b06820bba195c01b06552c2621684e894530c942268a2906a92c1e14781529457008c5154b0581d614d44454b0388360a9c0b64b0181260cd21c3c3ff070d2bfe147822a95fb02540e746e789361b9a57dc10b053e081a1c5c3ff07920e2a569c3f30c4927d613c8ad2877b10341de842289a7272c26989f48097012c5114a19850228624e7c179139d15e6024857895e309f45784af992de1b4257bc299052e1d0a57ac2870a1d0536142814c95e7002c00180a695e30ac40a64aef8822103436a4aed88b20b9a575c29b14752ace0278592950b14cc4cd80750522074413989d491cb27544cd827311c9251e14d8946841f09bc134820e94f3004400380a294b7037408048c39566230a036c06d04e929661498a58938b1fac43681ad10c513ae1688441087613ac1d7489987e20fb43ca489191d20ada3fdc891113206943fd420d841a029a499c08f0025226e10982110522061a347c3f107e60fb434747f785222712103c411126605820dac29b14f106ae1038a5a835306a444b889b036a1fda0d4c1a90ffa06ac3fc41a9835a06a44534a6f91ce2a12482c90514de09d2574c439085a135a10dc09304350ace51c827f0565202e40581c71121058e4cb816295030a845124a0588220a6c502445b88b62a02573c3c70a151c4638882870e91298e0058a6295cb101c27f4ae385361b62570c98712d60cd256fc533133601d40e74add8782043429f8a3a956325ac4d381528f7f09d410e81e28f571eac3df87708f57133c3d5422b880e0562090c049024502fe05f812083f708ac0fd40c180822ac40604005800a000c06047cf804a018205fc011001a02fa0fdc0df098a07ea04ec29501391a2e074868a867306144b5818b134e0ce23d5c4cd0ed51ea60be885689e300b42784737853e1e1a1d4c43907511cd6002801102091cae39587ab0e6e))) (q (q (ReplayFast.packedGroup 6 0x10d40f34607801a000c082460587861ef2301c3c70f9117f604b801285930d7c164442b85ba0cd21bbc3770855147629988e485870a1c1d1417388060b0a0b0c16102e510ae0b0842a86ef058428e4179854a0a340dc89751309026e15682910372287c4c981f5013605e2169c2d306ed0e5614983948bef0ff44de45f385321d520bcc435150605e22f7c2990ec917ae56088708bcf103c3da45e387e61a4a11ec23d14c90dee1bd850e8bc30f1c1e8886a8bbf25c450c45dd878e2bea2ecc5bf0edd175e1e38a2486d30fc41b488248ba70f1c1f884148b930f1426689b1137d066e4ff819b009e16721cac4031346055c01482ab072a019c4ac45c584c208d21d1c9c1123a10f21a6c29b112222c20c2c183030a21f2164c0f30b3d0b1e298834c82c30e8c1e383a302c20fcc16482c70bae25b22dfc25715750ace2e6816e847f0a6c578421185360aca0b0c1610422184a04cc2a7083a08fc03f4089811202640094211878e08422dcc41d06b6101c0b585f912fa046a20ac369084508462df85c50422186211fc0c302d9084630883a30bc217241f885b91422177420e800f0ba60a742ef85e7082a08fc30584fb0bb2133c10845df9232177c2fb45e187e20b24163841112d9177e0b08613068e180a2ebc40f0c0515ee1b1811501e215ea2e8c5f30b9b02d4058801287331704155840702d205bc08983e50ab20e642cb45c1816a282a2dfc3a3081a186416482c707e225b22dbc3f1105a244a2daca3501a9165e07c897a871702d41c54575851e0a9c2e64519831a08621d1c1610c250e2e05880f905990b0e14a8935010e055c04b85d082c3058420d84dd0586186430583c508290de6276887e86e714cc53b434985b20dec2cb42c386f20f1430c84cd06920fdc16182c906e615c42d589be86930d242f3437b899229321bcc16108361374305416182c217221a4c1610b92171c2e242c591be05d20b0c6190aea0dec1d181610a22185c30183790c1617f41a485f682c30e2c2f381610a320fd416285be8a330b2416383db0a9e177a162c27f07fe20e453e85c082c3179c13f837b05920b1c20181610c7e18141fc82c50bc2043428c88390bdd14664f5871505b20f942db809312490b1620185b50bd6086c41c82930c0e16342eb416185360dec29e855102c2146409a813105860b142f14715880620e22efc2530a310e8e1bd82c9058e039442883a3112e14f431f860507f2177c13f85e18536094c38a45df8bc2224c2ef43a381ca0e2c1d1485186f60b0c162812f0256178e440885110f5146613f8a2087170b2416383fd05120f6c28c85310a9e169429e858b111626f428788b701ca13244478897021a04b451085e10716178a44bc1610536179a447c0e50bb2057c2ee485185fe1fba1bcc2c305920b1c1fa84cd06f117f64f583e5066115d620b8602882b0b0c16484cd07ea252c51c43a3937217121bdc3cd079e0dec30884150c160b24163863f0c310dee1e6837b082e10542fe437b8aea0edc30882c9058a04341d1437786ee0f541bd460f839206aa0e6c1b904d607dc0e689030056004a306c2270452281a302c2c7059214622cbc405121612b407285ad1526165a269c3c31396134c2d683d70a9610f2300c2950b63024448143998ab216c403942c186520b021cac41b04df04640b6422b87320e5442840ff802603fc0828087045507b613781ec8bf7214442a839510a5030e06185fa8ba3030c30045cf818618122e6c0c30c19171e061860e8ab3030c2ac4573818615ca000c0c300010db6061836c8b7b030c2e84119818604622bcc0c30b99129e06185c6886b030c253411b8186046a07cc0c301f10d4e06185bc82ef030c2bc417581860d4a009c013018705dc0ba84350976215c447886f06160c1443380c310d105de2e7817502ee2512061c33f0185224e19883e70b3d223e2e7817702ea215c43181a50fd522161ee816c90ff138c4384577878e15da402c29304350b06192880483a7074c0a9425184a20b0243ec987005e0e3241cc3cd124102fe0bf817a80db012403680be81870c9455484b5110901b6061816700d917ce0b5816907ba17ca400c0070006049a3dfca19123e18222e5c839025620022c6c2790b1915b61e4856c832709c42e5417382e6064a263c2a90f7d07e60fc84c690bf0fc438744518372293a1c3c387084500de228803685df0d04177482f883605b2175c27f048e0bac489482d923a0ef238cc719100514261e084e30a11016e13e805a904b10441e3881187e2108a21ec3c30bd910d621e8435090d202605c81e28eeb10044e9476585022b5a3b1c411082e1eda15cc1b505711c6e09a87ee8e33071c42b446b88d621720bcc1e902f2173238ac99702c11bb60f889f28c7f0fd428c461b855a2562100c0e50401081e08683bf040d185615680b902d1180615686008c1f0a3c20189a30c0a055a306c16f1532171a304c3bf147d181658185fb09f1155e20d85568c03106c4ac800102d914fe29f81608bff094c13f83a4856309f4129805b8562222a01bc019006e016a2fdc067005200022fcc16f0be709a40ac45f184c221922f6c3ed084504fe13f89c10aaa04fa2b6c41913010006000856c86db00041b6417b800205ea2eac001120917460008a7e8233000408c45cd800229c20e0c0010381) (ReplayFast.packedGroup 6 0x1a5443f867e807f005401a819107de0ef42c085a70a66162420683c709da21c4271874309c2176c3c5877f0b160c6c37a80e712da01ec1cd839f031e02b402c803e83230d1c3da417f8c2e21fc35d40798f0a2bec36a4035802a00d403c83ef028e0ef42c085330b6226a44bd41478f9a127c3994035802a051c01a80798d2a1a1434f85b712e100d615583ef078e17a43cd8a0f0bca1e843a583bd0b6e0a2416385810ebe14cc2d38adf03e20a4428e899b0b16143c0bf82750412039c19184cb0df606ec4b6811906ae14143c7803500f21384174847d0322129423245e9935217a42f3c40d0bcd17a61e383ef148e108c3bc85810a662b7c4cd8acb00ea0b020a3c3ef002a051c34a86730c2e19920a3c01515de0fbc2f486df078e1b0c5238423051a1adc0a385808bd3005457783ef078e108c2c085e90f9a1d6430bc2a1040d051e12b851c802b216c00a84b1028d0e1e1e3829b04a60fcc1c3414780ee051c3c686c90536185a42dc1470c9501de0a3864b002a12c40a380768f3f126c3cf4147828e184236dc40f0f1d051e0a3841d001e0052354c9690e5d15d6354849f0db513de15484f6828f15d4036894c81a3051c02b80d08d5712fc355475d816602dc00947298e52127c3d045f58a661a143d089bd12120a443af45b983b614aa2d8c5b90d0915d62ba84328a57095429545758b6215d20b0c1b902c116fe1478aff11b615622d8c5bf002a0fbc20885f50afe160447385a7116e16c43c58913093e1d7444887208b630a3c1f789a90b622ac44ac870f0ef21cf41e3817d10b60f2c3e384db09a221824acc49f12261c72448c0911121247e2bf858111ce14cc45b891e924b0f1c49245bf8b7e256434f45bf92b21b7c00a895908220fbc2fa85810a6626f42bf88e7116e1e2c2df87788beb0fbc2fa497b937a26b438e4971935219e2447ca151117034c06a8021014d1e8e4d8891281ef0a3c07b4633868e1a222ebc2bd04e903de07b888a8aeb0d1c36545419352181c0b081bb0192034a24ac49f0fa9042e08582430a7d112e1a3877e83ab0d1c3dd4161851e02440e840158c660054325414187e61a1a03bc57b078e1b24208888f084616043d885a7140226a43b340158c661ec4319874d12e210cc31985d7054e1074508816d00fe042408a80ab0b9a00543d1840f036e0a1c1f883c70efa108c1d1829d048615fc2c085830f4a150429985a7075a15d457a81410d0e112c265849501ce05340ea807702c125c64b886330f6125c6319874d086618cc2eb82a7083a05b403f81150b9a017c06b808d0e59175e31986c907e218cc15085d70f4518ce319834712d3127c3dd4633868e25a4036863292d325a41a3874e92d310cc1a387bb12d20d1c3974969868e0fbc4b489590122034c1e380ab15021b2a4b4c2a7083a01fc54c816d0162045408d835312c7017c06b4959878e0d1c365834707de104421185810bd21a224a6c659093e18da4a5c6df093e1ab2389c759093e1c4a499c6df12261ada492cafb0f15123e24783208257209c09588409243125c24d86aa923f19fc4d68720923b1a244588664891f123c13a46eb8e862bec35a46178f62185c3644037834a00da227c2550dd50eee1dd844e920b01b4329404180822a52448c98503720a9414688908a13090c284490385320a6c35a48f7853218e230bc411097f0fc425f45d786ee1d321c3c411070d12fe13f8576893b0fcc1c3c27d070d124e2f4855086ef02bc2eb41d783ae0d0c0ea407b895a12fc03cc99b00f601e4249849d06ed17e620786ca8ba3024452c41bd837606f419045b9935a1ca22bdc3f10f610ade14c82b6880f046c0b6416b880e10742dc808b0bf103de20e857b01ee022c04085cd023605aa07bc41d0af603dc2e8811b0b9a185a07bc29301ee054a474c73b092e1cf230bc16f04e2185c2fc41a9835218c22eec1b911d101b6219806d0bba28442df88f68bbb10cc03682a503720a342ee8a5d15751776219806d04ba2612269c6390c5a02bc326406d8866134c03689a9078e19641f885dc80db01b4269c4d311ef18b4479c65906d219022eec62d15f61912269c43309a610742ba86590c822b2431244d38866134c47989a90c9e177431648f389a601b6219828d083a0a9c03f8a1102da0afc0368a6691ab13cc46a4887910e0e2403045dd8bba1912478c1b9044523a60cb81cd04e9225e00e821d112d23961f88afa912f0a940dc828d04e922460d581ca87570f741d54045808a0182282c27301c61412447c6c915f61df2445c2a71422097415f46eb848609343754389804e008c1c448878086011c4eb487b89ca05d20fcc36109ca07e2036c27300d91fbe56781d086e3009c576412982521f643f6813b0fdd0cae195888706e221ea440c43d123e290a16fc30f004e0c5a0c0c181090a0b7a43ec3f10d3d20ae55a882b15711a0e1f883f30d0521461f9869e8c7b09fc13e869e8c3f187c31080e90c79115618b831108aa0b9a416c29b13e901be245806f06411d6e12982430eb5047e08f811700251d963588a390d651d6e126875a8de7090c37944d38ca2190407686590ca2134c320469383e208e2327c3f107da193a31fc4cd06e9186607684d28c2f0f8403945fd810e17f22bcc41d055a05bc0b681150af1184e17a83108c23192c1a3864c8c17)) (q (ReplayFast.packedGroup 6 0xa761f883f30cc50a6e1488905139a025428f427187e2178a120c3f107da1b3a105c2910a3a204201ac73f028a00d41e381410c722464145867307e61ad42088afb08461604105874282bf04341e3815e81a3134c5124035828a18e40a0803501a209c435a40d18526024c168834b01ca0f1c120829b0822094c25f875107da17b4502858301560eb406842418d661ac43b283f104fe13342d583a30ae227da01ac6af006a0f1c3a488250b0215bc2d382410cde26fc2ed874684831d2414982d1069603943a38241099a0b4c4c8427188220a6c1c384bf0ce1090635784110481099e1f884ea84831d1c3a487110745031606284d31029082e0f8825713aa1d6201ac0350e8905160a2824104161cfc0a089a90b760a9c3194241828a18e2105c14508761d2a0f7c439159905160a2824103de19e43b7840d0ef2050430488810b02176c3b641ef841607bc153841d0c520052120c20b0c7e07ba067c399071603cc0b48a91019d00c601884068417051432041ef828a10ec3af41d788fe075a0dbc3e7036d075e27182410a32152428541b7880a0b641c7418d89c619120a2c43b028a1024321863b02820f1c15386690d120a2c210869f13520afc33f819b053a06340db85fd15fa09c4348820b07a2133444e41b78cda06dc14381d70a86169c13389c103de1a44326c9f10661190e31d863f9232050231dc141100a1a12204c14508761022302c3f107da13ec3ca44098812191a03bc5f500ed10260a084090a6e1892204c141051610242fa86248813050432983bf0c0a189420485a101ca18dc32c864f0ca20a1c1ac89491381181627d86248beb10242d0809902b1051630285f50876051223ec40506620b6453d83e708fa0e3a319c41d0c5301fc0b68a99016204542f5c5730bcb150406b4145828a050420783f30f420f1c44084230bca1e5a0a2c2a70516050420783f3057e08ec2f583c70846160c1d68629083a05b454c8109022a05142b98a2e8c5310842f045eb854e26a40a084050bd610740b68a99022a0b8a2f5c14107e613b443886290bd61f32314c1410c1216042ed861189c61e2a302c43b0f1e26a43bf819b0e06063443145fd812a29ea2fac64d0282196420788810ca20fcc2f5c3c70bd3108c2f2c5810bb714cc2ecc99b00ea29ea2dec7bb0ca620ac4b787b28b7713b4438874309c61d52047c08f01ad15de1f685768b6b103c34445b1816a17342b9842a8a0b1eec25187d484e30a444e6850504e206ec203451d8a3a16022cbca2b12c9162e04980d282d70e2c0b5426f855609ba2bdc049127a28ca2a3c0510245150602f805d002514d606c89508a3f06ec284c0d701a601740644505811a297a270c5bb045d0e7613e839c85c715cc17144cb8556170426581688677062c19a40cd92d60cec06644a988fe092c25444cb822615cc06944a9914e269444642978782180a11ec2970479129e27685eb0f0d0b8e19a833705c60c7c00944a592ee08e20cec19d047111f607289c286b30d6431f4473883613720ffc24b03fd101e20e840688cb09b40df84d481e30a4c51b80f10ab2056210ac1f104290d1e13084f704bd0b2e1658954853f17f449a421988ca26f20afc15f07aa2bea0d6ca79157a048a0a0c0350af605020afc29f09c6041a0a0c141006a00540af87a70f620ef42c085a70b6e28e43b384fb0f49057e01a878d0f62005401a87a7077a160c28f815f0ece050427d87a5099a14244d4877c82bf005401a85b70f4d050601a8141002a00d40af83470f4d057e01a8141006a11cc23e878d0d0e0ef42c1851f075a16042d385330afe151c1df87b10b1612b407284c902be1df408884e30486051410c850b035a1c0223ec3bd0b0214cc34389bd0ecd11ce00a80350f4d1196074853482b716f40ad43998b820e6405884a70b2e03e4135808b0ab204644ee444b837e222a1f7c29913e90e6e088810d0c510de6126863a86af240c4fa4347881a0efc21185890a4628f201ac43b00690c8e49c810485d305b41558642806b00d430842c789c61bd20eac65306f2191201ac03516150646153809109fe2c1c1ee8a99127605b201fc0b9007d063e1bc867e807f0aac0b7816907ba00fa0bfc5b50b4105e63b483bb0f6502b605c84730c2900fe2e083990226156425780cd0046055201ac015006a00fc05686010e5102b605680b9001e18541ee85a1122e03642ac80e780860352056c2a5133a08ec0b083ef15de02b41df84230afe160c47383ad129604344e481450156015c06a40ad82c2051a01fc4210a2e00d400a803f032202b4276887109c6112a056c4210b8216fc2f040598046035a01fc3ef08422bbc01f83bf084616042d38059015a13b40bf86ea815b0fbc4d489330c2e1c4a02ccae500b20f44092884500f7044408686ba807f0fbc01f814680f3127c3e6403f95ca00fc02cc091160e2b942a040358c6600d41f7801500b20ab405c8079141e0f1c21185810a6626f42d8875f037224c450f829103ea10d203cc059006a018c1a386a880c7185405c82ad003a24c40bc804f095225ca02cc03507de00545778059078e108c2c085330bea16c202cc01515de016430485810a6626b41f78079129625ec39e8063123d01e6146890903a9016600a8aef07de0f1c52385d900f100fe3028078806b005401a84ed007e) (ReplayFast.packedGroup 6 0x101a057c035080e027435b83ed087a16042c485330a4626f41ab86650c7e1b0a01ac0af006a05043ac86190ea603bc339840910561d52077c0af080e00d420881410c7e1d2c2c683570eaa154c2a5843d05921d4a057c16307e2101c04e81410746068c05780ef10561dba077c28907e228640748539020e16bc1db837a815f03bc05785df1161068e20383a30282058c1f8809d05420ddc33c8695123a0a0c1e581a286ef0b440a042a1813a058c1f88369015f0a84057876c82c7058c1f982a1082202741bb8a470ed103be3d98769078603ba0b1c69f080e05040b182d1812629ea0b1c4070c7e0a8404e82d102c61db41f680af8786289405787688593024c16441638542104413c8357048a154c0b1854b015e10f43d94407880e18b2204c0350f7e19ca203c09d11e50fde13c857687d7037408242c992860c7c55c83cb05b20b242a0861301f10906120869487bf010c09143d592d6269c0aa43bf854e267a1dec4e30ef50e8e1d183d502820ef41ef8919077e10341f884230afe239c00a875f002a2bac35b43df87460efc20683bd07e2108c2c08015028219e42ed88810ed90f560a083a3028a005405c8393077e10341de83f10846160429980d314ee19e21dec3a3002a1de21d3c0150ebd0e8e2db83a2819f086c13482cd0126033a1d1c7bf028210cc48c869e872702e42c5438f816a039c2ce438b853227d42aa8a0085c7101417143878552260a1acc3f506b10dce1fb8a9e80ef0a3c03b41fd851e17d204ec1fd01390b0e33984a30d1103be14083ed01de041e208810708450ade26787c6853b133c26887c68537127c3cf428789321ec2138c4b10edd095e12589d08483138c33f415f83261242039c07302bd082e474872c840f012455b41ab882217e20a6c0b901a9005600a81fd013a06e421088e10a2e06e415281ab157500560a0801508650216342896f0f2d00561e389a9010a0fc400a8411084616042d3814d041603ec55c8439040e098c28784c9036e0cc2105c3f115f610443c182c30e4100560a68919002a18b20a6c3c70299068e29d837a829b26a404281a3029a10441f884230b0214cc57d85d90cfd053620883f1084616042d3828b029a07c412b89d508122ab4348414d88220fc457d814d11021e0a0a6c41107e2108c2c085a715f619ec266814c83470f1c04281a307e200541058aef0482108a105c08507e200542fc84230b02169c00a80850cca1ab41c584ac834700542034085810a05a648c8658810b26a4042869f07e62492042c0150dbd01ce0df80b3063e0214039415f8a82035406b80b70ae5053634781a315f62bd4335414b91be12aa090c94f0241041e0a5858081eb0f7c4f1409b80c21f3c54640158282108400a806d9352145a00ac4210a2e2c2c0fe809d00da0ab414582bf047603d405c84fb013600544ae8a7a802b01b400a839305b207f404e82ad10020eac0b640f5802a0e4c27d81fd013a2c2c04d840d055a05bc0b483e307ca042407a80d500ae28d42cf83b7020e28fc43e8422820f2a6c2c140f58726298c40084fb013e250a036c421002a0e4c2f04015802a10cc0fe809d0ca602e4007863f081609c43e68695083a108c06983730b01005600a806d03fa02740af80bb017a03d2036c1fd013a10cc258806d002a0a2c03b868f020e103c14d83c708461604299814d00ea10ac2bc414d9336053431a4107878e1a3c1c384230b7a16d207ac3cb1572041c07a801282bf01fc219410786b624ba068c3a70fc90276068820b006a05140a083bf013a185c1f883f302be0a8c083829d0d3e27b4143429d87da0fcc1f585a10d21057e04e829d09f6185c1f9815f0cfd0a7630b83ed02be1e0a143c1f105460a2c326409d8282027427d829d077a1b7c120c5810bb6199204ec141077e09041de85810ade1b7c20684070da20e8c1ac828701ca0274356420b81a200d40a2838f0532082c30b8a3b11ce153c524885e84170e3c14c840d041613ec14e83bd0b12148c52484bf0d41082e1c78299077e05042068241077a16042c485330a46292415b853707aa1b3c105865e87ab2a9432d42b7871e0adc14c840d0d550e3e1c786170c0a1a0a1c7c1410d820fc41de85810a66169c1c783d50d7a27b432e8289095a132423e43d5881a220429b865c871f0fc41de85810b4e14cc0a086a515ea0a1c264838f09f611f432e438f850e10341d186bc820f0394150840d0726185c08683d50a7e041c11d84df13322acc49f40d1806a051421980d10876127420e838e893b09c433081410da62bbc44086cd083a17a221dc43301a218fc32944399232194a20ec4210c05102639e866d11021cc214dc6230c420b0c30e40d1806a10cc14d801501a224641e3838f854210441c783f1144a108c57d80af0b0210243bf438f90a20a841c78a248347104434784230b0214cc57d87810e3e068c33e4409851607c412b89d50d110e3e05787ba870f160429987b30d12068c39740d1802a034432c8ab9105603ec31240d1870e00d41508145078e034214dc433028a0e3c00a89190535101e57c866485370f1c00a829d0dbe101c14d86ac880f17e421185810b4e2bd41c5c4c90bf20a1c1d1838b00290e3e0a2862c87172ad4368420b893a08ec105438787e20fb43e342d380ce004a168c89905420f1c51280af0f1d)))) (q (q (ReplayFast.packedGroup 6 0x9461fa82508097149c0258316850f1734196427d87c2163a10fc1a10d01082e3bb80ed0d1906861578514820b0d6c1b1810482f3128c3bf40df877a1e6a046c7b502f21eea01ccb03011a068401c811301be16c427c41a1811a12cc41c8401011500e6046803901bf12cc045403989f22c0c05a8127136e12cc06381090072106c200821b076e037c25181a10b29037e06f82a711ea27c414582bd089e22a20ebca0d033b00b406b408d88360234214819d012a035c184833483431c0c0eb877e833b0a9c1468b0309f202d415f8839043e29b420d80b10642067447a8352833b035c47a8540811b0a9c14682bf047611cc27c80b1007a2c0c2008427011a01042a08115033a073c22481a0833b1e943808687033a1ec20d0c50d078a0f043de408d884e1004153828d057e11cc27c80b51606035c1a9808d0b9e037c08a811304ea283412e81c915da1fda01cc473034226dc01c84970e99067623f85c88073082c01c819d007a26dc0758672841726dc3a94039936e1d3c0ce803d136e19cc20081a1136e12cc4df84cd007216ac2b883731072165201cc1a105120fd410d83b7033a13e40558b03021226fc26685a50b5616b42b183ad0ae20aec1b983751546053c1ec83d700ea0d1410582430b92050c01c82f0841713e40588b03136e0a0c3a081130bc9070e13e8b04834326dc3ac419d896614520c8c87908a621d20bfc17d02c504ee19883e509b903de29687e1026e2082068c0f701a204f409d87d681ef1f8c42981391045022e105808b09360a1a045c4950f5d020649086a709321b1a02cc5750d8900fe08681110d7100f62e3803101ee171c018803f00b200f42ce4059807a276c1ee817e807b064405c80b506da171c1e88297007900fe153828f007e054c0ac83dd13b605b402c8176807f170401f82a7011615640488081023210ac0fb81c3087e10dc274819c807b16fc15389190b8e0a3c0a084ed0866022c2ac80810856070c246842f086e236417381a11256234444f88d3064a0cfc01e443382a6056449d888488570a9c147842b02da037c13a442b854e0a3c1ee89390b4102fe14882750baa02fc046826b1495108e0a48ad4801f003c3454421801e129a177c00f05dd10760078a28882b003c3d54411801e2b8a207c00f0e6d1036007872a8817003c5574409801e1bda01ec00f00790d3e007834e880f003c34b4355801e0d521fbc00f0f210fce00787c087e3003c3e443ef801e1c5a1f6c00f0ec10f1e007876a8787003c3b843a7801e1bba1d1c00f0dc50e4e00787068717003c33a4377801e199a1b4c00f0df90d6600786d686af003c3e842c9801e1eb20e9c003001a074c29042a1862e0c4c1e7844885070f3420c89ea850310d40c981e882170f14085427984fe093c510427184d22622133c8730fda04cc4214245880628da10dc401119d086602684708403003c34c41fd801e1dcc3e989cb0f81072e3b18a50835706ac46a84f3119213f446e41ab899213d427988d70a06232a0d1c00f0fa5063e007870882e3003c36c416b801e1ce20b4c3b912920d620b1c00f0ee5057600787868283003c56141078932125c39140ef801e1d5a04ec00f0f6d01de007879c8063003c32a401583720a4454580bf0395003e00a8031001e02741d1827100ee03bc04e81410746003c35b876f08222204415876c81df003c3bc407780ee003c33c409d8c82003e1e38107013a03bc018815d07e6286429985810846102c00781aa82bb01dc01886650962063c34a4107813a01dc083867f11ca1a7a083c3f3050203a40834145812a245204ec09d05020fcc0778031143203a429981070b02108c20785e702e21b2a077c09d1592196204ec0770d3e01dc2da85d280ef0f1c04e814100620e4c00a807701de1de413386b681df027431f8077074d027603b80150c8101de0188141013a0e4c0a2807701de16dc32983f10282080455c40ef828200c404e83930cb10276077814102ba0e8c04e814482bb03bc3164145828200c40ae83930289057607786df0c321b420a2c6510c321962077c0ef02820b4400a88f281df104403b824504f228842a9854b087a05740b187c680ef03bc0a2863f0b6e194c03b83f103560f1c20a416386d21b420a2c03101de191c0a0839306d21b0a077c6590c7e1e82057c1b90552250421a8035855217744884031815e00c401a81450ce6168c3a740af815e0e8c07740af828200c401a875501de05ac05740ef806218e2057c031006a05143ac86190ea500c601a8145015e050401880ef02c605a41d18ac9071e1a541df811505c505a60a086250f7e20ac3294163806a051430c8ac90d2103be0188035028a02bc30c83f101de058c1d1838b02821a14415879a82c71e5c2f78690806300d40a280af028200c40fe85b7087100c60578141006a051401880cf0716191a018c035028a02bc30c81410ca2086c16688f9074609a458080310f7902be01a80af054e058c1f98035028a09341e38a470432102c54441638d3e02bc0b48140815f00d40a280af02c60fbc2a8853314321a7a0b1c035028a1a1436d8a4681df2b4c07740af815e050401a8659019f05ac06740ef8c4a17bc32340af806a05143dd840f0f421f1c14c83f6813b0b2436a4035806a06ac04e86b7015e291c33240af806a06ac05786d106ee) (q (ReplayFast.packedGroup 6 0xcfc1a0881e83ff0aa40dc8aa083f70a4450f80ae83df058c26781a2813f06fc0dc809e83bb131427441d989c61e2201dc03b06820bb42af834e83a70f0443541cd90ee1fcc0988846838b03ac0b441c18bf6070445e83a1118d07061cb822a836f03441c2831880d329ac034833682d305a44e041b184e224c20d5c36b0655069e0e3880c833f0a540e94189837211920c1c41903f5006600c841c807300e44fe4023880615f401184ae82df071419d88068103123c1f44059810201620b2c1f909ca130c503831f023d04b64a9883881eb03d44f3833707660c7443d412384a60de207bc0431522161409140d181a204b407b41458b7202e2097c14510d9034606885cb025e04cc3ee41618d7e04343cc41358342037a096c12d026a04c43ef415b83421e4a0a6c1a10df1050635f879904c62b72066c471154e24aa05cc25506d902b6028847080c726dc258815b019a0504276806307a20a5c4594063829a02b411d89b713fa056c06681a3096202e41ab814100c600f4156816f07c6185451a8a631116167c16c83b706a213242cd8200815b26dc0ad80cd055a0afc13680ac82b726dc28b414f864a203a0a5c29302b5051625b886e82770d04441400f801e0e041c540b381661dda056c2a5015901c60388274823b1d8c11e4117899a0ee42cd403f807e1f2a073c431161102ce26784d10f850076059811d0a22007408b80e715921a7208ec0b302ca0076073801d135212cc08e813b045208840a281a7004a1cf43d4870e8277047407389a9130a0d6208ec11701ce007426f84cf023a04ec12b85990b4e23f424b868682772b24334411d81ce133c25980b3003a26a41418587027611a40f7811c827712cc09d4145854a11bc486890f057a070209dc56109d210c4243811d916a12dc45c4117830602ca073c9a9022e039c48c81610b65039e0738970822f144405940e7803a039c11480b31352045c14281c50476137c3bc86f11366127c3b6876706722514231846909d210c42888978822f26a408b81b90e39045e0598511003a039c11482a503ca11bc11089a90e3a12ac1468a6c81cf26a44c2871d135202cc288877709321de2059c9a902c602cc0d1820111fa16b415d85f7040103360598513003a0a941258ad10c2a08b440440b38322068a01ac24d04aa0e9a00ec035003a068a01ac03502ca00d43878035135202cc01287790f521cf2059c14b054a12cc4d4828d11e22444444890d128a06244e24035828a26a40a581ff019a2b242598149006a0f3c1a480b3122a16ca066c14513522b24288877681670f3c15e84dd08320f8c09d83ff135202cc50680d5159600b40338a1d014d02ce1c480cb059609240534035816e039c119401d803a00d405b80ab029605140a481ff0a26092c4d482a904e606e40ec81dd047204240598405047612f423d82e301b20d7c08b841f07d206dc26484ad112616ac1db89ae81670e8c2fb81b10a621d8c08e403582960af4154897502960af41548941006a088c0f24035829605140ff8513003a02dc05982bd006a26a415481e1097610d411c802503ee1d7417182e5035627bc22f4035855200d40f081cd047100760a588971352052c066814503fe144c00e83d7043a08cc0a482a9057a053c0cf888e83570ff42d682bb137a0e8a0cfc2bd033e03520a7c3d707fa0a2415480d301aa01d42b9835f05b2156c07180e5029e14e42d784ad06f61324186835d08be110c25e401d829226a4113801d03ce033425d89450355092e05c824b00c6132c225426581d2058a125c2a9017216741138808849306fc26341ff828a26a426d8149020607fc564876c83ff13340758836828b07fc28882490d3a12643368497028a1a1a124c1ff0307144448c8161011500960c1896b004a035a119c14b135227ec05b83d683ff08040c8c161123205f60b5849f0591052e4d482a9133a26140a5866d02fa080428884990d3905f620386770a220d6434d414b8322052c0d181658a221f520a5c1910492052c280826d137602ac154826b046604242838277130a05f40b884cf11fa16942d588e70a8a059413281fe82cb1d8c0b241ff831e07fc0b5417d8a221ee4386873b0dba05f41258417099e23f42d285ab11ce15144fc8164832326a44c2824906b2126425986e908fe133c125819086b31cf4387817d095109264d487791352261438e89a9049214441bb42499352058a0d8cac906b1052e154899d13521404135828d046208cc0cc81e1019a0da40a58597035606c412483c307de0dde24c87768493092442c882902fa03a433641b1819a12ec0d8885683570e4c1bb8ac9074d052e288840101aa243c48688890296136418481aa86d3140414683690a22022a1ecc3d907ba1b9c37f43dd8932125c37043d98f5e1b9424f870a86d31404146840d0a020a34154826b0462078425984bb06d2035412a88a710362294177830311450e8e1e183ef093e0fb21b4c3930746127c1b443d785521292193c327088e14bc1aa420b8eee03a410543c7896a21ba1dec4db0206187c2b5883a83f70f242b681fb13ad0a6603b829901dd0e0607583c686eb14143ac435384c20d4a1b9c25504a61bea1b6c2530de50d4e295852c868b1a4c2e2421585220852115c22b11810cc61c08aec85e313b443882c7858e1c1209ec13d1089) (ReplayFast.packedGroup 6 0x73c00f863682eb0fa411b80e101ef03dc2e683de82270aac08982b282bf05d421a815e806f00dc1928866838f0d5429788c48383073c16087190e59051e0488900801f051c007407980f2003a078c0f1001d06ee131800e8367092400741ab8506003a011c023001d03de07b800e835316a400741a3872a003a0cfc287001d04b6096800e833b09f4007419188e6003a0c7c82f001d0636122800e8307086c007417f93d6003a0bec839001d05ce3ba800e82e3155c007416b8c36003a0b1cb0d001d05764dc800e82b32c0c007415789f2003a0aac9d9001d04c6196800e823b118c0074119919e003a08ac4dd001d043e20c800e821710940074105879e003a07fc3ff001d03f620d800e81df144400740db8852003a06cc427001d0276201800e81231004007407f8606086406a4077897221b2027c85d1252079a01bc85710ce1fac01b8862807b009c189403587d20df41f54003801e100c14a8157001e013c14a81b900060aa449c829e8007003c01a826102e6000c0278593007a25cc3ad800f08ee276403f404f801e276404e8607006a00f40cb875b04b2014c0018173079e021a001c00f052a100c0ab800f007a01dc0018053009e181c08283c9021d01de007829f001e00f401a89d9001a2b1c1b180db01b202444b982a903d608a41e680768123003c20c847708f20ed203fc07f0ca500f600789d9007a00d412d8091052a06e43f781a88123003c07783cd001e05cc01e89d9024a00d4329825b0eb60242077c00f052a03a401e803513b205cc12c8a97008e1d6c04340e98e2a003a04ec00f052a277a04cc3cd001d025e092809189da01fa043c653024a13b40e0407f831a0e6c42a407d8542003a01ec00f052a100c01e815680ef01f4074403d801e00f404b8934807b00d4130800f052a100c0ac808703720aa44a081e503c6000411a822f03ee088c07f804d030624da01ac00f13b2196400789d90a6e192c2888031892e195a007c03d006a068c007817102ba103c03b82010062246416483f9001e05c404e876300fe03bc458853d0b4e244c0be81630ba202441f98b0701ca042a03fc191006101de01e800f02e2057403b853d0ec622da03bc035034614cc2d3899b11fa01d40b1828b00ee07444c981bb0062003c284407782d605f4299899b00ea0cd40e3898710ad00f601e89a9013200f403f828f1562058c0c787a902d500f601e807680ff00f403b89a90a2e01fc04cc20103de099448581a280ff0a34018801d001e0244572833302a6067c39a80c8807b0abc04e807f01de003c0b881a304fe04c4018818f049e0ad42a788e7039602ac04c86010079026609881a304fe063c12782b50aa2169c0be80fd013205fc08c81fc81fb003c0b88131034609fc0c7824f056a153c47381cb015600f204cc13100620d2c12883f280ff003c0b881a31162239c2a78279031d00f60d182010062110429985510262068c13f8409056900d60d1800f00ee05c40ae827f0239004e19283291025003e01a8013001e0f2c210403580260edc01a800f0346091c2108201051200f447183bf0476042458283f2807b00c40d182470402018c14c8409042609c2009c03d01fa00c40aa800f084201fc058838f077e045400980270a82035c04c81ab07e500f607e8155007a08040d184c9121603ac1f940fd806205540078035084201fc058838f077e04540098027007a08040d180fd071a132425685ad0576266c03a8962804f009c0ce415582aa003c12f4155806a238c28b4035801e00d412e8864827b05540ab82950fd104c6208800f0815046619c885681d31f8438d8266819f013448d407d80ae099c098813c80db1924311807d0c69003e0188517135228440078399040201b411d818f0232068c0b1828907fa03a41f882c903de02741e0831b1226166c20980cf0b4a16ac1ed83ad0a8a0e7c10181b3028504664d485c1001e0e6410084cb0162095c2e6826f023207dc1f289dd01ca09ac06b807503460ff424485390b5e07bc256426b8196250a12bc0070bd501b603185c10556241c15f826b034605f426580b104ae1382007c06d02922844007427192de0fda131c2ab0b82132c41780b104af044c2f542498126035c18489608427016c1f9400f882a0f4414b800e8103084c1b8812880e301c40404149848e09241ca8149007a092e05c8864829309241ca8148849300f41308865007a14aa0bfc16b02fe063a123c03d0a2d052601e825e828f13e428a40cf899e1e8a03cc40309fe1ccc0a3807909361e9a03cc07912321e840a3840309fe033a0a3c0790f9614443cd40cf89321c9203cc149019e1b5403185f30f9a01e453487bc819f033c2c587a7080613fc0a340cf819e1dbc41680cf0ede02ac20184ff0e6609ec2a7855111ce169c52883d311f61f32067c40309fe1ccc07880b70eaa0d343da40798d2a2b9427d87f100f21f343b780cf0b161e9c1fc82ea819f02ac1238a2105d6153c1e98a5280f301e406786d480f32b9439980790f4d08f61a1833f102d03c620180f08473094c5378aea84670be4494823080e301c41f4422d863214d4094422b89da21c43fa82c683b307643e5414f8652053a083c7a1020e1c9c24c829b0f5d06d60da8946801f136c0078103107d089e2bd80d4844706e415481db0645088613484a0843b))) (q (q (ReplayFast.packedGroup 6 0x90430883fd001201d41d74009800e003c02c81ab00c6035c00482c68027001c00881ab001e0164276814900c606444388af704820ac43de4011800e06ac007805909da018c00880c701de050a008c007001e01640d5814900c60644008801301de00e401a81130b2a0dd43e280af022d004e00381ab001e01640a94011800e06ac007805909da004406f80b904be2332008c0070356003c02c84ed01de00e403c400f80be023a003c0630022001c07780c6800f001c008803901de1c32003c01110de003c0038013013200fc00e401380560044009803902ae018c0c880ef00961fec1e287c4801f0044015801302ae02c40ac800f00c6016408d819b01de036408387fa805700440ab80b10072056402f80ef00b2046c013c1d909da21c2009c0d702ae02c41c782a702b205240c8802b0892046c0538a0d003a183c4834011801e036400885c100b2284402f81d68023097c125400f823200740078027029203f41f480e10091003e01380070022052400780d7014e0a4406a805903e605f407e83e7064201bc0de807111c210dc153816701c6217405c8515039a023419f88a2801f009c0038059002204640be8149061a0c2401e8321091613bc00784bd025e032c0ec80130f5d00f60a4803d0093001c02c81f3032203f40c7815904d2097c1f48a5b06ca116a01ec119000e03f40ba402782fa009c02f80f6804f012404684b302fa035406b80b5004e173401580cd007a01cc437885703160cfc457404982fa145401fc15913520e3c09340219342261c1884017802e0264024845d00f9003e06980d500420c34007801101ee0174077803e80bb035418684bd0a29003e06a830d097a034c06a8021014e1504082830d076e017402b801d025e0a440bd800f06ca038406e813108b608ec072803f81d60072007c0d5061a042c06c83e9064210fc21b84e9001e00fc28a40e3840a082407140ed811a087407688be81d700fc4d484ec81cb056c10f80eb073a058206dc0070042008a057c2430f11020e0f08a2680d303bc36186df04fe020c332809d02fa01a405786d1077605a435b80e5031902be36f80830cca055435682d1093e1b22041c96f0da20d24364849312de1b4456486b706921b2424f86ad03020a4413f8253150e0ad435d89031326020c05740a388da0aa414081f903d209b41398931142a036c04e80ff0122136c445820d0145016607e805881d7056c10f81c3160a03ac0a040f781ee067a004c0ef012204640dd830d0612298412f8991001204cc475842d12b50496185813e807f007409789a903b200fc092884e827f120c242813e82bf0b74010833482a713b40a1c0df10e1021604287a0826f0bfc1818136827f02441624137875605fa099c09111bd04ae44483c682472104099886a810311240404027804e1732089c59509c607640bc8742811b1eec08980ef024604ac08981910f6a09fc3d9808d027e07143bf81a30d11044e095811d0f761ecc129813f022628443bf412b81de1e3a091c7b50f1e1eec2ff86ca82271ecc10886ca820f0f042ca40bf86c2057a051c1b10e3218da04ac93103d2285413680a302a501ce25d888880930264024802d00e6116416d80950186035204ac125031a08540538af31279012601680fd01aa019c02480c30b9a03c4070832f014e0cc43fb4073842e0414173810b044e01cc070832e80fb041406b8217017e025403e40bf824a07c410b80510a8e03c42c98011012a029c0e480bf044a226c574892a812b02540c3410382460ef2076c3431039024e22483c1039e024a059c1cf1326115a036c64b0c6e127c03686230c561e841fd823e8127202c31b408b89da11bc27484c5045d01e60ec887080d301e432940598556044c0b6403585861a72014c8070c6d009619a81c0803b041400b830d003a136c01284b91169009614e8028803b005c1848105003a036407784db04c214ac01288ab00531db42668778804b14ac13084db004a03b4268883b1176040c19281c702aa0f5444a402589b60adc45d844d064a0d5429782d4803b1ddc1268105076e026400b8057005202cc26d830900ba009412e801d0f5e022c0aa810304160c9441e401d803a0a8c04883351322237c2b9806903ee175a012c8bb03160c9444a87af13220092014c2610a56056c01a81a100520fd43d0403582b60524211821e80531ddc0ad80ed03421e640b08143151e0b3a00bc1370132041406b80d5006a005c081802902ee027403c8155012605241ea810710ae0f6402c81a5021a21241bf84b51095041e082810302920e0c0598059021a213200bc035026e041409581070416006441882fb060e2b2c4348835002e215a095c12b04c205762958864825700d406b80d500ce026401c812b024a00745194035826e041401a81cb03a205741e3888903650746130852b0ff1072e083820b0fb100d606a80d7026e02640828103005205dc04e807902aa024c0a48035070602cc02c810d0fcd00d625a80350ffd06ce3ed87fd0972082a01ac10b0069041e0ae8155059a0684083418b864a071a09bc7eb01de12cc09b830704c214ac00c88a0826f04dc082810301aa035c08580290366027425e803580de00d209bc4b3026e1f6c00c883105f60c1c4198835002e215c0c5807c826f1fac07781370be1062e4f0818a803f) (ReplayFast.packedGroup 6 0x3400781ab00ad003e0008261004e097c15481f100060034476823b00d900360008003004e03f4032811502120dcc006825f1422194c1e08036801b00040068003004e05c40b580fd022a0dcc00880a50c9601941de814f0a6a003c04040118002009c05d82ad000606e400883bd143e0a4400a81f509ae230a008c02704be07ec130400d800203f40bf83b7004e01940848115000600d2003c001000a077c18b4005804e001415684bb000e004c1c889110172097c006846b060a0c040d58579025200bc00840058002001c006804d05fa12140138005115a02cc0c380248027001c0068a1108d500360008007060a0bf41808003004e067425d81a903ce192c0298315058224c40524007811a001c25d8012800f0004003800d061a000c04c8019060e04142428027000a253c090810106a6076c0c3895d004900360008003000e121404680270976003400980c1000a253c188812d013e170c1548038802708f409d8818801b001c25d808d003a000425d808d004e03040028311016600cc00b400780060234013800d0976001c12f826103b6003c0108013002f000431b801f067e069c42b4013800201045558310800f001c007c0990055001e0008027001a02f40018183001e001c3e78012800f000c0068027017a060c00780070622263c009c1cf06e60042007c001008202840078310800f12ec01382ad01fa1214241891103ca00840c9800702fe00460008003014a00a2003c0270a5602e428d8006801b05ac013400b8002009c15489290016048405681ed0465002e494802705520d144ab847503b9000e04e800302fa005a001c027013a000c005804502fa24a44968471070d002e0228003004e014417b805305ea013c00b82a901160d12001c00101d2194c0068149004e002c009803906220c5c15484bb004600b422a8003032e015456c84f1002100b6000802d05c2024a001c001004e052400680e9002600e4154800b062e12ec011831108aa000c04a80d1129e003c01e4003804e03e407d80f3037e000c2e18010804700040908217040e164c04a4013800203a40068149013a009c0828017008a004c10b895f0046000c0d64023800202740c48022808b00040068027013a06241308293068d004e0008027002e003404e8189002614ac011c29309ed004e0a480010ca6210c0868012802f00043298149002d002e00080e90ca600340a4809d004e2b1c1ef800b020a062401180db027a1fa40a88145044601ec1a38842801700040a480c101d2009c01c82a9001612ec0f48a4104da2a5a005c001029203a401c80c1001a027401382df008a0184005822103fe135201cc001007100f652c8260801b00040a4802700b2003406080470132049409b815f061e011416d860a801b0004013845100b2043c04e8099001a0bcc50b831706320bd416d84bd007a10d40a3832f02ca052c12f80b902de18da006c05902920264087802708a2027424184850976012c01e83e900b60c4416e800c807b0f9c05f400d800201640878149028e0cbc1d888ff001a00f202dc0010132043c01380cf03ce0e4430680a2808f000402c8ac700b60bfc02380890669016e0008099021e0d840a381490762057c08f88ee80b300040a480578ca6004c00082390c8d012e5708a09030d01260008627047218ba01ec25f017203b200cc0010032194a01dc0010c4900e612f80b9010d009e0778001004e05241b9803b020a026401c86530212044401e800101fa0ba201dc0010c8e000401381490c4a009c07e8163007500fe00080ff06b6221a01dc00111ee0dcc01d403d800223dc312803b80b6194201cc001020a0edc0138149006b18c412a80350002191a015c001020a0edc0a486310056042412a80378c8e00d600086250002070c328402b800203f40b682ab03a9009e00080c4803b20541a1886e8037000408140198002005e12f80b9012d004e000862c802300040828a5904c206142958028801f00b4169400d812225fc19b811f01ea139c503400985f22292003c20f14e60792000c009000221b4003830b060a219c192844d001a2054065880300360b5c2ae852506aa12cc095400d90d221ac1e0803a800f002443580d501ae1fac09181390186209a000c00910d611ec00380d501ae1fac033836f024604e40008826800f111425c800910d6001c43482ff10ce0c941aa856712460f1416a4007888a12e4004800705de118440a80cb02e6200c19483550f5e159404680ef00d2164419e84810f1a095415c4009801e002403b87eb10da0c24181886710d20c9c177880301962052004c00f00ee015c004800f00ae035406b8067000e006404189c501320bc2004c00f01aa035c03380070032020c4e2801300d6005c00e81050132004408580d90012003405b83a906ce0fa2004c08d03e226a40038083015603c4064808512ae1a8c11d8417036a002200cc00f003a04bc25e80191352145200cc099004d004e06a800f003a02641898abf00fe0334494892d025e271443881d9002326a40a6400f861a0c1c00787eb10ce0f1c00c400f861a1fac186830710ce035406b8067000e020c00c80370966119a004c63d074a1a52003c007001e01640d584ed00220abc004813510e1002600381ab001e016427688710026001c031800f00b2004457b81ab0292)) (q (ReplayFast.packedGroup 3 0x195c24c80010cb10016000810f0ca6042c0e9400381de0014001800f000e002404c81ab023a08b40db856880130004003800f001a001401386530022002c1898009032e066429481af009100260038005001a003c008800b062e041400481f1004e0aa400189570462085c05480e7124e226a008c00d00310026003800f001a001400483170632002c1c88acb045500260078003020a006a003c001001e0034563800707be0044004815c802300040068ac7000e0f7c329800f017201ec42140098002009c15489950dda2a742a684c10135001e0008ac7001e000c002810f013200fc0ca896700860024003400f8002) (ReplayFast.packedGroup 1 0x80030cb20014018864a800b00140bf81050002196400080070c6e14dc01d800112de1942003c0030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15672 : (runProg 6 (evenMask 217) (s15672,get4 s15672 0) p15672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h118 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u54 := (R (R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88) u118 118)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s15672 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6832,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1330,(R u109 Z2357 109),(R Z4636 u103 103)⟩,⟨⟨Z275,(R (R Z7454 u16 16) u80 80),Z275,Z275⟩,(R u29 Z1506 29),(R Z2651 u36 36),Z5144⟩,⟨(R Z507 u76 76),(R u100 Z1852 100),(R u60 Z3067 60),(R (R (R Z5389 u63 63) u84 84) u127 127)⟩,⟨Z927,Z2176,Z3759,(R Z5691 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7173 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1390,Z2435,(R Z4761 u8 8)⟩,⟨⟨Z295,(R (R Z7633 u24 24) u88 88),Z295,Z295⟩,(R u29 Z1567 29),(R u54 Z2757 54),(R (R Z5206 u84 84) u126 126)⟩,⟨(R Z559 u76 76),(R Z1920 u103 103),Z3337,(R (R Z5453 u63 63) u127 127)⟩,⟨Z988,Z2209,Z3866,(R (R (R Z5752 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u60 Z1422 60),(R u113 Z2518 113),(R (R (R Z4837 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z348 u103 103),Z7703,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1659,(R u113 Z2921 113),(R Z5266 u126 126)⟩,⟨(R (R u12 Z588 12) u16 16),(R u40 Z1984 40),Z3536,Z5526⟩,⟨(R u93 Z1083 93),(R u60 (R u12 Z2252 12) 60),Z4167,(R (R Z5846 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z7408 u16 16) u80 80),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),(R u49 Z2578 49),Z5067⟩,⟨(R u65 Z447 65),(R u100 Z1753 100),(R u60 Z3007 60),(R Z5318 u84 84)⟩,⟨(R (R Z747 u13 13) u16 16),(R u109 Z2121 109),Z3644,Z5620⟩,⟨Z1193,(R u109 Z2315 109),Z4527,(R (R Z6764 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6973 u24 24) u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1347,(R u109 Z2364 109),Z4656⟩,⟨⟨Z282,(R (R Z7476 u16 16) u80 80),Z282,Z282⟩,(R u29 Z1510 29),(R u54 (R u49 Z2682 49) 54),(R (R (R Z5171 u63 63) u103 103) u127 127)⟩,⟨Z512,(R u100 Z1859 100),(R (R u60 Z3075 60) u64 64),(R (R (R Z5411 u63 63) u84 84) u127 127)⟩,⟨(R Z933 u84 84),Z2184,Z3764,(R (R Z5704 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7191 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1395,(R (R Z2483 u80 80) u104 104),(R Z4772 u8 8)⟩,⟨⟨Z299,(R (R Z7639 u24 24) u88 88),Z299,Z299⟩,(R u93 Z1590 93),Z2820,Z5218⟩,⟨(R Z563 u76 76),(R u54 (R u40 Z1940 40) 54),Z3359,(R (R Z5463 u63 63) u127 127)⟩,⟨Z997,Z2219,Z3875,Z5807⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7320 u24 24) u88 88),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u12 Z1427 12),(R u49 Z2526 49),(R (R Z4874 u8 8) u126 126)⟩,⟨⟨(R Z352 u103 103),Z7720,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u49 (R u1 Z1679 1) 49),Z2946,(R (R Z5284 u63 63) u127 127)⟩,⟨Z671,(R u40 Z2033 40),Z3579,(R Z5540 u126 126)⟩,⟨Z1127,Z2269,(R (R Z4251 u63 63) u127 127),(R (R Z5856 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1484 93),(R u113 Z2603 113),(R (R (R Z5087 u63 63) u84 84) u127 127)⟩,⟨(R u12 Z471 12),Z1782,(R (R Z3046 u124 124) u127 127),(R (R (R Z5326 u63 63) u84 84) u127 127)⟩,⟨(R (R Z771 u77 77) u80 80),Z2136,Z3691,(R (R (R Z5631 u63 63) u103 103) u127 127)⟩,⟨(R Z1198 u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z4592 u103 103),(R (R Z6779 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6994,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1356,(R u45 Z2386 45),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z287,(R (R Z7505 u24 24) u88 88),Z287,Z287⟩,(R u93 Z1531 93),(R (R Z2731 u118 118) u125 125),(R (R Z5177 u63 63) u127 127)⟩,⟨(R u12 Z522 12),(R (R u100 Z1866 100) u104 104),(R u128 Z3310 128),Z5420⟩,⟨Z943,Z2188,Z3799,Z5733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7228 u24 24) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1408,(R u113 Z2508 113),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127)⟩,⟨⟨Z328,(R (R Z7667 u24 24) u88 88),Z328,Z328⟩,(R (R Z1627 u16 16) u24 24),(R (R Z2839 u103 103) u127 127),Z5228⟩,⟨(R u12 Z573 12),(R (R Z1971 u104 104) u118 118),Z3451,(R (R Z5493 u63 63) u127 127)⟩,⟨Z1004,Z2237,Z3881,(R (R (R Z5816 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7344,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u60 Z1431 60),(R u49 Z2532 49),(R (R (R Z4888 u8 8) u63 63) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z7752,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u113 (R u65 Z1705 65) 113),(R u60 Z2962 60),(R (R Z5297 u63 63) u127 127)⟩,⟨Z714,(R u40 (R (R Z2053 u8 8) u36 36) 40),Z3615,(R Z5570 u126 126)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z2291 u76 76) u124 124),Z4336,(R (R Z5865 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1490 93),(R u113 Z2613 113),(R Z5113 u126 126)⟩,⟨Z491,(R Z1789 u36 36),(R (R Z3050 u124 124) u127 127),(R (R (R Z5351 u63 63) u84 84) u127 127)⟩,⟨(R Z776 u77 77),Z2156,Z3710,(R Z5645 u126 126)⟩,⟨(R u93 Z1281 93),(R u45 Z2332 45),Z4600,(R (R Z6787 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7078 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1384,(R u109 Z2409 109),(R (R (R Z4731 u63 63) u126 126) u127 127)⟩,⟨⟨Z291,(R (R Z7571 u24 24) u88 88),Z291,Z291⟩,(R u29 Z1555 29),(R u54 Z2749 54),(R (R Z5186 u63 63) u127 127)⟩,⟨Z555,(R (R u100 Z1870 100) u104 104),Z3317,Z5439⟩,⟨Z980,Z2199,Z3859,Z5739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7241,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1412,(R u113 Z2512 113),(R (R (R Z4825 u8 8) u63 63) u127 127)⟩,⟨⟨Z334,(R (R Z7682 u24 24) u88 88),Z334,Z334⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u54 (R u40 Z2852 40) 54),Z5254⟩,⟨(R u12 Z580 12),(R Z1975 u118 118),Z3458,(R (R Z5502 u63 63) u127 127)⟩,⟨(R u93 Z1070 93),(R u60 Z2245 60),(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R (R Z5834 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z7400 u16 16) u80 80),(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1460 u76 76) u84 84),(R u113 Z2556 113),(R (R (R (R Z4903 u8 8) u63 63) u126 126) u127 127)⟩,⟨⟨(R u65 Z434 65),Z7828,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u100 Z1749 100),(R (R Z2994 u124 124) u126 126),(R (R Z5306 u63 63) u127 127)⟩,⟨(R (R Z721 u77 77) u80 80),(R u45 Z2084 45),Z3632,(R (R (R Z5586 u63 63) u126 126) u127 127)⟩,⟨Z1186,(R u45 Z2306 45),(R (R Z4467 u63 63) u127 127),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨Z256,(R (R Z7441 u16 16) u80 80),Z256,Z256⟩,(R u29 Z1501 29),(R u113 Z2617 113),(R (R Z5126 u63 63) u127 127)⟩,⟨Z503,(R Z1817 u103 103),(R u60 Z3060 60),(R Z5369 u84 84)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2161,Z3733,(R (R (R Z5652 u63 63) u126 126) u127 127)⟩,⟨(R u93 Z1293 93),(R u45 Z2337 45),(R (R Z4620 u63 63) u127 127),(R (R Z6818 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1333,(R u109 Z2359 109),(R (R (R Z4647 u63 63) u103 103) u127 127)⟩,⟨⟨Z276,(R (R Z7457 u16 16) u80 80),Z276,Z276⟩,(R u29 Z1507 29),(R u100 Z2660 100),(R Z5146 u126 126)⟩,⟨(R Z508 u76 76),(R u100 Z1853 100),(R u60 Z3068 60),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127)⟩,⟨(R Z930 u84 84),Z2178,Z3760,(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7177,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1391,(R (R Z2458 u16 16) u64 64),(R (R Z4766 u8 8) u126 126)⟩,⟨⟨Z296,(R (R Z7634 u24 24) u88 88),Z296,Z296⟩,(R u93 Z1580 93),Z2797,(R (R (R Z5207 u63 63) u84 84) u127 127)⟩,⟨(R Z560 u76 76),(R u54 Z1934 54),Z3339,Z5455⟩,⟨Z991,Z2211,Z3868,(R (R (R Z5795 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7296 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u60 (R u12 Z1423 12) 60),(R u113 Z2521 113),(R Z4838 u8 8)⟩,⟨⟨(R Z349 u103 103),Z7712,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2927 113),(R (R Z5267 u63 63) u127 127)⟩,⟨(R u12 Z589 12),(R u40 Z1987 40),Z3538,(R (R Z5531 u63 63) u127 127)⟩,⟨Z1091,(R u12 Z2255 12),Z4176,(R Z5848 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1468 29),(R u49 Z2591 49),(R Z5071 u126 126)⟩,⟨(R Z455 u77 77),Z1756,(R u60 Z3009 60),(R Z5322 u84 84)⟩,⟨(R (R Z748 u13 13) u16 16),(R u109 Z2122 109),Z3680,Z5621⟩,⟨(R Z1195 u88 88),(R u109 Z2318 109),Z4531,Z6768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6975 u24 24) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1348,Z2382,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z284,(R (R Z7489 u24 24) u88 88),Z284,Z284⟩,(R u93 Z1527 93),(R u113 Z2719 113),Z5173⟩,⟨(R u12 Z518 12),(R u100 Z1860 100),(R (R u60 Z3077 60) u64 64),(R (R Z5413 u84 84) u126 126)⟩,⟨Z934,Z2185,Z3765,(R (R (R Z5707 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7192 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1402,(R u49 Z2505 49),(R (R Z4782 u8 8) u126 126)⟩,⟨⟨Z300,(R (R Z7640 u24 24) u88 88),Z300,Z300⟩,(R u93 Z1591 93),(R (R Z2834 u103 103) u127 127),(R Z5220 u126 126)⟩,⟨(R u12 Z567 12),(R u54 Z1943 54),Z3375,Z5476⟩,⟨Z998,Z2222,Z3876,(R Z5809 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7339 u24 24) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u60 Z1428 60),(R u54 (R u49 Z2527 49) 54),(R (R (R Z4875 u8 8) u63 63) u127 127)⟩,⟨⟨Z380,Z7721,Z380,Z380⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z2947 60),(R (R (R Z5291 u63 63) u103 103) u127 127)⟩,⟨(R (R Z694 u13 13) u16 16),(R u40 Z2038 40),Z3591,(R (R Z5541 u63 63) u127 127)⟩,⟨(R Z1142 u88 88),(R u100 Z2270 100),(R (R Z4252 u63 63) u127 127),(R (R Z5859 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1485 93),(R u113 Z2604 113),Z5090⟩,⟨(R u12 Z472 12),Z1783,(R (R Z3047 u124 124) u127 127),(R Z5340 u84 84)⟩,⟨(R (R Z772 u77 77) u80 80),Z2150,Z3694,Z5633⟩,⟨(R Z1199 u88 88),Z2329,Z4595,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6999,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1357,(R u45 Z2393 45),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z288,(R (R Z7506 u24 24) u88 88),Z288,Z288⟩,(R u93 Z1532 93),(R u54 Z2742 54),(R Z5181 u126 126)⟩,⟨Z550,(R (R u100 Z1867 100) u104 104),(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),(R (R Z5430 u63 63) u127 127)⟩,⟨Z953,Z2189,Z3800,Z5734⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7229 u24 24) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1409,(R u113 Z2509 113),(R (R Z4805 u8 8) u103 103)⟩,⟨⟨Z329,(R (R Z7671 u24 24) u88 88),Z329,Z329⟩,(R (R Z1628 u24 24) u64 64),Z2840,(R Z5233 u126 126)⟩,⟨(R u12 Z574 12),(R Z1972 u104 104),Z3452,(R (R Z5498 u63 63) u127 127)⟩,⟨Z1005,Z2238,Z3938,(R (R (R Z5822 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7346,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u60 (R u12 Z1432 12) 60),(R u113 Z2550 113),(R (R (R Z4893 u8 8) u63 63) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z7780,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1712,Z2965,(R Z5301 u126 126)⟩,⟨(R (R Z718 u77 77) u80 80),(R u40 (R (R Z2055 u8 8) u36 36) 40),Z3618,(R (R Z5571 u63 63) u127 127)⟩,⟨(R (R Z1147 u88 88) u118 118),(R u45 Z2297 45),(R (R Z4419 u63 63) u127 127),(R (R (R Z5868 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z7437 u16 16) u80 80),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1493 93),(R u113 Z2614 113),(R (R Z5114 u63 63) u127 127)⟩,⟨Z492,(R u100 Z1799 100),(R u60 Z3054 60),(R Z5352 u84 84)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2157,Z3716,(R (R Z5646 u63 63) u127 127)⟩,⟨(R u93 Z1286 93),(R u45 Z2333 45),Z4604,(R (R Z6789 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7107 u24 24) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1385,(R u109 Z2412 109),(R (R (R Z4732 u63 63) u126 126) u127 127)⟩,⟨⟨Z292,(R (R Z7572 u24 24) u88 88),Z292,Z292⟩,(R u29 Z1556 29),(R u54 Z2750 54),(R Z5188 u126 126)⟩,⟨Z556,(R u45 Z1873 45),Z3318,(R Z5441 u126 126)⟩,⟨(R Z983 u84 84),Z2203,Z3860,(R (R Z5742 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7245,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1413,(R u113 Z2513 113),(R Z4827 u8 8)⟩,⟨⟨Z340,Z7694,Z340,Z340⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u128 Z2871 128),(R (R Z5257 u63 63) u127 127)⟩,⟨(R u12 Z581 12),(R (R Z1976 u104 104) u118 118),Z3460,(R (R Z5505 u63 63) u127 127)⟩,⟨(R u93 Z1076 93),(R u12 Z2246 12),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7404 u16 16) u80 80),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2557 113),(R Z5057 u84 84)⟩,⟨⟨(R u65 Z440 65),Z7830,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u100 Z1750 100),(R (R Z2995 u124 124) u126 126),(R Z5308 u126 126)⟩,⟨(R Z722 u77 77),(R u109 Z2110 109),Z3633,Z5587⟩,⟨Z1187,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z4509 u63 63) u127 127),(R (R Z6752 u24 24) u88 88)⟩⟩,⟨⟨⟨Z265,(R (R Z7446 u16 16) u80 80),Z265,Z265⟩,(R u29 Z1502 29),Z2628,Z5131⟩,⟨Z504,(R u100 Z1846 100),(R u60 Z3061 60),(R (R (R Z5372 u63 63) u84 84) u127 127)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2162,Z3735,(R (R Z5662 u63 63) u127 127)⟩,⟨Z1304,(R u45 Z2338 45),(R Z4624 u103 103),(R (R Z6822 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6936 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1335,(R u109 Z2360 109),(R (R (R Z4648 u63 63) u103 103) u127 127)⟩,⟨⟨Z277,(R (R Z7468 u16 16) u80 80),Z277,Z277⟩,(R u29 Z1508 29),(R u100 Z2666 100),(R (R Z5147 u63 63) u127 127)⟩,⟨(R Z509 u76 76),(R u100 Z1854 100),(R u60 Z3072 60),(R (R (R Z5407 u63 63) u84 84) u127 127)⟩,⟨(R Z931 u84 84),Z2182,Z3762,(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7181,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1392,(R u128 Z2467 128),(R (R (R Z4767 u8 8) u63 63) u127 127)⟩,⟨⟨Z297,(R (R Z7636 u24 24) u88 88),Z297,Z297⟩,(R u93 Z1581 93),Z2806,Z5211⟩,⟨(R Z561 u76 76),(R u54 (R u40 Z1936 40) 54),Z3349,Z5458⟩,⟨Z992,Z2212,Z3873,(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7300 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u12 Z1425 12),(R u54 (R u49 Z2523 49) 54),(R (R (R Z4848 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z350 u103 103),Z7715,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2934 113),Z5281⟩,⟨(R (R u12 Z590 12) u16 16),Z2003,Z3566,Z5533⟩,⟨Z1095,(R u60 (R u12 Z2258 12) 60),(R (R Z4187 u63 63) u127 127),(R (R Z5849 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u29 Z1473 29),Z2600,(R (R Z5072 u63 63) u127 127)⟩,⟨Z459,Z1758,Z3041,(R Z5323 u84 84)⟩,⟨(R Z750 u13 13),(R u109 Z2128 109),Z3689,(R Z5623 u126 126)⟩,⟨(R Z1196 u88 88),(R u109 Z2319 109),(R (R Z4549 u63 63) u127 127),Z6772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6978 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1354,(R u45 Z2383 45),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z285,(R (R Z7501 u24 24) u88 88),Z285,Z285⟩,(R u93 Z1528 93),(R u113 Z2720 113),Z5174⟩,⟨(R u12 Z519 12),(R u100 Z1864 100),(R (R u60 Z3078 60) u64 64),(R (R (R Z5414 u63 63) u84 84) u127 127)⟩,⟨Z941,Z2186,Z3773,(R (R Z5724 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7195 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1406,(R u113 Z2506 113),(R (R (R Z4783 u8 8) u63 63) u127 127)⟩,⟨⟨Z319,(R (R Z7641 u24 24) u88 88),Z319,Z319⟩,(R u93 Z1593 93),(R (R Z2837 u103 103) u127 127),(R (R Z5221 u63 63) u127 127)⟩,⟨(R u12 Z568 12),Z1957,Z3433,(R (R Z5480 u63 63) u127 127)⟩,⟨Z999,Z2235,Z3878,(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7340 u24 24) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u60 (R u12 Z1429 12) 60),(R u54 (R u49 Z2528 49) 54),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z7728,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u113 (R u65 Z1701 65) 113),(R u60 Z2958 60),Z5292⟩,⟨(R (R Z695 u13 13) u16 16),(R u40 Z2044 40),Z3613,(R (R Z5558 u63 63) u127 127)⟩,⟨(R (R Z1143 u88 88) u118 118),(R u100 Z2273 100),(R Z4296 u84 84),(R (R (R Z5862 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1486 93),(R u113 Z2605 113),(R (R Z5101 u63 63) u127 127)⟩,⟨(R u12 Z475 12),(R Z1787 u36 36),(R (R Z3048 u124 124) u127 127),(R Z5341 u84 84)⟩,⟨(R (R Z773 u77 77) u80 80),Z2151,Z3707,(R (R Z5637 u63 63) u127 127)⟩,⟨Z1200,(R u45 Z2330 45),Z4596,(R (R Z6782 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z35,Z35⟩,Z1358,(R u45 Z2395 45),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z289,Z7519,Z289,Z289⟩,(R u93 Z1534 93),(R u54 Z2743 54),(R (R Z5182 u63 63) u127 127)⟩,⟨Z551,(R u100 Z1868 100),(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),Z5434⟩,⟨Z954,Z2197,Z3813,(R Z5736 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z7232 u24 24) u88 88),Z88,Z88⟩,Z1410,(R u113 Z2510 113),(R (R Z4811 u8 8) u126 126)⟩,⟨⟨Z331,(R (R Z7675 u24 24) u88 88),Z331,Z331⟩,(R (R Z1629 u16 16) u64 64),(R u54 (R u40 Z2843 40) 54),(R (R Z5234 u63 63) u127 127)⟩,⟨(R u12 Z575 12),(R (R Z1973 u104 104) u118 118),Z3454,Z5499⟩,⟨Z1009,Z2241,(R Z4023 u8 8),(R (R (R Z5827 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨Z139,Z7351,Z139,Z139⟩,(R u60 (R u12 Z1433 12) 60),(R u113 Z2551 113),(R (R (R Z4897 u8 8) u63 63) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z7820,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R Z1733 u36 36),Z2992,(R (R Z5302 u63 63) u127 127)⟩,⟨(R (R Z719 u77 77) u80 80),(R u40 (R (R Z2056 u8 8) u36 36) 40),Z3619,(R (R Z5576 u63 63) u127 127)⟩,⟨(R Z1169 u24 24),(R u45 Z2298 45),Z4436,(R (R (R Z5871 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z7438 u16 16) u80 80),Z247,Z247⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2615 113),Z5122⟩,⟨Z495,(R u100 Z1800 100),(R u60 Z3055 60),(R (R (R Z5362 u63 63) u84 84) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2159,Z3718,(R Z5648 u126 126)⟩,⟨(R u93 Z1287 93),(R u45 Z2335 45),Z4608,(R (R Z6794 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7119,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1388,(R u109 Z2421 109),(R Z4753 u8 8)⟩,⟨⟨Z293,Z7615,Z293,Z293⟩,(R u29 Z1564 29),(R u54 Z2751 54),(R (R Z5189 u63 63) u127 127)⟩,⟨Z557,(R u109 Z1905 109),Z3325,(R (R Z5442 u63 63) u127 127)⟩,⟨(R Z985 u84 84),Z2204,Z3861,(R (R Z5746 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7254,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u12 Z1419 12),(R u113 Z2514 113),(R Z4831 u8 8)⟩,⟨⟨Z343,Z7698,Z343,Z343⟩,(R u128 Z1645 128),(R (R (R Z2889 u88 88) u104 104) u118 118),Z5261⟩,⟨(R u12 Z585 12),(R u40 Z1982 40),Z3462,(R (R (R Z5508 u63 63) u126 126) u127 127)⟩,⟨(R u93 Z1077 93),(R u60 Z2248 60),Z4156,(R (R Z5842 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z7405 u16 16) u80 80),(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R u113 Z2558 113),Z5062⟩,⟨⟨(R u65 Z441 65),Z7840,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u100 Z1751 100),(R (R Z2998 u124 124) u126 126),(R (R Z5309 u63 63) u127 127)⟩,⟨Z724,(R u109 Z2115 109),Z3635,(R (R Z5597 u63 63) u127 127)⟩,⟨Z1190,(R u109 Z2313 109),(R (R Z4511 u63 63) u127 127),Z6753⟩⟩,⟨⟨⟨Z267,(R (R Z7449 u16 16) u80 80),Z267,Z267⟩,(R u29 Z1503 29),(R u60 Z2637 60),(R Z5136 u126 126)⟩,⟨Z505,(R u100 Z1847 100),(R u60 Z3062 60),(R Z5385 u84 84)⟩,⟨Z894,Z2166,Z3756,(R (R Z5679 u63 63) u127 127)⟩,⟨Z1307,(R u45 Z2339 45),(R Z4627 u103 103),(R (R Z6823 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6971 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1344,(R u109 Z2362 109),Z4651⟩,⟨⟨Z281,(R (R Z7471 u16 16) u80 80),Z281,Z281⟩,(R u29 Z1509 29),(R (R Z2676 u84 84) u124 124),(R (R Z5164 u63 63) u127 127)⟩,⟨(R Z511 u76 76),(R u100 Z1858 100),(R (R u60 Z3074 60) u64 64),(R (R Z5410 u84 84) u126 126)⟩,⟨(R Z932 u84 84),Z2183,Z3763,(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1394,(R u128 Z2473 128),(R (R Z4768 u8 8) u84 84)⟩,⟨⟨Z298,(R (R Z7637 u24 24) u88 88),Z298,Z298⟩,(R u93 Z1582 93),Z2817,Z5213⟩,⟨(R Z562 u76 76),(R u40 Z1937 40),Z3352,Z5460⟩,⟨Z993,Z2214,Z3874,(R (R Z5806 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7303 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u60 Z1426 60),(R u49 Z2525 49),(R (R (R Z4858 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z351 u103 103),Z7716,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2942 u125 125),(R Z5283 u126 126)⟩,⟨(R (R u12 Z591 12) u16 16),(R u40 Z2032 40),Z3572,Z5535⟩,⟨(R u54 Z1114 54),(R u60 (R u12 Z2261 12) 60),(R (R Z4188 u63 63) u127 127),(R (R (R Z5852 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2602 113),(R Z5083 u84 84)⟩,⟨(R u12 Z460 12),Z1763,Z3045,(R (R Z5325 u84 84) u126 126)⟩,⟨Z767,Z2133,Z3690,(R (R Z5624 u63 63) u127 127)⟩,⟨(R Z1197 u88 88),(R u109 Z2322 109),(R (R Z4551 u63 63) u127 127),Z6776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6982,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1355,(R u45 Z2384 45),Z4676⟩,⟨⟨Z286,(R (R Z7503 u24 24) u88 88),Z286,Z286⟩,(R u93 Z1529 93),(R u113 Z2726 113),(R Z5176 u126 126)⟩,⟨(R u12 Z521 12),(R (R u100 Z1865 100) u104 104),(R (R Z3181 u61 61) u64 64),(R (R (R (R Z5417 u63 63) u84 84) u126 126) u127 127)⟩,⟨Z942,Z2187,Z3784,(R (R (R Z5731 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7199 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1407,(R u113 Z2507 113),(R (R Z4788 u8 8) u84 84)⟩,⟨⟨Z320,(R (R Z7643 u24 24) u88 88),Z320,Z320⟩,Z1606,(R (R Z2838 u103 103) u127 127),Z5224⟩,⟨(R u12 Z569 12),Z1968,Z3434,(R (R (R Z5487 u63 63) u103 103) u127 127)⟩,⟨Z1003,Z2236,Z3879,(R (R Z5813 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7341 u24 24) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u12 Z1430 12),(R u49 Z2530 49),(R (R Z4887 u8 8) u126 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z7730,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u113 (R u65 Z1704 65) 113),(R u60 Z2959 60),(R Z5296 u126 126)⟩,⟨(R Z696 u13 13),(R u40 (R (R Z2052 u8 8) u36 36) 40),Z3614,(R (R (R Z5565 u63 63) u103 103) u127 127)⟩,⟨(R (R Z1144 u88 88) u118 118),(R u100 Z2279 100),(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z5864 u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1489 93),(R u113 Z2612 113),Z5104⟩,⟨Z478,(R Z1788 u36 36),(R Z3049 u124 124),(R Z5347 u84 84)⟩,⟨(R (R Z774 u77 77) u80 80),Z2152,Z3708,(R (R Z5642 u63 63) u127 127)⟩,⟨Z1254,(R u45 Z2331 45),Z4599,(R (R Z6786 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7073 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1359,(R u45 Z2397 45),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z290,(R (R Z7567 u24 24) u88 88),Z290,Z290⟩,(R u29 Z1554 29),(R u54 Z2748 54),(R Z5185 u126 126)⟩,⟨Z554,(R (R u100 Z1869 100) u104 104),(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),Z5438⟩,⟨Z979,Z2198,Z3854,(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7235 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1411,(R u113 Z2511 113),(R (R (R Z4812 u8 8) u63 63) u127 127)⟩,⟨⟨Z332,(R (R Z7676 u24 24) u88 88),Z332,Z332⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u40 Z2846 40),(R (R Z5246 u63 63) u127 127)⟩,⟨(R u12 Z579 12),(R (R Z1974 u104 104) u118 118),Z3456,(R Z5501 u126 126)⟩,⟨(R u29 Z1044 29),Z2242,(R Z4027 u8 8),(R (R (R Z5831 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z141,Z141⟩,Z1440,(R u113 Z2552 113),(R (R (R Z4900 u8 8) u63 63) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z7821,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R Z1735 u36 36),(R (R Z2993 u124 124) u126 126),(R Z5305 u126 126)⟩,⟨(R (R Z720 u77 77) u80 80),Z2083,Z3620,(R (R Z5580 u63 63) u127 127)⟩,⟨(R Z1170 u24 24),(R u45 Z2302 45),Z4443,Z6748⟩⟩,⟨⟨⟨Z255,(R (R Z7440 u16 16) u80 80),Z255,Z255⟩,Z1500,(R u113 Z2616 113),(R Z5125 u126 126)⟩,⟨Z502,(R u100 Z1801 100),(R u60 Z3056 60),(R Z5368 u84 84)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2160,Z3719,(R (R Z5649 u63 63) u127 127)⟩,⟨(R u93 Z1292 93),(R u45 Z2336 45),(R (R Z4619 u63 63) u127 127),(R (R Z6806 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7124,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1389,(R (R Z2433 u103 103) u127 127),(R Z4755 u8 8)⟩,⟨⟨Z294,Z7616,Z294,Z294⟩,(R u29 Z1565 29),(R u54 Z2754 54),(R (R (R Z5192 u63 63) u126 126) u127 127)⟩,⟨Z558,(R u109 Z1906 109),Z3333,(R Z5452 u126 126)⟩,⟨(R Z986 u84 84),Z2205,Z3864,(R Z5748 u126 126)⟩⟩,⟨⟨⟨Z113,Z7275,Z113,Z113⟩,(R u60 Z1420 60),(R u113 Z2515 113),(R (R Z4836 u8 8) u126 126)⟩,⟨⟨Z347,Z7701,Z347,Z347⟩,(R (R Z1653 u80 80) u88 88),(R u49 Z2895 49),Z5264⟩,⟨(R (R u12 Z586 12) u16 16),(R u40 Z1983 40),Z3463,(R (R Z5520 u63 63) u127 127)⟩,⟨(R u93 Z1082 93),(R u12 Z2249 12),Z4163,(R Z5845 u126 126)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z7407 u16 16) u80 80),(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z2574 u118 118),Z5066⟩,⟨(R u65 Z446 65),(R u100 Z1752 100),Z2999,(R (R (R Z5312 u63 63) u126 126) u127 127)⟩,⟨(R (R Z746 u13 13) u16 16),(R u109 Z2116 109),Z3642,(R (R Z5607 u63 63) u127 127)⟩,⟨Z1192,(R u109 Z2314 109),Z4519,Z6757⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z7450 u16 16) u80 80),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u29 Z1504 29),(R u60 Z2646 60),(R (R Z5137 u63 63) u127 127)⟩,⟨(R Z506 u76 76),(R u100 Z1848 100),(R u60 Z3066 60),(R (R Z5388 u84 84) u126 126)⟩,⟨Z926,Z2175,Z3758,(R (R (R Z5686 u63 63) u103 103) u127 127)⟩,⟨Z1329,(R u109 Z2356 109),(R Z4628 u103 103),(R (R Z6825 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15672 ok15672)
