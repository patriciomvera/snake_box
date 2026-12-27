import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s29955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033958467) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 954868686199095348) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713690646) (lf 118757658394672) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 25636552814) (lf 1108016358136594480) (lf 25636552814) (lf 25636552814))) (node (node (lf 9597722763) (lf 918828891647868972) (lf 9597722763) (lf 9597722763)) (node (lf 106115288703129) (lf 138551351017558) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892515) (lf 1071975468972752984) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 9076897092324469669996) (lf 3244337) (lf 3244337))) (node (node (lf 3691175955) (lf 94568201240620) (lf 3691175955) (lf 3691175955)) (node (lf 117111478853765) (lf 134150821412872) (lf 117111478853765) (lf 117111478853765)) (node (lf 68727060930637) (lf 1062957271447273480) (lf 68727060930637) (lf 68727060930637)) (lf 3195245)) (node (node (lf 12349391012) (lf 6641611587432091074604) (lf 12349391012) (lf 12349391012)) (node (lf 130305886871749) (lf 1130493676490096662) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 1071939182068629526) (lf 16443662515) (lf 16443662515)) (lf 878297596391964716))) (node (node (node (lf 1597579) (lf 123158994116684) (lf 1597579) (lf 1597579)) (node (lf 101716973740197) (lf 8855392017465150701620) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 891813891691561016) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 918828891648401546) (lf 954862086713409588) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466523) (lf 1080976068271784012) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 1071986464089030764) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 119309428007061) (lf 98966247686196) (lf 119309428007061) (lf 119309428007061)) (node (lf 1035937878814244998) (lf 1130512367516958732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590605) (lf 1062977062656868360) (lf 139104127590605) (lf 139104127590605)) (lf 3416479)) (node (node (lf 33538393350181) (lf 1080969475228827692) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197523471) (lf 90170355744804) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513980596) (lf 1107975676205858852) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1135001675037114412))) (node (node (node (lf 13221601413) (lf 1135023665269669972) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 9298059833138968330294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 1130512371275055172) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 1153051260133146692) (lf 3162383) (lf 3162383))) (node (node (lf 9731948684) (lf 131954281414768) (lf 9731948684) (lf 9731948684)) (node (lf 12685058221) (lf 1135030265627770964) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 140754334679156) (lf 7449927751) (lf 7449927751)) (lf 3342663)) (node (node (lf 1351843) (lf 12886147150) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 1130493675953225742) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449731119) (lf 972854491231944716) (lf 7449731119) (lf 7449731119)) (lf 107214598701110)) (node (node (lf 1062952877763625100) (lf 8855247898978539700270) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1089987672217763986) (lf 1130537657895387172) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 135805928259766) (lf 1153055656032239652) (lf 135805928259766) (lf 135805928259766)) (lf 819754099167117364))) (node (node (node (lf 10134610055) (lf 98966248226868) (lf 10134610055) (lf 10134610055)) (node (lf 7010591510958326464662) (lf 1080973874617516104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668572) (lf 1044943975603830854) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 8781695132953935151192) (lf 3227941) (lf 3227941))) (node (node (lf 5704687637) (lf 116557896925268) (lf 5704687637) (lf 5704687637)) (node (lf 581699) (lf 10402267144) (lf 581699) (lf 581699)) (node (lf 7584161865) (lf 882796790993436680) (lf 7584161865) (lf 7584161865)) (lf 3277145)) (node (node (lf 8412526040113556504708) (lf 1135019266484961356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983428) (lf 140747891392526) (lf 127557845983428) (lf 127557845983428)) (node (lf 7584194665) (lf 9002749779680795328532) (lf 7584194665) (lf 7584194665)) (lf 13087801496)) (node (node (lf 855780147877691534) (lf 9298059828740921819182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 1062940781927301158) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056435) (lf 1071964470836232240) (lf 2056435) (lf 2056435)) (lf 107214598225974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551351017539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1135012671294242868) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 129752774836272) (lf 5973401673) (lf 5973401673)) (node (lf 141304224686305) (lf 7305793459875714990136) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3020005387) (lf 1080958478233501740) (lf 3020005387) (lf 3020005387)) (node (lf 417835) (lf 123158724722760) (lf 417835) (lf 417835)) (node (lf 1990851) (lf 1130538760896692312) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 1153056760509939822) (lf 3391797) (lf 3391797))) (node (node (lf 10256777044238822162438) (lf 105564794454062) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172896167502018) (lf 17181138952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 110016824881924623630630956) (lf 140750642249736) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244399)) (node (node (lf 15570763940) (lf 8855220876281263800364) (lf 15570763940) (lf 15570763940)) (node (lf 121509793800333) (lf 137998776008726) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 9076861016248450646038) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107215270019116))) (node (node (node (lf 1089541) (lf 1135019269370642508) (lf 1089541) (lf 1089541)) (node (lf 134702322573477) (lf 1135030263480287284) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1044936279022436408) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 9076689904751377694788) (lf 3547567) (lf 3547567))) (node (node (lf 3154239499) (lf 900819990696493110) (lf 3154239499) (lf 3154239499)) (node (lf 2056347) (lf 1080987069562355788) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 1108015261108060268) (lf 15638241445) (lf 15638241445)) (lf 3522875)) (node (node (lf 118759605084310) (lf 1135006072345428020) (lf 118759605084310) (lf 118759605084310)) (node (lf 48933166964805) (lf 1062934733606715404) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167084) (lf 1071986461069115400) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539325)) (node (node (lf 59926403915789) (lf 1008916279237083180) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583948873) (lf 1130511269615927332) (lf 7583948873) (lf 7583948873)) (node (lf 2023543) (lf 7969885242734605287460) (lf 2023543) (lf 2023543)) (lf 819750794189783086))) (node (node (node (lf 882795696851353733) (lf 131948912230467) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 31339772698647) (lf 1135007169977630774) (lf 31339772698647) (lf 31339772698647)) (node (lf 1024093) (lf 1130531062973005892) (lf 1024093) (lf 1024093)) (node (lf 3162391) (lf 8560262136579375169606) (lf 3162391) (lf 3162391))) (node (node (lf 1187980) (lf 109960827158600) (lf 1187980) (lf 1187980)) (node (lf 12953575599) (lf 85221546491912) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 747675606019325960) (lf 6912794663) (lf 6912794663)) (lf 3211601)) (node (node (lf 1351717) (lf 131954281480304) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 828747553117241358) (lf 5973286921) (lf 5973286921)) (node (lf 131957436268774) (lf 8707836057283482812428) (lf 131957436268774) (lf 131957436268774)) (lf 13087408206)) (node (node (lf 61026184060967) (lf 1008906383766503470) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972254741) (lf 140754334023716) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815065) (lf 7305793449980110340134) (lf 7986815065) (lf 7986815065)) (lf 954870335466537012))) (node (node (node (lf 13355901063) (lf 112160387760204) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 123158994092108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1071965573368102982) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 9076870059731589120088) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283283) (lf 15033565270) (lf 117110136283283) (lf 117110136283283)) (node (lf 1630403) (lf 107762541953032) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 107756703318024) (lf 16175145189) (lf 16175145189)) (lf 3490139)) (node (node (lf 10847144912192639614982) (lf 131951596798030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214667) (lf 85222083657748) (lf 5302214667) (lf 5302214667)) (node (lf 132507192107241) (lf 1153030366190682132) (lf 132507192107241) (lf 132507192107241)) (lf 116559172534356)) (node (node (lf 1071961176664227982) (lf 95663283617838) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117540287063797563540) (lf 1098969578946330662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585663037500) (lf 1071965570347876400) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 1080963973643788342)))) (node (node (node (node (lf 1335429) (lf 109962102161480) (lf 1335429) (lf 1335429)) (node (lf 64324987412501) (lf 918833285265195060) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622493337) (lf 134150821412912) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304157569248) (lf 9076770962947600744504) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 112709673787531) (lf 95667175931950) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548459) (lf 8855392028460266979400) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 1071984265065775208) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 83573018345606) (lf 954858788715397166) (lf 83573018345606) (lf 83573018345606)) (node (lf 8412670172895966150788) (lf 698140415009931276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057873069) (lf 1071965570347876360) (lf 132507057873069) (lf 132507057873069)) (lf 3252619)) (node (node (lf 11611234443) (lf 8855247897879028072492) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1044920335768289302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 828752495148138532) (lf 8389566517) (lf 8389566517)) (lf 94568939372588))) (node (node (node (lf 4630585349) (lf 15033983054) (lf 4630585349) (lf 4630585349)) (node (lf 101716973625493) (lf 105565330784310) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 1071957876786708536) (lf 1826971) (lf 1826971)) (node (lf 3260681) (lf 8781623064364780814404) (lf 3260681) (lf 3260681))) (node (node (lf 96216999387271) (lf 123157517303862) (lf 96216999387271) (lf 96216999387271)) (node (lf 499765) (lf 1080980466318344270) (lf 499765) (lf 499765)) (node (lf 16443547845) (lf 1130537662861443182) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 172045) (lf 100065759313974) (lf 172045) (lf 172045)) (node (lf 7047028807) (lf 1098963530625744908) (lf 7047028807) (lf 7047028807)) (node (lf 9298240007367613317292) (lf 1108016358136594440) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441023)) (node (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 184725470298188) (lf 1130522264732368932) (lf 184725470298188) (lf 184725470298188)) (node (lf 974903) (lf 8707908128071660404772) (lf 974903) (lf 974903)) (lf 918829992434565166))) (node (node (node (lf 2617319431) (lf 138553498820732) (lf 2617319431) (lf 2617319431)) (node (lf 11437512781245968695334) (lf 1080963973643943990) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14832804045) (lf 1130534361507938372) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 8707908146763358076998) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 112159850348620) (lf 10134659219) (lf 10134659219)) (node (lf 141300197728441) (lf 85222083428360) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 1062930883167813640) (lf 15638257831) (lf 15638257831)) (lf 3424597)) (node (node (lf 10773348923200854310916) (lf 109961364029512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 972862741193359374) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957436235950) (lf 9076870017950147264524) (lf 131957436235950) (lf 131957436235950)) (lf 138548129792067)) (node (node (lf 11142328842871013457958) (lf 123158188638254) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762974726248130400632852) (lf 882796796832153638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 9076861025044543668262) (lf 7852597305) (lf 7852597305)) (lf 123158390014004))) (node (node (node (lf 1188989884648439812) (lf 15033630864) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 171527639580724) (lf 131954281152590) (lf 171527639580724) (lf 171527639580724)) (node (lf 1892581) (lf 1107994370387132486) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 8781713156148537688168) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283269) (lf 138553498665084) (lf 117110136283269) (lf 117110136283269)) (node (lf 46734412161093) (lf 118757658394632) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 130849266073608) (lf 7449976939) (lf 7449976939)) (lf 3228003)) (node (node (lf 12282290311) (lf 1080980469002928212) (lf 12282290311) (lf 12282290311)) (node (lf 1053954476615417994) (lf 1044920335634071572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1153054011731837160) (lf 1153051256911921172) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 13087473750)) (node (node (lf 167133284016174) (lf 8855392014166615818286) (lf 167133284016174) (lf 167133284016174)) (node (lf 9003002018649834291348) (lf 140748629696550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719085) (lf 1108004263508508720) (lf 141304224719085) (lf 141304224719085)) (lf 112163273834572)))) (node (node (node (node (lf 1335431) (lf 1135017065582231619) (lf 1335431) (lf 1335431)) (node (lf 64324987297813) (lf 123157382545460) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311240331416) (lf 17181138992) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162371) (lf 9076870042139403075640) (lf 3162371) (lf 3162371))) (node (node (lf 112711552868493) (lf 105565197041716) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564843) (lf 1135017065582346312) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 1108013062084804712) (lf 7315693637) (lf 7315693637)) (lf 3522871)) (node (node (lf 100065692762246) (lf 1135002773810544686) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217785703672605851654) (lf 85221546786828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 1044953867785797640) (lf 132507057823917) (lf 132507057823917)) (lf 3187075)) (node (node (lf 15771984011) (lf 1008906383632285740) (lf 15771984011) (lf 15771984011)) (node (lf 5302214727) (lf 1130534358420930582) (lf 5302214727) (lf 5302214727)) (node (lf 139104664576181) (lf 1044925280483147812) (lf 139104664576181) (lf 139104664576181)) (lf 123156846370860))) (node (node (node (lf 4630683653) (lf 116554004594755) (lf 4630683653) (lf 4630683653)) (node (lf 6936804533563976614036) (lf 900819986267308086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 1107986673805738040) (lf 1663131) (lf 1663131)) (node (lf 3490059) (lf 9076843027138708570180) (lf 3490059) (lf 3490059))) (node (node (lf 95667176464522) (lf 12886081614) (lf 95667176464522) (lf 95667176464522)) (node (lf 1024061) (lf 131956428636238) (lf 1024061) (lf 1024061)) (node (lf 7449944167) (lf 140754334629998) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 19193315342) (lf 1080963976328511542) (lf 19193315342) (lf 19193315342)) (node (lf 57729259986953) (lf 140747891376140) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 738667307924226060) (lf 7584211023) (lf 7584211023)) (lf 13087473808)) (node (node (lf 846771849111306380) (lf 123156845740076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 1130533259848810532) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259766) (lf 9076861023945032040484) (lf 135805928259766) (lf 135805928259766)) (lf 123158389964846))) (node (node (node (lf 4764852231) (lf 1135039055815114819) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669463) (lf 109964048318536) (lf 135802102669463) (lf 135802102669463)) (node (lf 141302345474265) (lf 1130538759554515012) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 1153051260267364422) (lf 3440927) (lf 3440927))) (node (node (lf 14161207443) (lf 1135019265948090444) (lf 14161207443) (lf 14161207443)) (node (lf 140750441922748) (lf 90170355646472) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 882795691481792520) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 11611185285) (lf 112160387219532) (lf 11611185285) (lf 11611185285)) (node (lf 118760746303684) (lf 1071941932995690510) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856946225) (lf 9076861011850404134926) (lf 62129856946225) (lf 62129856946225)) (lf 95668451606574)) (node (node (lf 131403384971407) (lf 900815588220796974) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 972868789379727398) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693418338862825528) (lf 1071957873766367280) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 105565331415094))) (node (node (node (lf 145140366778372) (lf 810742500590780460) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953526455) (lf 1080980471687282772) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 1044953871208480856) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 1153052362060709992) (lf 3457327) (lf 3457327))) (node (node (lf 7822230218758660702340) (lf 900814493675225132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97926681115943859833552900) (lf 129752774836232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 1071957873766367240) (lf 16040943819) (lf 16040943819)) (lf 3211625)) (node (node (lf 12416508069) (lf 138548666662998) (lf 12416508069) (lf 12416508069)) (node (lf 5167947789) (lf 1130534358286712852) (lf 5167947789) (lf 5167947789)) (node (lf 140753663525096) (lf 891795194289455126) (lf 140753663525096) (lf 140753663525096)) (lf 131952335323248)) (node (node (lf 92487031301390908245950482) (lf 1135030263077634094) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 107762541953072) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 140753058463792) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 12886237270))))) (node (node (node (node (node (lf 90117) (lf 15033983168) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 105565196566580) (lf 16308953267) (lf 16308953267)) (node (lf 12618104419007622332438) (lf 138003205521456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3129462) (lf 140753461166128) (lf 3129462) (lf 3129462))) (node (node (lf 13624270987) (lf 94567664304172) (lf 13624270987) (lf 13624270987)) (node (lf 12416622745) (lf 131956429291632) (lf 12416622745) (lf 12416622745)) (node (lf 1990891) (lf 1130534362850115672) (lf 1990891) (lf 1990891)) (node (lf 3309873) (lf 1153055660864077932) (lf 3309873) (lf 3309873))) (node (node (lf 5838659603) (lf 123156846280748) (lf 5838659603) (lf 5838659603)) (node (lf 125907571875973) (lf 138005084798984) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930605) (lf 1071964470836232200) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 127555698213028) (lf 7379481350381815316524) (lf 127555698213028) (lf 127555698213028)) (node (lf 112713566560397) (lf 747682760361295894) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 1107967979624464406) (lf 16577880275) (lf 16577880275)) (lf 810742501865848876))) (node (node (node (lf 1335443) (lf 1080976071694614604) (lf 1335443) (lf 1335443)) (node (lf 101716973740181) (lf 123157382610996) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810643) (lf 1130512370469748792) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 8707755023276515573828) (lf 3449251) (lf 3449251))) (node (node (lf 918828891447050372) (lf 98965710880820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 8855392030659290234956) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733)) (lf 3391803)) (node (node (lf 101165338640532) (lf 98966247751732) (lf 101165338640532) (lf 101165338640532)) (node (lf 126457193447558) (lf 972862741059141644) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127590573) (lf 1099005860212703240) (lf 139104127590573) (lf 139104127590573)) (lf 3441021)) (node (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920480632667160590) (lf 137999715532836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135041812513849524) (lf 140748494602276) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1135014320024813612))) (node (node (node (lf 11074183301) (lf 1135023667417153620) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 1008918478931460150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761941) (lf 972885282054144068) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 9003083072441500418116) (lf 3244303) (lf 3244303))) (node (node (lf 9731948684) (lf 138551351181436) (lf 9731948684) (lf 9731948684)) (node (lf 16980091061) (lf 131956428636246) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 140753998405750) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 1368227) (lf 116561118691412) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 747682759824424974) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 7969885229540465754124) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12886237328)) (node (node (lf 1433647) (lf 7379517380278345973806) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1107975678689460260) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 1071947978161651750) (lf 7986913385) (lf 7986913385)) (lf 105565197197364))) (node (node (node (lf 11208351879) (lf 100065759854646) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925158) (lf 1135017070146060360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668568) (lf 1130531063107223622) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260709) (lf 9003056061838852423768) (lf 3260709) (lf 3260709))) (node (node (lf 10182981059645083369476) (lf 123159530569812) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 614467) (lf 16844718088) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 891803990382395400) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359067)) (node (node (lf 1368103) (lf 116558433779790) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 738675560972320788) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 7305793440084505690132) (lf 62129722695729) (lf 62129722695729)) (lf 109961363914819)) (node (node (lf 1071961176664260774) (lf 1008918478394589230) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 1130533259983028262) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056427) (lf 972886377069330480) (lf 2056427) (lf 2056427)) (lf 123157517459510)))) (node (node (node (node (lf 1106053) (lf 918844280247222307) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 7527172400960118521908) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 138004547862576) (lf 5973385289) (lf 5973385289)) (node (lf 141304224686273) (lf 8781532985775163473976) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5167751181) (lf 1135001673762045996) (lf 5167751181) (lf 5167751181)) (node (lf 172627352502314) (lf 1080973869248528456) (lf 172627352502314) (lf 172627352502314)) (node (lf 1990819) (lf 140754334449752) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 1153056760912593012) (lf 3424565) (lf 3424565))) (node (node (lf 100615582834835) (lf 900815593186852910) (lf 100615582834835) (lf 100615582834835)) (node (lf 7822338331541218279556) (lf 17181925384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110016382146554406048989228) (lf 972886377069330440) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3285391)) (node (node (lf 1400875) (lf 7379508371979579588652) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 882790749182656534) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 1153056754604359702) (lf 2007157) (lf 2007157)) (lf 900814494413422636))) (node (node (node (lf 872488965) (lf 116561319460942) (lf 872488965) (lf 872488965)) (node (lf 134702322573461) (lf 9298239976024551850036) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 1130531062167699512) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 1153030369411907652) (lf 3178761) (lf 3178761))) (node (node (lf 5301985295) (lf 918834389206007862) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150015983770) (lf 1135030265090900044) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 1130538762238869612) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 118759605084308) (lf 105565331324982) (lf 118759605084308) (lf 118759605084308)) (node (lf 57729259987013) (lf 1130533258238197772) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 1099008059235991560) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103)) (node (node (lf 90673421238059478307651620) (lf 8855337969871575646252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7583932489) (lf 891802896575283236) (lf 7583932489) (lf 7583932489)) (node (lf 974963) (lf 8707755005684329529380) (lf 974963) (lf 974963)) (lf 878301994572759086))) (node (node (node (lf 1105927) (lf 138546787303491) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 1008922876978036790) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 1062957274601717828) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8707836089169320017990) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 123158725263432) (lf 1204243) (lf 1204243)) (node (lf 12819292335) (lf 137998104625160) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 882786895388639240) (lf 16040927463) (lf 16040927463)) (lf 3244369)) (node (node (lf 55528894341157) (lf 138551351246972) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028745) (lf 882790748645785614) (lf 7047028745) (lf 7047028745)) (node (lf 1080995317913796782) (lf 9076770938758344933388) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 13087408214)) (node (node (lf 61026184060943) (lf 8855256906177794457646) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610133) (lf 91269867372582) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815033) (lf 8781532975879558823974) (lf 7986815033) (lf 7986815033)) (lf 98966985949236))) (node (node (node (lf 13356032135) (lf 10201727054) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 1080976073640771660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827427) (lf 1130534361642156102) (lf 827427) (lf 827427)) (node (lf 3211559) (lf 1153052360986968152) (lf 3211559) (lf 3211559))) (node (node (lf 99516071190661) (lf 131951059927126) (lf 99516071190661) (lf 99516071190661)) (node (lf 1663171) (lf 138001863180296) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 108856349163528) (lf 15638241481) (lf 15638241481)) (lf 3318163)) (node (node (lf 12282355879) (lf 138548666662990) (lf 12282355879) (lf 12282355879)) (node (lf 15772262603) (lf 882790749048438804) (lf 15772262603) (lf 15772262603)) (node (lf 141303419363565) (lf 8707908119275567382548) (lf 141303419363565) (lf 141303419363565)) (lf 116561320018004)) (node (node (lf 62125695688749) (lf 123156979892270) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 1130537658029604902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585662906428) (lf 1107994367903711280) (lf 1711436585662906428) (lf 1711436585662906428)) (lf 1135007172595253302)))) (node (node (node (node (lf 1597573) (lf 109956934729795) (lf 1597573) (lf 1597573)) (node (lf 31339638464533) (lf 1008918478797242420) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307448473) (lf 138005084799024) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304157569216) (lf 9003056044246666379320) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 112711552835723) (lf 95667175997486) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548443) (lf 9298113886230101524552) (lf 1548443) (lf 1548443)) (node (lf 7852597349) (lf 1130534363923857512) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 100065759912082) (lf 95667712868398) (lf 100065759912082) (lf 100065759912082)) (node (lf 1630279) (lf 738675560435449868) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 1098987168514752520) (lf 139104127639757) (lf 139104127639757)) (lf 3375481)) (node (node (lf 15772000427) (lf 864791195556429868) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 1130531059885998102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852433461) (lf 882795691481890852) (lf 7852433461) (lf 7852433461)) (lf 107213927071788))) (node (node (node (lf 2483134469) (lf 131954482479182) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025317) (lf 123158188703798) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 9076770969544670511172) (lf 3293449) (lf 3293449))) (node (node (lf 783705509597364358) (lf 1080963975791640630) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8389107765) (lf 1135023662652096590) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 1108016360619688046) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 761877) (lf 954863186761908278) (lf 761877) (lf 761877)) (node (lf 4899528713) (lf 1130537656284774412) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 140753461166088) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 130303739125901) (lf 9298077842039919706156) (lf 130303739125901) (lf 130303739125901)) (node (lf 184725470298184) (lf 1044925283906158628) (lf 184725470298184) (lf 184725470298184)) (node (lf 7986667575) (lf 8781695104366632828964) (lf 7986667575) (lf 7986667575)) (lf 918841538044854318))) (node (node (node (lf 4764803079) (lf 138553498501187) (lf 4764803079) (lf 4764803079)) (node (lf 11437512781245968695318) (lf 1080987068085960758) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353237) (lf 1098986071620747332) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 9003056051943247773766) (lf 3490077) (lf 3490077))) (node (node (lf 12013707411) (lf 954875280852942924) (lf 12013707411) (lf 12013707411)) (node (lf 106115624304824) (lf 137998641561608) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 747680004065902600) (lf 16577847527) (lf 16577847527)) (lf 3539285)) (node (node (lf 10773348927598900822020) (lf 123158725328968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906183) (lf 1044920335231418382) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407344877742) (lf 738668407435853838) (lf 131407344877742) (lf 131407344877742)) (lf 138551552508028)) (node (node (lf 11142328842871013457934) (lf 1080969475363045422) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102762974726248130400518164) (lf 1130511269750145062) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852466233) (lf 9076897053841562697766) (lf 7852466233) (lf 7852466233)) (lf 1080962877555081268))) (node (node (node (lf 1188989884648439812) (lf 131951597060208) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106115288719541) (lf 138551351017550) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 9076861061328427384936) (lf 3326247) (lf 3326247))) (node (node (lf 810731505810817156) (lf 1135039057157390448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926090784102505085681668) (lf 138003205521416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164705535279146) (lf 135247849455624) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3309923)) (node (node (lf 15503515783) (lf 1135023664531472468) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (node (lf 132507124990184) (lf 1153055654958497812) (lf 132507124990184) (lf 132507124990184)) (lf 15033720984)) (node (node (lf 167133284016172) (lf 123156979957806) (lf 167133284016172) (lf 167133284016172)) (node (lf 65426915254343) (lf 140754334040102) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224653533) (lf 1062977062656868400) (lf 141304224653533) (lf 141304224653533)) (lf 12885540931)))) (node (node (node (node (lf 1597575) (lf 112161125417036) (lf 1597575) (lf 1597575)) (node (lf 93089501971846011145191444) (lf 1080962874132250676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761939) (lf 17181925424) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 9076897063737167347768) (lf 3187075) (lf 3187075))) (node (node (lf 774698310208405636) (lf 900818891184865332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564827) (lf 1080987069293920328) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 1130538761970434152) (lf 7315693605) (lf 7315693605)) (lf 3178809)) (node (node (lf 101715094462613) (lf 105565197107252) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821732469624815622) (lf 828747552983023628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091597) (lf 1062968266563715080) (lf 139104396091597) (lf 139104396091597)) (lf 3219847)) (node (node (lf 1417261) (lf 900825490133680172) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1107970730551590934) (lf 7449731143) (lf 7449731143)) (node (lf 139104664461525) (lf 1062939679261065252) (lf 139104664461525) (lf 139104664461525)) (lf 123158389948460))) (node (node (node (lf 4630814725) (lf 116561319477332) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759972) (lf 900819986804178998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 1130538758749208632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522827) (lf 1153049061109858372) (lf 3522827) (lf 3522827))) (node (node (lf 95667176464518) (lf 116561118625876) (lf 95667176464518) (lf 95667176464518)) (node (lf 12953559221) (lf 138553498501198) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 1108019659154571380) (lf 7986815079) (lf 7986815079)) (lf 3227975)) (node (node (lf 303139) (lf 1135007171857055798) (lf 303139) (lf 303139)) (node (lf 5973286981) (lf 698139315632504846) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 7305649320498383061004) (lf 7584210991) (lf 7584210991)) (lf 94568939913260)) (node (node (lf 1062952877763674276) (lf 1080987067414872108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 1071946881670430756) (lf 16309199059) (lf 16309199059)) (node (lf 16577872054) (lf 9003083054849314373668) (lf 16577872054) (lf 16577872054)) (lf 1080959579020197934))) (node (node (node (lf 2617434119) (lf 1135039060579942512) (lf 2617434119) (lf 2617434119)) (node (lf 100617327796375) (lf 954873085050912840) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564942040) (lf 140750642962500) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 9076870049835984470086) (lf 3490079) (lf 3490079))) (node (node (lf 7748434236364146507923) (lf 116557896908878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922744) (lf 137999715434504) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 891802890870751240) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 12148056197) (lf 112160387285068) (lf 12148056197) (lf 12148056197)) (node (lf 127556839325892) (lf 1130534357884059662) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584211049) (lf 9076870019049658892302) (lf 7584211049) (lf 7584211049)) (lf 98966986489908)) (node (node (lf 105015105872015) (lf 900815588757667886) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007239381) (lf 1130522264866586662) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693418338862694456) (lf 1107986671322202160) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 900827140072210486))) (node (node (node (lf 1138699) (lf 819749699845537836) (lf 1138699) (lf 1138699)) (node (lf 106115288719513) (lf 1135023667215827028) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 1130531064315183192) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 9076897090125446414440) (lf 3506479) (lf 3506479))) (node (node (lf 954862087049461892) (lf 918828892184739884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747322053) (lf 138004547862536) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943787) (lf 891820483057057800) (lf 16040943787) (lf 16040943787)) (lf 3309929)) (node (node (lf 15637733541) (lf 131956428963952) (lf 15637733541) (lf 15637733541)) (node (lf 7315496973) (lf 140747891441684) (lf 7315496973) (lf 7315496973)) (node (lf 1990771) (lf 972859988790083606) (lf 1990771) (lf 1990771)) (lf 138549405089916)) (node (node (lf 12282405043) (lf 1008906384169156660) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 138001863180336) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 1071986461069115440) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 12885606467))))) (node (node (node (node (node (lf 90119) (lf 131954281152579) (lf 90119) (lf 90119)) (node (lf 16308920467) (lf 123158188687412) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 127553751547952) (lf 1777753) (lf 1777753)) (node (lf 3129454) (lf 1108019656671526960) (lf 3129454) (lf 3129454))) (node (node (lf 7453250302387237781643) (lf 954857688666898476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953526425) (lf 138553499058300) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 1130537661385048152) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 1153056760375722092) (lf 3162419) (lf 3162419))) (node (node (lf 47832446984211) (lf 1080958478770372652) (lf 47832446984211) (lf 47832446984211)) (node (lf 125908377247941) (lf 135250333057032) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722466349) (lf 1098986069003108360) (lf 62129722466349) (lf 62129722466349)) (lf 3309933)) (node (node (lf 15570616484) (lf 7527055302971760164908) (lf 15570616484) (lf 15570616484)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 8707908120375079010326) (lf 16577880243) (lf 16577880243)) (lf 810742495423397932))) (node (node (node (lf 1597587) (lf 1080976073842098252) (lf 1597587) (lf 1597587)) (node (lf 134702591025331) (lf 1080962874132316212) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810635) (lf 972878684984377400) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8781541999571487998020) (lf 3482023) (lf 3482023))) (node (node (lf 918828891648401540) (lf 123157383086132) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400987) (lf 123158993223756) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 1099008061853302892) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 118757524684948) (lf 123157383151668) (lf 118757524684948) (lf 118757524684948)) (node (lf 1646665) (lf 1044920335097200652) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 1108013059601661960) (lf 139104127393965) (lf 139104127393965)) (lf 3473789)) (node (node (lf 59926672416805) (lf 900814488709169196) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231113) (lf 828752501791981604) (lf 5302231113) (lf 5302231113)) (node (lf 1103514964915290292) (lf 7305793448880598712356) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 810743601377476654))) (node (node (node (lf 13221666949) (lf 15033090115) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 8855355989767643299894) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 1130522266879852612) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 9076870048736472842308) (lf 3195157) (lf 3195157))) (node (node (lf 9731948684) (lf 918844284810657864) (lf 9731948684) (lf 9731948684)) (node (lf 16980091053) (lf 138553498501206) (lf 16980091053) (lf 16980091053)) (node (lf 7986798663) (lf 140754334695542) (lf 7986798663) (lf 7986798663)) (lf 3457359)) (node (node (lf 1400995) (lf 12886147158) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 85221681004558) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 8707754992490189996044) (lf 132507192090799) (lf 132507192090799)) (lf 112159850332195)) (node (node (lf 26941189349415) (lf 819750794927980590) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 1130538757407031332) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913369) (lf 1107976775717486630) (lf 7986913369) (lf 7986913369)) (lf 98966985883700))) (node (node (node (lf 13355835527) (lf 12886147216) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 112163071574092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589652184) (lf 1062958374113345606) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309861) (lf 9076843038133824847960) (lf 3309861) (lf 3309861))) (node (node (lf 99516071190675) (lf 1080980468466057300) (lf 99516071190675) (lf 99516071190675)) (node (lf 680003) (lf 101165472088072) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 972868784883023880) (lf 16175145191) (lf 16175145191)) (lf 3391835)) (node (node (lf 10846928735012479320070) (lf 10201251918) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302231115) (lf 747682760227078164) (lf 5302231115) (lf 5302231115)) (node (lf 7584194609) (lf 8560172037099036901396) (lf 7584194609) (lf 7584194609)) (lf 10939990094)) (node (node (lf 1071952929991475342) (lf 8855355985369596788782) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 1071947981182058534) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1044943972181000240) (lf 2072701) (lf 2072701)) (lf 123157516673078)))) (node (node (node (node (lf 1138821) (lf 918844280247222339) (lf 1138821) (lf 1138821)) (node (lf 31339638579221) (lf 1008916279773954100) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205854937160) (lf 130852286480432) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141304224555201) (lf 8560262128882793775160) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 9887797121270128132100) (lf 900815592649981998) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564861) (lf 1135017065582280776) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 1062977065811017832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506485)) (node (node (lf 100615582834823) (lf 918829991696367662) (lf 100615582834823) (lf 100615582834823)) (node (lf 8412634141899923931268) (lf 698136016963354636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091627) (lf 1044943972181000200) (lf 139104396091627) (lf 139104396091627)) (lf 3342703)) (node (node (lf 3154485291) (lf 7527082324569524437036) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464516) (lf 1130511268676403222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679253) (lf 747687701318516772) (lf 7852679253) (lf 7852679253)) (lf 918828892922937388))) (node (node (node (lf 1409359877) (lf 5772001347) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447589) (lf 900825490804768822) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 1062950677531951160) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 8560262135479863541828) (lf 3211529) (lf 3211529))) (node (node (lf 9961593105863866925062) (lf 100065222443062) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548349) (lf 9298239989218691383372) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 140754334613612) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 1269907) (lf 900819991233364022) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 1071941932861472780) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368015970476) (lf 1108015258624950280) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3383707)) (node (node (lf 90673421238059478307651596) (lf 9298059827641410191404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 184723188580424) (lf 1130512369127571492) (lf 184723188580424) (lf 184723188580424)) (node (lf 974951) (lf 8781541981979301953572) (lf 974951) (lf 974951)) (lf 900815593925050414))) (node (node (node (lf 1006706695) (lf 131956429054064) (lf 1006706695) (lf 1006706695)) (node (lf 30239992635415) (lf 8855392018564662329398) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 1130533261996294212) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8781623065464292442182) (lf 3375389) (lf 3375389))) (node (node (lf 1543675923) (lf 1080973871396290632) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550638) (lf 85221680726024) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577798375) (lf 891794094777597960) (lf 16577798375) (lf 16577798375)) (lf 3375445)) (node (node (lf 10773132750418740527108) (lf 918844285347528776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 1130511268139532302) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080995317913796782) (lf 9076861010750892507148) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15033983120)) (node (node (lf 25841409253391) (lf 918839888777412654) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 137999849750566) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986683961) (lf 7969885243834116915238) (lf 7986683961) (lf 7986683961)) (lf 107214464008244))) (node (node (node (lf 891803995751956615) (lf 116558434271316) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1515577) (lf 1135019269169315916) (lf 1515577) (lf 1515577)) (node (lf 843843) (lf 1098987171132375110) (lf 843843) (lf 843843)) (node (lf 3227943) (lf 9076897081329353392216) (lf 3227943) (lf 3227943))) (node (node (lf 117108257235077) (lf 138548129792086) (lf 117108257235077) (lf 117108257235077)) (node (lf 1728707) (lf 108862053597192) (lf 1728707) (lf 1728707)) (node (lf 16175145161) (lf 118753161773064) (lf 16175145161) (lf 16175145161)) (lf 3514795)) (node (node (lf 11745419399) (lf 116558433796180) (lf 11745419399) (lf 11745419399)) (node (lf 13758980235) (lf 1130511268542185492) (lf 13758980235) (lf 13758980235)) (node (lf 141303419363561) (lf 9076843000750429503508) (lf 141303419363561) (lf 141303419363561)) (lf 10939990102)) (node (node (lf 167129056133164) (lf 1080959575597367342) (lf 167129056133164) (lf 167129056133164)) (node (lf 9002984002601856041108) (lf 1107976778201088038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585126035516) (lf 1062968266563715120) (lf 1711436585126035516) (lf 1711436585126035516)) (lf 109964048269379)))) (node (node (node (node (lf 1138823) (lf 109964249710664) (lf 1138823) (lf 1138823)) (node (lf 64325255864357) (lf 8855355988668131672116) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622395033) (lf 135250333057072) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304157438144) (lf 9076843020541638803512) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 95117487743109) (lf 123156980432942) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056381) (lf 123158724788296) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 1099005862830047336) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 819738705199775878) (lf 123156980498478) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 47834058006599) (lf 1130493675819008012) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127639725) (lf 1107994367903711240) (lf 139104127639725) (lf 139104127639725)) (lf 3424633)) (node (node (lf 11745452171) (lf 7379517379178834346028) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1062934734277804054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 891802890870849572) (lf 68727329169461) (lf 68727329169461)) (lf 954857689941966892))) (node (node (node (lf 4630618117) (lf 138546787237955) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025301) (lf 1080969475899916342) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 1098979474550980664) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 1153040265016705092) (lf 3326217) (lf 3326217))) (node (node (lf 79174434898054) (lf 109964048859208) (lf 79174434898054) (lf 79174434898054)) (node (lf 499757) (lf 15033090126) (lf 499757) (lf 499757)) (node (lf 15369543845) (lf 1130538762373087342) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 1279072875734794252) (lf 100065759379510) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57730333745223) (lf 1107970729880502284) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211051) (lf 8781289767206029213708) (lf 7584211051) (lf 7584211051)) (lf 3506559)) (node (node (lf 103915460010125) (lf 1080958476085739564) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470281800) (lf 1130531060825522212) (lf 184725470281800) (lf 184725470281800)) (node (lf 7986667575) (lf 9076843009546522525732) (lf 7986667575) (lf 7986667575)) (lf 107214061289518))) (node (node (node (lf 1543626759) (lf 138553499082876) (lf 1543626759) (lf 1543626759)) (node (lf 101717107859607) (lf 1135030263614505014) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (node (lf 3522845) (lf 9076843028238220197958) (lf 3522845) (lf 3522845))) (node (node (lf 14161191059) (lf 123158993698892) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151800) (lf 85222217662472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 891795194289242120) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 88255274414894044026257412) (lf 1080973871933161544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906181) (lf 1130531059349127182) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 7969885230639977381902) (lf 1974385) (lf 1974385)) (lf 94568939978796)) (node (node (lf 11142328842320922066958) (lf 1135012670891589678) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311307530437) (lf 891803996086911014) (lf 119311307530437) (lf 119311307530437)) (node (lf 7047159865) (lf 1153055656166457382) (lf 7047159865) (lf 7047159865)) (lf 1080962874132160564))) (node (node (node (lf 1188989884648439812) (lf 138548666826876) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416639157) (lf 116561118150740) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 140750777180230) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 1153051262549065832) (lf 3375405) (lf 3375405))) (node (node (lf 954846693886673028) (lf 810742501127651372) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681079912863791333380) (lf 127553751547912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 882806686598234120) (lf 16040960235) (lf 16040960235)) (lf 3342691)) (node (node (lf 100617059360903) (lf 15033630806) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167996997) (lf 1062934734143586324) (lf 5167996997) (lf 5167996997)) (node (lf 140753663541484) (lf 738672805482364950) (lf 140753663541484) (lf 140753663541484)) (lf 15033630787)) (node (node (lf 1466419) (lf 1080959575597432878) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 101165472088112) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131228) (lf 1071984262045827120) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 13087801422)))) (node (node (node (node (lf 1204363) (lf 954875284275494988) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 1135006070466002996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 680011) (lf 882806692436803640) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 1153056756886061112) (lf 3195139) (lf 3195139))) (node (node (lf 918813498284261508) (lf 918833289694380084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2056383) (lf 1135030264822464584) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 140753058881640) (lf 7852564549) (lf 7852564549)) (lf 3227961)) (node (node (lf 119307280507029) (lf 900818891721736244) (lf 119307280507029) (lf 119307280507029)) (node (lf 126457260597442) (lf 882790748511567884) (lf 126457260597442) (lf 126457260597442)) (node (lf 139104396091565) (lf 1071975465952673800) (lf 139104396091565) (lf 139104396091565)) (lf 3375485)) (node (node (lf 26941055131685) (lf 105564659695660) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302181903) (lf 747687708499165220) (lf 5302181903) (lf 5302181903)) (node (lf 139104664330421) (lf 1071946878650023972) (lf 139104664330421) (lf 139104664330421)) (lf 1080958479508570156))) (node (node (node (lf 10000375941) (lf 123159530987604) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 1008916279908171830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 140754334187576) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8781713136357328388164) (lf 3195149) (lf 3195149))) (node (node (lf 95667109314694) (lf 12886081622) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953559213) (lf 1080980466318360660) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 1130538762775740532) (lf 7047274567) (lf 7047274567)) (lf 3260743)) (node (node (lf 319523) (lf 109964048924744) (lf 319523) (lf 319523)) (node (lf 7047028805) (lf 698140415144149006) (lf 7047028805) (lf 7047028805)) (node (lf 62129856700463) (lf 7969732107153134878732) (lf 62129856700463) (lf 62129856700463)) (lf 95668451541038)) (node (node (lf 1062944631225090188) (lf 1135030262943416364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1130534359360454692) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259766) (lf 9076870031144286797860) (lf 135805928259766) (lf 135805928259766)) (lf 1080971124630487086))) (node (node (node (lf 4764917767) (lf 94568201715756) (lf 4764917767) (lf 4764917767)) (node (lf 105015642742935) (lf 109964048384072) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958095064) (lf 140754334285892) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178789) (lf 1153056757825585222) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 131951059927118) (lf 1220629) (lf 1220629)) (node (lf 140750441906360) (lf 91269867290632) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 972867685371379720) (lf 15503777959) (lf 15503777959)) (lf 3539287)) (node (node (lf 15369281669) (lf 123158993764428) (lf 15369281669) (lf 15369281669)) (node (lf 1044953874296258756) (lf 1098963530759962638) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856913457) (lf 1153056754067488782) (lf 62129856913457) (lf 62129856913457)) (lf 100066498117686)) (node (node (lf 131403384938639) (lf 1008916279371300910) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 1044926383417786406) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693418338057388088) (lf 891820483057057840) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 100066497511478))) (node (node (node (lf 1006739467) (lf 105564660170796) (lf 1006739467) (lf 1006739467)) (node (lf 12416639129) (lf 15033958486) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 1062968269717995608) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 9076870070726705397868) (lf 3178801) (lf 3178801))) (node (node (lf 954862087250813060) (lf 94568201175084) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 112713432342661) (lf 130852286480392) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444023324234301610) (lf 972885277557686280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342697)) (node (node (lf 15637880999) (lf 138553498730620) (lf 15637880999) (lf 15637880999)) (node (lf 59928551661581) (lf 140754333892628) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 1044917583901753366) (lf 7986913395) (lf 7986913395)) (lf 138551552573564)) (node (node (lf 12148170899) (lf 8855256909476329340980) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 108862053597232) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9335178535360133824700) (lf 1108015258624950320) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 13087801430))))) (node (node (node (node (node (lf 155655) (lf 131954483134576) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 1080969475765698612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 138004279394352) (lf 5973401685) (lf 5973401685)) (node (lf 25636552814) (lf 140753863868464) (lf 25636552814) (lf 25636552814))) (node (node (lf 1155085) (lf 123156846215212) (lf 1155085) (lf 1155085)) (node (lf 864792845495992472) (lf 8855355999663247949896) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925283) (lf 1108004265991782488) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 9076897093423981297774) (lf 3375413) (lf 3375413))) (node (node (lf 5838921751) (lf 1135001674298916908) (lf 5838921751) (lf 5838921751)) (node (lf 117111747289221) (lf 138005219033096) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792233005) (lf 1107993268392067080) (lf 68726792233005) (lf 68726792233005)) (lf 3162479)) (node (node (lf 15570763942) (lf 1008901985585709100) (lf 15570763942) (lf 15570763942)) (node (lf 130306960629957) (lf 85222217875478) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 9076843001849941131286) (lf 16309182643) (lf 16309182643)) (lf 819749701120606252))) (node (node (node (lf 7158066364012550996100) (lf 1135019267223158860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517816152213) (lf 1080987067951743028) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 1130522266074546232) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 9002902928456405270596) (lf 3514795) (lf 3514795))) (node (node (lf 1171471) (lf 1135006071808557108) (lf 1171471) (lf 1171471)) (node (lf 2056363) (lf 1080976068271849548) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 1130537662727225452) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 972878684850667668) (lf 1080962876816883764) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4899528773) (lf 1130531059214909452) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167116) (lf 140753058463752) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506557)) (node (node (lf 59926672416781) (lf 7822320301741961707564) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583948877) (lf 882795697320525860) (lf 7583948877) (lf 7583948877)) (node (lf 1135041811574325428) (lf 8781532974780047196196) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 819750800632234030))) (node (node (node (lf 13221798021) (lf 15033983062) (lf 13221798021) (lf 13221798021)) (node (lf 31339772796967) (lf 1080963973643878454) (lf 31339772796967) (lf 31339772796967)) (node (lf 761933) (lf 1044942876092203076) (lf 761933) (lf 761933)) (node (lf 3277077) (lf 1153052359644790852) (lf 3277077) (lf 3277077))) (node (node (lf 1187982) (lf 109960827093064) (lf 1187982) (lf 1187982)) (node (lf 12953575607) (lf 1135039062526099568) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1062926485121237000) (lf 7986798631) (lf 7986798631)) (lf 3178833)) (node (node (lf 1466531) (lf 15033958552) (lf 1466531) (lf 1466531)) (node (lf 7047159881) (lf 137998239137806) (lf 7047159881) (lf 7047159881)) (node (lf 132507192058031) (lf 1153030365653811212) (lf 132507192058031) (lf 132507192058031)) (lf 112163273441356)) (node (node (lf 26941189316623) (lf 819750795464851502) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610181) (lf 140748495478820) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913337) (lf 8781478932684030279718) (lf 7986913337) (lf 7986913337)) (lf 954862087988478004))) (node (node (node (lf 11208417415) (lf 109961364504648) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 112163071639628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 9076861052532334362712) (lf 3326245) (lf 3326245))) (node (node (lf 117108257235091) (lf 1135023663994601556) (lf 117108257235091) (lf 117108257235091)) (node (lf 1614019) (lf 138001057775624) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 1071947978161569800) (lf 15638257865) (lf 15638257865)) (lf 3440987)) (node (node (lf 10847144907794593103878) (lf 15033630798) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7181279307) (lf 1130494775867523092) (lf 7181279307) (lf 7181279307)) (node (lf 7584161841) (lf 9002893894868871446548) (lf 7584161841) (lf 7584161841)) (lf 13087473742)) (node (node (lf 1071961176664260750) (lf 954858784151945262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406084) (lf 1130534359494672422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585663037532) (lf 1062958370958917680) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 123158390030390)))) (node (node (node (node (lf 1204357) (lf 918844288233209928) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 8855337974269622157364) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622493385) (lf 138004682096688) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303419248833) (lf 9002983986652628320312) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 95117487743115) (lf 918829991159496750) (lf 95117487743115) (lf 95117487743115)) (node (lf 1548467) (lf 1008922878185996360) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 819738705199775878) (lf 95667712802862) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8412670170696942895236) (lf 698139315498287116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873101) (lf 1062958370958917640) (lf 132507057873101) (lf 132507057873101)) (lf 3482023)) (node (node (lf 11745468587) (lf 1008905284120641580) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 891797948437413910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566549) (lf 9076545771971115532324) (lf 8389566549) (lf 8389566549)) (lf 918841537910636588))) (node (node (node (lf 2483101701) (lf 13086933070) (lf 2483101701) (lf 2483101701)) (node (lf 103916265447573) (lf 918839889314283574) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (node (lf 3227913) (lf 8707836088069808390212) (lf 3227913) (lf 3227913))) (node (node (lf 96216999387275) (lf 100065222508598) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094074925) (lf 123159530078286) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 1099009161364930670) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 1269899) (lf 918834389742878774) (lf 1269899) (lf 1269899)) (node (lf 5973286983) (lf 1130534357749841932) (lf 5973286983) (lf 5973286983)) (node (lf 9298226494919463764140) (lf 140753326931976) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408255)) (node (node (lf 90673421238057828838834188) (lf 918828887218683948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513271052682756168) (lf 972867689868099620) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 974935) (lf 8707836070477622345764) (lf 974935) (lf 974935)) (lf 900827139535339566))) (node (node (node (lf 1543577607) (lf 131956429316208) (lf 1543577607) (lf 1543577607)) (node (lf 65424633159703) (lf 123157516828726) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 1071964473856475204) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 1153040265150922822) (lf 3391773) (lf 3391773))) (node (node (lf 3422740499) (lf 1135017066924834888) (lf 3422740499) (lf 3422740499)) (node (lf 141300197744825) (lf 137998238859272) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 1044916484389896200) (lf 15638257863) (lf 15638257863)) (lf 3391829)) (node (node (lf 10773348927599370608674) (lf 109961363963976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 119310502125765) (lf 891797947900542990) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957436268718) (lf 1153051256375050252) (lf 131957436268718) (lf 131957436268718)) (lf 131951059927075)) (node (node (lf 61026049777679) (lf 105564793847854) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 1130504672680280102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852597337) (lf 8707908129171172032550) (lf 7852597337) (lf 7852597337)) (lf 123157383241780))) (node (node (node (lf 145136138895364) (lf 10201727062) (lf 145136138895364) (lf 145136138895364)) (node (lf 3825655861) (lf 15033958478) (lf 3825655861) (lf 3825655861)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 1153056759033544792) (lf 3260711) (lf 3260711))) (node (node (lf 117110136316053) (lf 131956428898416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1613893) (lf 138001997414408) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 127550328537096) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162467)) (node (node (lf 15503581351) (lf 123159530635348) (lf 15503581351) (lf 15503581351)) (node (lf 15772246155) (lf 891797948303196180) (lf 15772246155) (lf 15772246155)) (node (lf 141303419347177) (lf 9076861015148939018260) (lf 141303419347177) (lf 141303419347177)) (lf 10201251907)) (node (node (lf 1369155862660497452) (lf 1008922876441165870) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002017000365523092) (lf 1130538757541249062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088509751603462204) (lf 1071975465952673840) (lf 14020088509751603462204) (lf 14020088509751603462204)) (lf 109964250579016)))) (node (node (node (node (lf 1204359) (lf 123158725681224) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 954862082686828596) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866671256) (lf 138005219033136) (lf 123159866671256) (lf 123159866671256)) (node (lf 141303352131776) (lf 9076861034940148318264) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 112709673787525) (lf 1080959577745129518) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564851) (lf 1080973869248593992) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 1130537662458789992) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 100065759912070) (lf 1080959578282000430) (lf 100065759912070) (lf 100065759912070)) (node (lf 98530627489893313900199942) (lf 747682759690207244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823949) (lf 140750776483848) (lf 132507057823949) (lf 132507057823949)) (lf 3449251)) (node (node (lf 15772016811) (lf 7527091331768779194412) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097415308) (lf 1071941933532561430) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664576213) (lf 972867685371478052) (lf 139104664576213) (lf 139104664576213)) (lf 94568939438124))) (node (node (node (lf 2483200005) (lf 138551552344142) (lf 2483200005) (lf 2483200005)) (node (lf 134702322458773) (lf 1135012671428460598) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1130537659237564472) (lf 2056395) (lf 2056395)) (node (lf 3457291) (lf 8707908145663846449220) (lf 3457291) (lf 3457291))) (node (node (lf 783705509597364358) (lf 112163072114764) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8389107757) (lf 131948912230478) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 140753461534830) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 188431) (lf 123157517369398) (lf 188431) (lf 188431)) (node (lf 48933166964745) (lf 1130538755796418572) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211047) (lf 9076437672385918910476) (lf 7584211047) (lf 7584211047)) (lf 3539327)) (node (node (lf 130303739076749) (lf 1008922876306948140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1062939682415673380) (lf 1728595) (lf 1728595)) (node (lf 16577872102) (lf 8781713118765142343716) (lf 16577872102) (lf 16577872102)) (lf 123156980588590))) (node (node (node (lf 2617368583) (lf 1135039058432458864) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669479) (lf 918844288031883336) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345490649) (lf 1107993270875504708) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359007) (lf 9076861042636729712710) (lf 3359007) (lf 3359007))) (node (node (lf 12013723795) (lf 1080976070419546188) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 137998775795720) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 90163174998024) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 12148121765) (lf 1135017067461705800) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874296258756) (lf 1062934733740933134) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211053) (lf 8781623034677966864398) (lf 7584211053) (lf 7584211053)) (lf 95667712540707)) (node (node (lf 131403384971431) (lf 7527172397661583638574) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771155) (lf 1130512369261789222) (lf 134704738771155) (lf 134704738771155)) (node (lf 1693418338862825560) (lf 1153056755678101542) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 1135006073083625524))) (node (node (node (lf 145140366778374) (lf 783720902826508332) (lf 145140366778374) (lf 145140366778374)) (node (lf 101717107974297) (lf 123159530963028) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876163) (lf 140754334302278) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 9076870068527682142312) (lf 3457325) (lf 3457325))) (node (node (lf 954862087250813074) (lf 105564660236332) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97926681115941660810297348) (lf 138004279394312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 891813885987192840) (lf 15906726091) (lf 15906726091)) (lf 3178857)) (node (node (lf 8486322024707295297670) (lf 131951596798038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315497029) (lf 1071941933398343700) (lf 7315497029) (lf 7315497029)) (node (lf 140753663541480) (lf 7305658333195195957270) (lf 140753663541480) (lf 140753663541480)) (lf 15033983128)) (node (node (lf 3691421747) (lf 1080987067549089838) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 138001057775664) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513900345131196) (lf 1108013059601662000) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 116561320345684)))) (node (node (node (node (lf 1335435) (lf 112155958018115) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 1008922876843819060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 190221686292554) (lf 1130511270958104632) (lf 190221686292554) (lf 190221686292554)) (node (lf 3219847) (lf 7969885260326791331908) (lf 3219847) (lf 3219847))) (node (node (lf 7527046280383705464964) (lf 98965710815284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466539) (lf 9298239987019668127816) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 140754334580840) (lf 7852564517) (lf 7852564517)) (lf 3277113)) (node (node (lf 119309428007063) (lf 918833290231250996) (lf 119309428007063) (lf 119309428007063)) (node (lf 109964519030918) (lf 891797947766325260) (lf 109964519030918) (lf 109964519030918)) (node (lf 132507057627309) (lf 140751984590856) (lf 132507057627309) (lf 132507057627309)) (lf 3391869)) (node (node (lf 59926403964941) (lf 123158188621868) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731087) (lf 1130494776941264932) (lf 7449731087) (lf 7449731087)) (node (lf 1135041812513980628) (lf 1098968476816900132) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1080971124496269356))) (node (node (node (lf 11074117765) (lf 1080980466318344259) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 8855337975369133785142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820749) (lf 891820488761327684) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 9076861041537218084932) (lf 3244301) (lf 3244301))) (node (node (lf 9731948684) (lf 15033958544) (lf 9731948684) (lf 9731948684)) (node (lf 16980123837) (lf 1080987070099226708) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 140753864188020) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 417827) (lf 112163072180300) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 738675560569667598) (lf 4899512329) (lf 4899512329)) (node (lf 7449927727) (lf 891789696731316236) (lf 7449927727) (lf 7449927727)) (lf 107214464483380)) (node (node (lf 1062952877763674252) (lf 1008905284254859310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 1098968479434702884) (lf 16309182611) (lf 16309182611)) (node (lf 16577773750) (lf 1153052357497307172) (lf 16577773750) (lf 16577773750)) (lf 1135002774548742190))) (node (node (node (lf 4765048839) (lf 95667713343534) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 123158725656648) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942040) (lf 972886381565771846) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 8707908156658962727000) (lf 3195173) (lf 3195173))) (node (node (lf 5704425491) (lf 138548129792078) (lf 5704425491) (lf 5704425491)) (node (lf 565315) (lf 137999849668616) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1071946878649925640) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 99517413499013) (lf 1080976070956417100) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557845983430) (lf 1107970730014720014) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584210993) (lf 738671705970737172) (lf 7584210993) (lf 7584210993)) (lf 12886237336)) (node (node (lf 131404458745999) (lf 8855337970971087274030) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 1130531060959739942) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072827) (lf 972885277557686320) (lf 2072827) (lf 2072827)) (lf 100066497577014))) (node (node (node (lf 9814001136676590682123) (lf 900814493138354220) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 12953526453) (lf 131954281152598) (lf 12953526453) (lf 12953526453)) (node (lf 1892547) (lf 1130533263338471512) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 1153052362329145452) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 954857689203769388) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 138004682096648) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941613) (lf 1044942872669356040) (lf 1941613) (lf 1941613)) (lf 3391851)) (node (node (lf 15637880997) (lf 1135039057694261360) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939107644646129676) (lf 738675561106538518) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 1062931982679670806) (lf 16577896691) (lf 16577896691)) (lf 783720904101576748)) (node (node (lf 16308936883) (lf 900825490670551092) (lf 16308936883) (lf 16308936883)) (node (lf 12618104419557713788950) (lf 138001997414448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 25636552814) (lf 140753326932016) (lf 25636552814) (lf 25636552814)) (lf 15033958563))))))
set_option maxRecDepth 524288 in
private def p29955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d360b381f10cd33d343344fff899a3f32324c7190c913ff612481689fdf0b9c0208fee9ff709640894079827a01e27fcc4f10a153fde01e8e9a9feb11fc24080269fe70b841278fa31f963eee7dd86be9fe30ba4251804106a23fbe1c5830c87130e241c1843a9fcb129c7f2432185d213341904fed80a63efa7f5c58105553fa62b48f8a9fcf0f9411a85a49edf04f40288079898e3dba03bc077000201e27f2c35109dd3f8e16f803105ed3f8608d8f029fbf15a4265854c9fbb15a47844fdb810e03227e4c2e71f913f662b4854c9f5b3eb42934f598afe17c42cf46b19eb21ac27ebc031078d3f5626783229fa704f4263824f02d13f462678fcf85d20c861a983209f9b15fc2db4fc9808a3f227e5c13d099205a27e4c355061d3d7609e82491eba01da7e3c1c702cd3f1609e84c902d209142de4fc3838602f27e0c6bf1f76059a7dfc2e1098a0fcc18d4fbd8c5601d27ddc6eb0ce13ee6216838c9f6f134c76984830a953ed624185529f673cf437b4fb18392059a7d7c5291f5b120c2cf43c785be12741e382f69f5701ac7834fa98afe12c42464fa787920bda2a8c2e70aa13e96127870a9f4713141fd831a9f4301d4134c6eb0c65099e133829704d13cb609d8f2c8e1704f43854f9f8cda190e38886429f3b003c005810e9f37002c0884f99827a059c7cbcf4300e91c2e25f805b02d1192e174831c84870424337870b0c9508fe0328320822f090c147823e8227045c00b81129f2b034407945a78896168e207845c8a63169c23a85a28a5b14c4239852c9f27113c30484608cef1c9438786769f2316442c98a7a9f1f184c2314f8d896a05827c5c4f50a953e262bf85a09f0f15fc25885a09f0b0b2c1304f838916009a7c0c0d102213dfe23884730a953df6256838b0a611bf635586fc82a304ec01981a902a13dee0688081004d16fe2bf85a48b7716ec23e85be82ef050c26d817688cb0b2477e446388ca108423147378e6e1aa614586ad0d513de639886958e2e1a522c4c3bb0b113dde04080b48447088c0794f7586321ae403b4f7380a63d427b8c4cb0a913dbe12581689edb0b241694f6b838615327b4c019091939b6264831985c20c62708ce6d0ba2173c7084e6d9c3617547364f6785c2017c18d4e0d8b8e17147064f6585260a940dc4f63808a03d27b0c14309ae12327afc13d049e01bc7aec1691e87153c31548e780be229e1998f429143239c453858f1141239e2c8859311cd3d6e039865f8cbe3d6638d862c8d031c443404f5789c6059c7aac54f0ded3d3638c867c9e873d0c7a680729ea73cf43634f5185c20c647a7c0730d731ae47a6c7190c553d2e00b801d01693d261a5833115dd3d1e0c781e09e8b0f3c39186d18e2e1b422c1c48d0bc2160c21d4f4385c204f433486b902d216cc18d4f4186aa13ba38ac7230bb6188e311871485eb0b7c17a4f3f8cba3cf638c86b89e7710a421c838e9e7304ec0a84f3783c2153279ac86f020e218a799c16d0a993cc626584ee9e5f0b7c24a833d05e93cb61098497006e054a052c59d0bf10286050800d01493cae22882fb071d166e2cd859709193ca615b85070bd917ee778865885bb11542fd40fd8bbe17e42fd857f0956123207bc0f7001e03f216dc2dd051a0b6a30fc04506151876004861f0c393bee0348efa9e4f129c1844f25892e0542791c25f1e253c8626c8f1f8afe09642de420384060aaa78ec01d02211a7e385869e9e370b9c0a08047004d3c661a88f108c8b1c6c32247078e321c1a5adcb5b16b210ea78bc4b5008e0c3235ac6eb0d693c5638d865e9e2715fc2de4f11899e3c3a333c0d3055518863108666810b04bc04246e18e161b8218fc2e9063d3c3e17483209e1b135426e81e29e0f0ba47834f0b82b2009a784c4f50a913c1e26e83209e0b050c0bb4f0381a2043a780c0e701da009a77fc4830b413bf60c781e69df71364191c2e906453be61748ef789ba0c8a31fc7110c7d3bd615f82d88c8f1c2c32347038e221c0a347c57f0b3d18a6314868e9de7177c2fd46d58e361ac2362c72d0da9189631286c48db71bb436d4ef18c461b62777c6b50dd61992776c45507293bae15e8ec49dd31a2c38b86509dcf1ac438d86f89dcb04bc05a4ee38b220acc2f54ee189ea14a2395c72b0e5a1a1a76fc18f03c53b7626684ee9db712942d0847d09dd3b6623885b89daf11f424185489dab11c423985489da7134c2dc4eb1856a3ac2768c6031d9f3a5c38e4ecd8e5e1c7c75f45ff8a7217fa765c2bd05a53afe1588ebe9d930af414282d29d230a047484ec7828a051c1554ec5831e06fa357c6690e321aba761c29103c53b062ef82c50a4a17f275fc4490b2217aa327c7210c9d3af60ab82c103711a2639086889d770bac176843a9d73101c1dc83d09d6f0ee41ff4eb5860e009a759c06906413ac622485030bd93abe05588c69d5b07dc1294eab84fa04a2754c4490bd53a9e077812a9d4b1294277455189620c3a2a7c7190cd102ee2a7847b0aa102e605c801501751bbe29d85b10c01186e30d86ef08dd3a8e3028ea183a61ccc33cc70f0cf13a7e29d86049d3b14e43024e9b81a2009a38fc7210e3d195e39686569d331cd432dc6ed0cb53a5e396872a9d2b0a3c1314e9384fe3a4615d82d28ca70b040dd46278c4e194a747c36b07193a3627e82a50875) (ReplayFast.packedGroup 6 0x438e250905aa1c30e6c7b950df83f6099286ec4cf047d191e32380e2a1b7130c02890d9839e3e6286bcf4302cd43561a18e66a1a701ac78850d186a20c32867c4c11ea3014c015839b1ea143361998d2ca19701347a7900aa193159c19884e2a18f0b1c7494f879f0e0c62773c2f51dce138a862c03303463ce2861d06d1d0900e601c821302a5430602d824902d142fe04c8390a17b0b2474950a3a146399a85dcf150df2138a85cc3e9216f10ac22e50b580761284858821321671adc3108152a1630f2417b50af87ea0cbc18d506d899641b2856c56709c542ae15e82d321530a640df50a78e6e1802331cfc91c7d191e3238662a14b1754733504380760bdc0a983c320853d5625f8f54a147173c7404693864a0d3c71f855b1fe50e5e349825287230e442128396a143132402f81c907363832845c0392115427e28f8572a0df12f419883190d763cf436586f720dd40ce0ee84d71e090f768198fa887b30f741ec503580ba40d284ec27b05a5426e16382d48c87016480581cb0c8542662b3855b1b39425e0fd8238a12b1b5417a5093832e1232840d0810631421e79e9086a123072c2a1508f87ca0c42846c1cb112139b623d8526875b39b47a983aca1170f241795089895a0c427cfc4d50645015e02b8f9ea10f1bdc7f94f55a012159c7aa410382061872842c44d0719420e27a86eca1033d4c1d7507f81d2036a7d4c0351f5141f62bf8fb2a0f7127417b507987c20c3a837c3af09c60dcc83750779b2e0fdc6d05075894e0c32839c42d08c141c60e38e8ca0df123c186506d8ada13ba835c9e9020e2712834c20101b5419e23382f4a0cb10b422e50638d961aca830c3e50aa1417e1b68084a0bb2eac5d6843aa0b70de417a50339dce3fca7aacf551fe540a67f9849500721be436a82f6a03712f418c500980ae40ca800c4bf02cd3fce24a84e29f8b3d4c1d94db38ace157c6d94fbb9f763f2a7e0c4a309dd3ea61bc8f2e9c1b38347364fa3895a0c326d8c5670aca36c27cfd0570992071c7064f5f9daa3cc27abced71f653d0630782da9e4b132c7844e8d815a3e7c0b34e0d8d8219cc0b340a981521872473c05f1f89229e26388a68e5b013c7af4721898a239a38dc0511f311c6625f8f568e2f1244814471189823f02387c05f20011bfe2f18e8c8deb013481946f38ab2406a378c0511f8d1bb61738fa88dd7017c7f946e985c23e8a373c05f2011088e06982228dcb170c70646ad82763c92052c5df01491aae2538f40829f04ec0a74155827605520a6c13b0299054e09d815285e70b7c17942f985be0be20b2c13d02c90c6e170831a82cf04f40b3431785c20c5a03fc6ad00fd1a6635686988cab1ab432a46858dda1a1231bc6ed0c6d18d635586348d7f1bac35f46198e1e1862361c70f0d851a2e38b868a89e71c84279463b8e4218ea31cc7210c711a8e39686a28d231cb434846cb8e221b2a31ec71b0c7907e638c81f880131c6400444f38dfe13ca237c6f508dd1b8e379846e8d4b1bc4237441f8dce107a351c6e3083d1a16374841e8c771b9420f428b8d4a0a2a31cc6a3051507e634281f880ff18ec03f46378c7201fa30cc63700fd002630c80089f5f17c42558faea0b3120c29450578992017c82ac39d0631414e26a864aa01701648054fcb80be3f2a7f6c3371fd908fe174823e9f1b05047c645898bc216220a8c49b02a139b602f8e6c85bb177c16e461f85ce187a828c2c91d953c9e1738f2681b704b406d437185d60dc20b0c14102c10c2e173830a86230b9c18844fd8bc613f22fcc5df0bf117de2ef85f68beb177c2fa4207828e081a1e0c2ed078117f62ef85fc9d530ae4754430d85ce0c32184c2e70611413e26c8eb29e2f0b9c78b4ec188aa3b02826c29f0532098a825c1dd017541262aa8548838311a42a141bd837a0a440e046a7883e0a2c35386e89f4f0d047d35047803a026a822c4d51e1d3fbe2568fee8d4f1bb43535043841203e2339c6ab0ce53ece26985b69eaf04f40e4855d1ead3e1e7d984e2863b136418e46cf8e421b3a7acc4b11eb217c41e18f870412038a7d3c2df092a3e9a81ac2e12069410626d82571e2540fe0348ef8a07b035421d42f785be0bda0b4c13d02d13ff609e84bf1ff93f0609e900b039e3f0281dc4ab1eb140e60228026a06f00b403a503587ea0c6a7d8c13d1f611b6620f86d90e2e1b9a819c4bf1f8d40c60328322a05f125425c855d09c53f9e2588fe6a05b136c2db441785f6105a77bc2e900d63bda815c4f50be2149a37ec6fd0c6940a62b184e2a04f1ac403a50259e8601ba319c63303de1bac3415023899e0c94787502180d23f421ecc3d908753ace1748eb2a03b0ba480e501f88a20faa80ec32506391c0638d87008c831c6432047098e221c2280dc1a709320df47fc424380a6033412150198cd207ba80bc0bd038607ba80ac01d0179090e12783fb04863f2a7a6c13d1e991c362a186730d561c327e4c4a71f91404e0d3837d01193f261f08fc88d431cb4350828a9fcb133c7f25011827a071c03b8f4302c913ee27d854c9f8f04f47e3500187ea4002807c4a3201b13d42b4852aa01713041d08318a0030b842649001201309247e55007848a16ea1f8c2451e250fb61f6842307e1401615e81b8a0071334789430f85ce0c3a800cfbb0635190e05686430d75)) (q (ReplayFast.packedGroup 6 0x410e2509042a1ab42940bd8e728297429473990811ab214dc26b814b1b12435471f817d1c2e43c488bcd2d094e0134017825d042643ac10a8d6f0c563a047e483e5008a3cf4733830f064a0d4472b83f5073a0c5a86ad0a51ce634b46ac804d21aa3a0487b8d2d006243ac3168f1521a643c286acd2d006235640268dfd0a6e135c84090a51ce64354038862d1e2a05ec6dc84a1218a35348528e73223a34b40188d59009a14dc26b9081214a39cc86a80710c5a3c5436a82f506e64294739817b1b723ce40cd80c701414356252832509dd075e696803107860f8c86a82f68297429473990811a5a35646fe853709ae0134033817d1c2e075c782817b038636e4017806f0c5a18bc36a8f150d02434c740825d0412084c6b7811d01a2399c0f6814b0346353482a8e3f06860bdc1e19112a0bf16041035055807a13ee1f280fa84bb34b4017804d00de18b478a90d31d0212943158f3d02a6119c2508e3f09de34b4026825c83af429473990811ab214dc26b81d721e234b4026802f00de18b43158f151e7a054c233848f094238fc277825d86a20c9482a8e5683af096c12e90810a6e135c6558ca920be0aac0eb84faa0bf042c69690a51ce605f470b8d59009a445c82f8e3f006201bc31686d5223e35bc10990f0a23f34b4018811d1cce0d0c17b911d894243c282fc29104124294739817d1c2e019c0a182e7094e05ec6dc821504263a046b7804507ca417a88bc2910412042c8528e7302fa385c0338d2d1ab237f40a1804d0786445c71f82e7094e05ec6dc82131ade011482fd113004e417c1885117878608240858d2d02fa385c018806f0c5a3c540bd8db9042612846b790c51a9a444e01e80faa14b429488e430b80820c2a83cc34f20f142966968339097a35640269111221542066968d59009a1554889911f222e395c8868db902f2385c8528d2d009a44346dc84bd067244941b9839d21014496696912107c235bc1ce802d1ee5448e24b90c4a24312d40238310a23f15546968e3f068a00c403982690df63fcc25e911da22e395a88dc06b064544661638e90a22f14dc035911589ae0c8a889c5371ce63a162b68e84a22318ac79e9054a21f1a040f7510d897a0ce401790fb892e43fa870c39d1ee540fe01880749cfb02ec29b46bb84d21bec29b8d2d067212f427185d50aaa399c2a683e30d27120c23985a48a6f39f429b8e730d76353481f86931b7237f485dc4970972157485d90c49ea300ac02680728d2739f429b8e7321c243ec733910d04d21bec81f86bb1a9a39f429b8e73097234b47f984e31c7e123c24980471d023d441ef8e570d260c3a87dd10d0c56153c73e8d2d21f637440288fb11bf943ee29b90fb1ce5443681f910b80ee34b2884c34f1e0d441e0158072a1eb011c1875091805612e42ad90fea07f34b429b834b1ce51aee29b8e731a5a0d2c35d46478c8e054a7bbc37305e91aee29b8e73212236e424b8e7d09721aec7bb82690df643d235dc6bb1cae34b402780511b1240fc6e84f779eee43f60398d2ca1233ddc69690fd1ab2013403990fd1ab239f429b8e73097218ac13487070df637f42ae84e308d20e7c84850fd8d76395c0328e7d0a6e39cc25c8d2d1bfa156c03b82690df63fcc71f910700a243f2883ce7d0a6e39cc2ad84b91a5a01dc13486fb1fe638fc315854f1f6243f66e884dd1e1e0d3c73390fb8baa05e470b4f778a6e39cc73e855b21fa43ec35d8e571cfa0e7c6ac80651eee43f673e85371ce634b40188e3f005e36e42ad802d1ade00a425c90fd1d02124c882c4e322071bec880c26900ed43f625a83e5046e0c4404c81608d7734b40298e7d0a6e39cc25c86bb0052010471f849521fa43fe2718fa19f421bea87ec5371ce6438473e50fb8ae6237287cc5cf1ccd43d627190e18aba37f2851c3e521451aee69680531cfa14dc73984b90ab60e6c7c390e10632123c24a8493005a1aec71f8e811ade1b2c1f283af06e60c42870cd2d1cfa14dc73984b921c13e1e25c855b07363e1a877c4a1216114de29b8e57219a39f429b8e571bfa43bc8508dd0a1df39f429b8e57098234b40bd8db9005e43827fbc04520c114de29b8d2d21de000402780511b1237448108e67069201dc31690f50daa3c5471f90f11a5a408473383490286019417490e321f235346b780811fed43be73e8dfd1a5a43bc6b7802d00de18ac2a78fb11ba218b478a853721ea38fc87890f9894200e487bc17d1c2d43d60328f18a1df14dc0328d2d0cc643bc01890f39e3238fa331cd2d06920cfc3318e66a1df37f473e853700ca34b4039862d0c5618bc36a854f0d021b2c7d88dd121e643bc6a650f39e220d4471f90e321e305ec6dc50ef8a6e019404090ef01793ec62618fb0a1df00f46fe8e7d0a6e157c0e181ef033602040518373076914de29b8d58a1cb34b4017817f1b7114de6968dfd1cfa14dc018802d1c7e35bc7e48e6721ca18ac876c34900ed4396696854f1e7a43948768dd11cae01ac78c45379a5a39f402690eb0c563cf487685371cad43b6866900aa1cb130c37850d3842a439229bcdfd1cfa072c696804d21d618ac317868103e243b42a785371f8e434c6e850ed9a5a01346fe90eb1cfa43b431786cb064a157c1d950ed873e39f2875c06f1a5943a61b990e789420bd286cc4c300564362872c49f02a5) (ReplayFast.packedGroup 6 0x6741ba904b1ba213247e5831b03ee0ee43534103864a01fc87e40e39eb6431205bce3f2086395c696803100f60c9403f809f02f605fc87e8dd11c2e18ac264854f2182059c0b48d890386091480a407f8a6e01ec2658d2d0096014c1918e5680f714dc696807b009601440298dd1222a395a03dc07b2086395a03dd07b1b7239cc696831300f600a4018802d005638fc6b78d4d096a01fc05b80e3061e04841af40e3a0f636e4739807f0d0e02de1f090a280ff41ec6dc8e73013e14dc6558ca91c2e1744740823707ca03dc0c38063010212d41738141004e034c07280e702c244840da81b101320aac0ef80b680f734b47398339097a0b8483d8db9013e14dc87e862d0c5618bc2a78f3d0d020c6c03f80ff01c640046e8806303ba05e46fe8e170ba23a04259807b0246010c11b8161033607b203dc09f0eae02f403d81028267018c81940e38386027c0718dd100c602f405c811581020322071ce73097a34b419c90fd0c563cf418d807f0a9e032e0838fca80ff027c7398d2d067241ec6dc90fd0c5636242a784fb1ba23f2c12280610c5a191413486fb21e2385c7f08d6f1bfa04c46a6807f0102045478d811f1c7e0eb4733407f9a5a153c80081c51b1212f419c8f3d06363f2c122809f00c2385c7f08d6f027a0c6417080a7019600241b4807f0c6e1b4c34b82530ace43240fb8ff30926038c099840707720f3a80ac061202a0462878c26d030d13ee04f8d2d1ce60ce487e853703ba13ec6b7809f00c204c4856cd4d0d77020405e44fba0f636e473981791c2e17447408537013e077426b8043046e034435d849509f638fa84ac497005e18b43158f150a9e1ab40a99001055e063480e5081805e3d6c891507b9a5a410c72b80531ce637f42b3910ca0c313548185043813e01947cf8536a03b12fc028900102d207dc0e986790515404625f849721593ff601e80a29f4f42543164d59813e14dc19286e7219a395a373c06520891a1e11880f6875b00b481b86b11f4d075e01f80c882970f3483d409f83ae40746968d59009a0eb471f803100e618ac2a7814b1ba2027c6dc817f21e9027e69683ad1c7e00c480e8d59009a01cc31686d503ae420404f81211cce0f1c87c811b1b1209b478a80dd0296374479c8153055e37f40ce9011049a1a84343821e813f40746968d59009a0eb471f803100e618ac2a7814b1ba243c40eb901d1a5a356402683ad1c7e00c4039862d1e2a1b54840814b1ba2119c25f82f51ce60dcc0bf8db91e72066c6fe90c51a9a00f4821801d018e027a0ebce17203a34b46ac804d029637440eb8d8904921b9a0ebd01d1a5a356402683ad1c7e00c4039862b0a9e052c6e881d71cae132487841d783ae3ff484080d100d204527fecd2d203a3564026814b1ba20914373d0111bf9075e70b901d1a5a356402683ad1c7e00c4039862b0a9e052c6e881d71b121b9c7ae8ffd1cae12dc739812906a6192a0ebd01d1a5a356402683ad1c7e00c4039862d0daa4204068811d1cce0f1c74090f920c2075c840911701f5418687c901d1a5a356402683ad1c7e00c4039862d1e2a42041049060a22f34b41d68e3f006240746ac804d00e618b436a82f51e2a4204021803d1b7235340458f38a1f340746968d59009a0eb471f803100e618ac2a7814b1ba2119c878506182a608dc6dc501d8a6e34b41d68e3f068a39cc265832d203a395a331c1010c390eb6840814b1ba234b46ac804d20c2198c7338fc91ce60eb46dc802f214a415624b802f097e0134316862b1e2a153c35681530dea40040b481f7055e0734350867503590eb60a58dd1210201143318e6707c2356425a912120f20c3c1b98e57064a0e741d64663a10243e4739866320a943e6696834d20ab442c0a58dd11a5a3564315854f20aa43d673986f51bf941563158f3d2102052c6e88d590a6e129c331905720aa395a830d081008a43d4739911d20c23a0487c90f51ce64204022911d20c23a04249814b1ba212fc6968d5907c20c3c25a8db9224e19ac88b51279a5a00ac78a90d302a6385c892c209223f048407b511d8296374469690f51ce612fc6ac83251ea218ac2a791178de237f287acd591a5a00ac840814b1ba23f2473390f51cae132419b90e0a1eb14dc26590f386a2192a840c14b1ba234b46ac804d1ade00b48408e1700de18b405486d51b1243d423384c9097e395c73980692042399c87990f7805a0d0c85850f59ab234b4026814b1ba235bc01690f4815318ac2a7862d027a430412480cd08da02a40b250f580de18ac2a790f19f8e37f286ac213029942066b790811ce643546fe50eb896a43d286ac14b1ba234b40168d59009a40243388269214b0d2c03950819a5a00b46ac804d00de052c6e88d2d02fe36e40168d59009a18b431586d50a9e37f47e3825d08ce13247408e57094a429473383492101429629b835321854206696802d0a6e42c471f905586a2430a0a5d0a51ce6052c87b425d893e0864037865f02a5052e0a590a51ce642046968d590a6e135c02690d51b7200bc875862d0daa3c548698e8120aa362488b825d1c7e082410984a11ade075c07b5055a14a39cc6968dfd21aa36e40178d59009a43ac3168f1521a63a0425286d50296420429b84d704ba08241098d6f01a213bc19290551a9a06f40d180c310b9415682a803d1c7e))) (q (q (ReplayFast.packedGroup 6 0x676144819d043945d6141812aa2e703fc0914ea78772101c1ff43d18da20f4228cc4111d4d144628c851109194276163909ca2e30b1c16c516d84fe0b6a8b5c2851e8145a665583fea27f09e4169486782ae07f411c468d90ce1a3449e8a5f227e45a4531916b0d9a113c162841114b6110c52e83b9080a16bc301872f0e6218ec77883ff01fe45b42fe858b22df0f4406e8122a2db14948b38a56a2d7297474b9136a2d3104452d914f14b9459e1b28a58a29f16bc8a5ced11ccd43f616290fca27f22d452f914b229e2984231860914c60ae4224913f0bd545960348128a2b7113422e514fa296453c8ad515d812a45728adca63057211242f5871d1d2e3a7452c514f889e456c8b2514ba2ce298c2c585912296163c8a789fea2cf0b1422790fd22b629848b2ca5722c70e9c52c516182ae08e28afc4d109dd45760478026a2b7026429290f8a2b310b41c951578cae04e2369c4ad061d18a631486d2a087062c8215155889e17e28a9ca5d2283041c129c5b504a63de4301468d90ce1a348a9914114bd454e16082c513fe1644531514190ce1a348a5858b127a296414189ff0b2245045318a611d820e9c52b5151a296162c2c7914f94b603bc85b83eaa297112c2278a5b0b1e298a346c867127a1a3414189fe9d6f10142088a5d14b6041c2d98eb68d1b219c49e868d14b6297c20882b110ce452c0fb893d04da16c4301872f0e621a2434a821f04a6037407f81248d1b110c433914b03ee038413682b1116a087c34686272299196608385b30272094c34a8658a1fb113c87e514d9fb604d28a5c867127a452613e8a2ca28f0ef406d5145816207828a0d0fd2282298a8a1c6550da5450675f913f9d0a297287ec60921f944f63048462a26f16bc3015133815604e244dc2b9089213fc2f64867857a44dc44d913305a60b1c14c82970aaa0b6c3088a3d0b62180c39886952272283413781f710ce094426f8163030d44e60ab913b0be206ea433c2bd113644dc16982c7147a16c430187310c461a5414b88670bba1764202858b227644e4506513b82ae08ea89cc1f704a603fc0945137850a219a89ac2bd1aed44ce4338cd3113644dc44d8867226609ec1408a3d226a2a7289bc60b153544ce54e9133057a0b4c1638a3d226b3564397871f1d7e2832899c2bd05a60b1c51e8a9d057a0b4c14b8d590e5e1c7c7338a8f951e3aa4898c0ef0b1608f244dc86719a6219c142889aa25f2a7c51f8a0f225b3b346ac489b8c1e183415e889b153e0b4c14b82c7147e3564397871f1d523afc2c5858f141e08f40778a909137414444d912b925a181254cce91148303bc14b823c91371cd432d860d057a226c46782d3058e290454c81392217029c0634a99820e2a6244dc72f0e3e226c15c84490bda13fc85550f9a0ca0e4a44dc0870e5e1c7c32782bd05a60a5c894910b01320ae47548ebf089204d42c590f9113544a62228501224f0ae42f6511d81de08f2885c71f0c9e3aa475f82b9089204d42c58a0b21f3037411e494d80c6009a496c53b0a722762433c95321f2255415e88672216253416c82db1aee0b1c485892d0176181470187310d2a1cbc136827f0b6224740fb82b10c72445e0e28250929b442c306895705721124302872f0e3e17b4280894d222b0264064510b8a72253a87cd0f912a543f628e8ef2a1f30af430790f585b20b1c49685b1022616ec4a881071b1543c62c785b11c7e3562872c4411dc52a260558a88a19b19e40e850c38b6a42b60fb90a6a1470afc6bb507b89b2192a821c14903713a6e2a086049d0b16bc7684e818e5e1c7c7714e7d84820a7c0dd4e738882163c2f54e678b1e3aa272bcecf0bd538fe2ed8e178c461cc26fececf1ab137461dc8db98c0e362634287349aef0b2416c43d787ae10ea6b7c5b50c0535662d886029a9b10ac1f34d2d855e10fc0458cd581c204d222fc44b08bd334e14282da99571b6c39a475786e210ea387c1b90326149a35cc3eb07ce1a9e0228fa28d0f12ac2d084830a4d18de1f185308c3304e430180ff0b52099229bc16b03c113ee4da808b15410eb6034831e86eb0b1c13d82d686d30da41ba805f00ba334a1bac36919c6016c66a4369809e01440298d768517014419b84c900ea1ae418d41a189424312082c86b0156217a05bc04d00dd027e01c807f8cbe01da03dc537013e01ec05b86e71cae01fc2648dd102fa1a1a03fc6371ab213ec1d68537013e02dc3738e5700fe01ec0538d2d06ea36246fe80e30d0e05f46e8807502760b84316862b1e2a153c79e8f391f960c6418d81a1033a0934082828b0c3a0da430c4687813e13ec0a4807b0a6e0604742904a86eb37f429b809f016e1b9c72b86870c56153c1ba80610c6e356427d83ad00fe34b407190ac8d0f356488546378c6e02dc29b807b0996123c277463780f63a1429b44fb9b7214dc05b807b0952430a1d6c537013e02dc3738e5700f634b4014802f006200b401590e51b7238fc6b78d4d1c2e05040bd82e71f9202048668dd11cce1c3c6c4810380c23a6a05bc0b7064a442a05bc07b016e0d4472b862b0a9e040c1bac07f013e14dc0e181dd1ba206d62648166820701ec2768e7c816f37f471f90431cae34b4018807b09da0c9403f809f0a6e02dc6dc84a1020618b431586d51e2a153c79e82f505ee3ce40a9843f055e) (ReplayFast.packedGroup 6 0x126401a8bfd153a0bd435b8ae10c6a296a54ec32d15c12a3e58b8b0d1626071c0d2878082bb2a3c21c812d085204bc0ae81a5034e2c4c0a08f1b004e0e5458e82e9163e295c2b28327104a203c54dc4ed06b52a4609780bd03863e620aeca8f05260a940df8439085205741ca8a570f191e2674987888f1b04b4097878d0f1e009a52cc7930f1e02ac5a5837d1619057614982a5037e296421c812d085204bc17380270f220574097812d05ce009c23c843908522a72547c293054a06fc52c8439025a10a40978b29151e009c0a08479176e068c5488c4b0f222a6c54ec39306192a6e14982a5037e10e4214815d82ba0e4c3c6415d890e1204245812d025e05741d3879c952b0d440c24a9185260a940df8141176e2ca40d1843908520bbc1ca83790f192a3e14982a5037e29645948be105d2319402f84c905ce312c01a812f15f20cb4039862b0a9e3f1c52ec1671f862d5a52cc439025a10a4097814309ae009c17382e9090a0e5452c8b291896319401a8a5d176e05ec57c8c8d068a014c25e849500e609a437d904909c529761738c4b03460de43c74a3d85ce312c250803505d2319457c832d1479296e029807294b310a421c82e7072a28e4214843905ce0e540d2878f14af0dec1bb8b1c947b014c0714a3985d20b9c51c81a706f61e3a51ccb1d163e2c4c24c817b15922c94018834500a6158c25e90fe945b2cb4594849105260a940df8b19025a0a6c0978b1703c607243c081a51626050478d8027163a0ba458f805f06561c623c0c12d025e1e043bf8026941f069458949ff825e04b478d8b1d15920d1488240a588a60b0c052499b82d609f40c3415d89da06140a0802702ba1232287c50f0a2e12321bfc23706fd22d617382eb071922a623e84710b491c961b08fd506b11b0e0b58f85030e0a7c2b681e28d1b0c9c19f8cf6887b0cfc19e8d2684a334241a58e3a8183094449e82510182297a1e2c291051a05b48a2437f896605820f4c27d02e206020f2c1e905320792060c2510d1a22a44cd80c1087a113452b844f14c6112c52d850701160ad4507871d0e4a1c9c3618627026a29641b286a3078a0dfa060c99b018222d44ff916314c127fe89e8a631472297245ac41114b629741dc84470b5e180c39791670c75030652b8a3d14c629744cd82b513fe44dc39787310e6a193c778865b14ba16bc52c80c1083604a407f8139073a100a060c99b056a22d409480ff0272029c09580dd026a021c06049ff94ba10142088a5b08860ee42d786030e5e1cc432786cf0c763bc41b18eb707fe28b407f89ff22dd28fe28d838c93ff296c221858b0b2627fc16181fb047a08ec2fe80dd01d612bc09a830f010e0e3a51eca5d133628e67428a0f88920ad42f58a0f1dc645444ff4a0f8822399c52d4a0d82d6099a4eec0ff014e04e24d4c16b209a078a4aac4a902c1242e2d78ea691530a0c12888a8919f16bc1dc8365087e362430148a993fe09b48a481f722a50946346890b04a222a2465c1f70cb1231e227895491530a1445489ab1e8226a2454c2851152231c465917d119e0aec50648cf850a42741698297141a0ad451e85b1153a180c397871f1ce62a3a465ca9b118f0a147a08a0f050a14645488cd3218e183451f8a9f1bfa399a454c285041222a4669860f0c1a2a7c8978ebf058e4274466871d051e195c74b80c7014e1862454c285153645f454e8ebf0e3a3a5c30185af1529094612888cb1216094445488cf0d1a094443f8eb10e3a3a5c74e88c6919f233c464c2bf0c1a0dd2454c2511152232429c8251118d23263468251119227724f0c2bf1de5277643f86050e5e1c7c44682c91d62233c4edc2bf0c1a0b62464c25113b626b446449db84a23aba4d6c5b523010946485868d13ba276c128499585760a0416b425193c226b451c89830a76181439787310d121c7c34a8623050a3c0c4ca82511316146473389a684a30acc1284f03a18e3afc4c54a3993c226b44ab898b0b223aa438e9177134927863068cd293b7334c4ed89dd14721834397871f1d622a344f081eb1e052a361428f6c94732a3413d8e9d1ab228e2546c9db1eda44aa1e8c3d10e45276e4ee828d055a0a4415f8285151a3ac4224871d0e4e195c74b862713b6048c549c0dd2299276e07f86030c0a04e42d785330a76029c0f389da951b2a4c29c8a8c9527181439787350c9e196c06480c7010e029c09c80ff0252048c20880dd1526110c09a4f03831a14ec30287330cf2074c0558a8c9d43104423149dd93ba0a1415f85551513184416d49dd93520a147b689dd03d6063429d86050e6619e454481d292af0b247484655856a34b42ca86550e5245e24aac60d1de5254e22285ec929f08d42d0492d8b6207dc39b8602923b09540338f0292172474346895311f2242c4ab8eb10e3a3a5c74e894e92170afc3068d77129e24b44858e9d031a07ac0558ea092a30aec16b491d92aa254c7a0826d0c1e118c20290f5057e0aec48e895112ae46162c88e178b5e1c5638a8ea88bb7176c70b8602a30716c405585412303041c30386759d3204e20d5c6a10cea06aa33dc65b0cf5083e10781348bb305ac0f1425183ee164413785b1043a1764128814909be058c0c1517f89a6152a8bec60b05b545ee14082daa2f3141c22285eea2ef3a5c74e4f29888a3ca2144c27d0301)) (q (ReplayFast.packedGroup 6 0xdf424c80f707860be435b862102a10c860988b688607142c57c850b05260a940df815d0606312c594802911f22edc0218321191a0d1452e8a391bfa328251cccf703ba28e45f04dfd8aba12e41ee4a5d8a160a4c15281bf02ba0c0c6258029165223e45db8043064232341a28b571ea218b4507c6d51f510c866258321064a0cb47888c648643312c47c8bb7141e18b431586d50a9e38ec1908c651bfa04bc26486f114b90c86753832100f605ec0bf8be100f230b2753cb75189631f41bc908a9c7701446fec17b17c1283e8768c5f00e631f45ca80532042319247cc1a10cca09a45078c8d11f23194029832d00e5283e0d0866504d20d147a8807321762d5c0288ca119ee07745f048f98342199435a902321c50c0e5948029008e01145078bb715f22dd418188f921da31f46fe8c8d00ee01bc19c805118ca44245f04dfd8052317c5ca902118ca014c0374c5f809e01ba47ccb290c5a18ac3178f150a9e3cf43408f3922464354233848f093e32346168ca518be31f447c8c651fca05f42aa8be103de01447e381c319ee2d5a62fc43908520f7c1c9830891f30cdc7f688f9195209f4801430395f2011c5db802906060c0454f862d0c563c5479e8f39029a448c24f8209191a32941a8835518ca31f47f685a50afe32a254fc32500ed2a7614982a11362038447d898d050608e251ec07d0119142e14982a5037e142c56481a7087210a41c989ff86f627fa37fc13115a1142e2858a3d0dfe3e7c58f46ff947a0574199802900a601cc31686d51e2a1bfc589849b15391bfe014812d025e3c6c37f4a9d941e3ce45894a8f80a604bc05e81dd162e29662648a9094af311c51c8bd0947b0dec21c84290726069c14982a5037e27fa51cc051097e2a42516c32506961b9c63049ff819222024d9c58f13652606199834918bd1ece7d3806e8e0b10a421a80e1136223ec20983e88c3704bc29fc1dd0179142e28581c302ba14fc57e861b15911bce78a867e8c3715640d381ef0cfe1c0478a86f302a22ba40238ad88a7f0a9414d850b03c6079c0e1815d0052186c507853f09363ce433086810aca07ba30dc2a50536142c0f181e702ba0a4c0df8439025a10a40978f1b072a04bc0968f1b038600a430d89810ab21ecc38281a703de1a0c134806e932f09547ce4705963a0cb438247b38ab204bc0968f1b00e618b431786d50d021eca4c0cb2d189e069c1be815b02d605e44c6899704de30c230dc12f025a3c6c002861b00ee18b431786d50c7a1a044c08b2d2026313a4c0c5590f6707bc0d386ff963a126452b82f48c37014c19287050dfe186c6344705864a186c58f46ff8ab2069c0f7867f0e021bcc61f861b89ba08fa29fc029087210c42148435141e2eec2ac853f03de1a0c134807700de0c94029861a8a1705743828a0f0f6615642858ad90dfe19a45ce46ff8e0a142c56c815d0f66156450786ff0c5e1e1634081f28dff01dc0148439086210a421a832500de014c783905c8c3708fc82e453f896e13742688bab1766014c248833921fd142e285815d0e0a1ecc507855902a219843818681130a1bcc097853f017a2d2a29fc15d008a04bc05e81311675142e14982a5037e057438287b3141e10a42188439086a1bfc0148b131592126c79c865d0a9e142c58b80511f61142e27885591626126c0148f390cc21c0c2858f150df219744ff8b2509a205f452b8b1b162604ec008801305260a8402284a7161e08e424682130af61e144c0853f0c3527fe25c84e3064a0ce47838b1e930b072c0f747b397762cb401481510cca09a457e8439086210a421a812f016e1e0605e8b5a8e0b05740218705165a04c45bb4705885210e4097812d1e360e540ae8293054a06fc2ac8043025e04b478d802902b61e040d3870515d21ecc5e886698392130c02881ef0cd2059a3d9c12f025a3c6c0bd8c4709720d2c3c4d1030e2d1c160d3837d09321bcc4c2898d0e0a072435a82f505f203845b28ad102f60d145b847818ab213c4097812d1e362c7456484990f022c5c0bd8b25097227fa3c0c12f0392130c02881670cda1c242a180bd073e2c320aec293054a06fc21c812d053610a4097815d0f0205040a48f1b153a009c1ca82e90f121ecc0d38a39165a2c7458f8b17145a078c2ac81c9164a1ef42768ac9065a1eba3d9c2e9085210e41ca82a505362ca46508c4b18ca28f40f18be10392022c3d94a3d898200d40bd8af9191a0cb402980730aba1bf47f9478985260a940df8781025e04b40a0802708ee058414d87888f03057414982a5037e04b414d812f153e2a3c507878d0f02078c0a1802705ce295c1738b2906f2312a3c0ca0f025a04bc3c08dfd14b232845db81c917c2050c51e802694b31e0409780bd025a04bc6938143004e0b9c52c4dfd8f0204bc59681cb017a2c32507cdfd141e2ca2547ca9f02ba0a4c15281bf087204b414d8429025e0e5417380270286078c67b8d270f0237f45478b289bfb068c0d38bb69a4f349c0e581c717c9349e21c8431085210d45a181c916b533de09780bc953f057414982a5037e10e4096829b085204bc6048b19181a2e8454f81a9072a0b9c013814303c62f2c3c081cf017a2d120aec293054a06fc21c842902ba302458c8a9d07262a7e5d081a906f61e3254ecb19181204b409781411e36009c5fc82e906fa) (ReplayFast.packedGroup 6 0xd742b58b0886bb12b4173812d025e14ac2b389ab0f3a0bf4013432180660574152812d052604bc1ae832115922ba42568f1b03722b6485d8afd09ea173c5808b090be215ac2944321806610140ae82a5025a0a4c09785d50b9e17244a78f1b037219141908b31186a2efc84090bb00a201346578be916ba095c8194645966a2f0c84090bb00a201346598bed0c362d7a190c12f025a3c6c173864520762ce45e39081217601441904645825e04b478d8645167201fc5e3464587ca15fc097812d1e3612b414982a10be2168411c8a950aaa15ac60c8077097210e42188429086a18b413486450df6138c24b8b1316c600ac8678f5920ba033426c8f1f16fd30665968bbb00ff01fc8914a95895a0b9c096812f0a5214b42438eb4929f10a421a8c1d18a6316c4a78c5686bb10140ae82ef0baa173c2e4835d085210d45728b0116122c144a7c4ab207615fc2f8894f07d10d760ae803306ba01da52eca5d09ae134c5f64a5d9966136c5f248f980a201ca1aec0310b92173c24a862d04d21b5437d82f7205e0f0c2038a9511f212dc25e84bf00920ba41ae856b19860c8465f435d8062125417b83c300920ba41ae48f984d21bec8178031092a18b436a82f707862a543158f3d1fe623e42aa8a5d00912a566598cb7207632ba52ec4d509ea0ba413486fb205e18ac2a7862d0daa12541ae80511ed6059a47cc05306350f1e11b80fa86bb00c47eb82f505ee0dcc1e1835d1e1232ba1aec4ab064232cc8158cc2864312ac2bf903b196e2fc4078c4f51ec101266388c75207631b2019c033180a012407885d517e903c60198c05009203c41a380c1080a04b4097835d0642009a1aec2e705d20d72190c033060503c60248033180a05740788bcb078e38ec0148ae1069a01dc190862d17f23c542568ea7060203022dfcf1b030903c6078834d15c103c625f8e3b080a0a941498429086a172460a85bf09c615542e78c11183212ac2bf85f120761684078823307d206e4183852c8b7f1bec134807715c10f1e2e48c14864305e403b8ba10c5a1b5478a83c705ee054c60883c3041212ac2df424384ae16e2024c033180a0c840198c05048638ec47c8029180205745708a5d00e62a540248bf49c77125424b8bf9008e2e82024c62d1e2a1b540148e3b182a1d1c7538bf90092010c5b4814b182215fc11985a4809300a45d08049224a054a753c029008e01145d08b6902a6082410c85bf18211d1e78a86d500520f0c17b8bf9008e2e843a381529c7709a437d862d0daa00a425d84e30aaa170c6088c191c760f0c1ef82f717f138ee2f882a505263ebc2988dfd82be06e254ac62d1e2a1b540148a9517f2125417b83c31bfa172c60a4dfd8ba2304481d8c18952b011c0228ba11e5a2da252ec12d00a2013c5e58b870232097c12a8c150b962fd247cc243005200440098c010066301458c815d025e123c25684af09562fe45d08c1115c201241a28a5d07863c0417b86b70c6a18848698bf500e6014402788f894bb3014570834517422974332815321a6082488f8bf494bb1ad4871481b8be230623d8c12d025e12247c1474787c20f7c5b4821918210c861a58ae0848700cc097812d0486009c181c14102860612121c033180a2c6421c842905ce0ba45fc838f067a0de41ad880e80672c6421c812d085204bc1218033004e0b9c5fc838f06f203243a340338066300414982a5028206e4243814302ba128c58c8439053610a41818bf9071e0de42958569181a078c3d8854110350c0e7e4832080672c640a08ba100660a4c15281b9090e050c12189b302ba128c181832509da14ac79d8a9517fa2b840298a5d1f790c0e251830294bb050c5e584c9025a153c79e9035170e04641228fca936704b40978ff486fb078c05e424386fa30041218bf916322b841a1837913662da44c6908a93670d0c01480431742438c4c6c6b7123b18d403b48f9970e24745e5437d84862fe4014815d16320a94149837d00862b840dc8ba111f2303419f90cf21c62ff435b90210c6a2e1c027807291f3128c21c84290ad213d43d9c38f0a550df6121815d09460df42b484f51e760124382c1590a550df61218bf916323034570833f219e3f445fe424382ba128c58c82a50526011c02281b906fa0d541218303860613ba31fc4a30ad213ba121cb6915c2134426784cd17962ff460a8243072b2e1c096829b0542044408c811f04c50df61be8ae109460c9417e835117fa433c8068c0c86fb2b84600837b86920302181c56f183105760ae830318122c641be8bf9072a011c5d081a915c200a40a886610cca18fc1348705180a0dec1a5808d000a01ca382c047008a0d5458c8c09174206a45b48293054a06fc21c842905420e4c793837b07be3044120821913190e565708c01072a0c9419b834d0f65142e32f806e872b2b840238ba100fe05421bec303163230240ae837d03522e84021832086fb10a421c82ef072a0c0c58c8c0906fa057414982a5037e142c0218ae10e0a056c4c6470596d20bbc38289a3068a0cb43d9c7b31809142e214843905de0e541818b1918120df40ae802905260a940df8ba115c2012447c850b01e208d44d885fd1366304247ccae117420df424c81510cca062435a82f5064a0cb43d9cf1117f9142e1be84990a16048408d8c01170e0d0c02787b28a17)))) (q (q (q (ReplayFast.packedGroup 6 0x3be60bd878109ea15a4265854d038607b23c0c439054a10c414d8429086a04bc0f187809417157c1cd83ae81bf014c7b540899df218ac79e862d0066068c0cd802b02ba01fc2df880b0946282c06f90cf01122eec2b4900f1e7611ac7b5cb9d20ae13245488b3e88d70b9c265812d025e050c01382fd09dd022686782e10daa066c0158439025a10a40978f1b071e403c62782f508d612746578cbf01122dda06fc6d50346066c096812f17563c6c61f82df05ea11ac24e8c6d197e2dbc044c08901bd282e019807f0b7e282c4054ef98066068c03f85bf1016441c505c05300a22f540bd8baa901710e40968429025e2c9457a8c6100560ccc17080531df2282c0d18bb302823c6c1c7835b188e202c4078089004e010c5b880df0c3b18b403940df8daa187406f82f294172c9457a8c611df2014c199802b087204b4214812f1ed62ecc0a08f1b071e0d6c62389a3101e009c021815f16e2282c07080710d620bca7b5cef900a60ccc015812f219e01cc0718c910c5a119c31e8a3d16a62a4405e81dd17b93be60298333005604b40978379188e3c6c5d981a300e6038c31784670d023dcc1ce83a7202e2d4a2dfcef90b7d3d6619f8f589e330d2419f8c4293af2b4414982a102fa2b9411c821313221ece2b78b088b7f16fc81185bf05d210e40968429025e275c3d98f1b071e3daa3d9c15d0b7e275c2b484f5094610e41528293085206e450787b293af3c6456e8ac90b7e00cc152812d05260a6c09781e315fa07242af89d71e360d440dc8ad90346260a4ebcac9087210a41c78ae906f2275c27689e49e3300cc2df815d09460ba421c82a5025a0a4c214812f1e322c5c0288fbd1f4e0e3c75b80730c56153c7d88f8316593e9e7de8f19162e0144019812d025e3c6c7d38cc3165a01cc7a18fb09f7b3c6458b8033025a04bc19f8b1d1e363e9c6618f9d16593c662df90231e313e9e2df8a0f02b93e7602890251f613dae0ae84a3054a04b4149812f1f053c6601985bf02ba128c1748439054a04b41498429025e3c641c78f6b1f0713d42b4852b037205047854f6b80560ba4096812f1e9e050401380431ed60144039862d0c561b542a78fb1189e2ddc1bc908b1fa232027b5cf4f025e04b41748141004e010c2678bd116ca0de403b862d0daa422c7e78bd89e9f00ac7a78bd1173a3d660d08eef21c53d3e015805100e618b43158f150a9e3ec45dd81a1189d3c6678c85be941f15a47f245bf80fe00cc096812f164a2bd45ee8a0f0b7e311a507c05100560de419f80730c5a18ac36a854f05ea119c3788167141e2d4a796c12d008608c409080f29e072c5c5f28bd516722d0a77fc1e319ed3ade015803116393ad677f85289d4f13047b94cc3805e00ac5894cbf80860dfa65bc54f0de22d4a61ac0531e9e3fb21aecaed06562ba203fc35d00fe0c9461a8331208a2bb261ac34b00fd0d7603f812d025e0d7478d870586960cf4574435d80fe00cc097834b15922bf456c855d0346448c3308681130a07bc56681c3019202ca190c54f0de901fe019835d02ba01fc2b38c35196e2c4c24b807704d21bec66184e280ff137c096812f00fe3c6c190853f86b60302190c439085204bc096807f1e360e3c0ae84af028214fc1748027064213d43824a0f838633da190c439085204bc096807f1e360e3c019853f0642137c2b38a0f18860d841bc8a86941f00cc1ae807f0ace04bc096814105d2009c21c84291e360e3c29f815d141e313c88184b909c6124c6298cbf095e056c0ac852b090611ec2d284131e1d32fe4af81590c8b022c482407f80660d7403f803306ba19147538321175e159c75a80330ace0c845d7835d0c8a3a9c29f80770c5a1b547d48ba7069e233437380c28c8b00ac09784bd00a63dcc84090cf1d6d14fe019835d0642057409785550c8a00ac65f853f1d4e12f40298c191ee60e6c75bc39d17762cfc54880bd03ba2e72753c4df087210c4214843520ba420485d8051009a013c6348bd5169e2e3c81982550311295e61f8c19174d14fe01584df025a04bc78d8eb7187e12f47b990cf073a313c5a5853f14ad32fe1ae815d00660c84322812d025e32fc7538baf1e36310c75bc98d1f513a9e84090bb00a201346408bd90c362d4265fc15d00660c841ae86450aaa01fc65f8ea71d6b2eec25c83dd174e0d3c0604eaf81120022753c4df02ba00cc1ae83210c8a32fc2bb855505d210e40968429025e050478d8027071e283c62784b92206138c2498c530be212bc0ad81590b42120c2974a0f9d4e283c37c4ea79fe6330e25b8322997f01fc096812f0ad601dc31686d5178e3c6c7d48c5a8c8b15545918c3505d232dc5898497005e01dc31682690daa3c5437d815320222c5c0a1864509c62c7425c834f208a2cb2322c55504122c4c0178497052610a417b902f1fe60f0c2c98b2d096e12ec59884f50ad6191407e8530996f30d4174812d025e05042578f1b004e2c740148043161e01dc31682690daa1bec0a5902f1fe62cc459684bb097e13d459a8b170afe3d8261ac12d025e2c7c61a84bd00a63c6c58e80311f423fca61acb13163e3066029910c967301f44a7c3a10c850d761ae8ae9159200cc2b3894f07b92a562b584d31e11253e25b84bd06462bb21aecac900660574152812d052604bc78d81b915b2068c85d8afd09ea) (ReplayFast.packedGroup 6 0xe6c5fe45b5820e16d45cd473b819202e237fcc0506722ff2379c65d0d930e7c1ce8c688d570e7c59646839106022c468465d887210c4214843516b60e6c5a746338de607ba2dfc333219d0f765f08b9518ca30b426483331eb9054600285bf159a018c56e806115aa0f740a8817f15ca09245648ae10c662be40d38293054a06fc150829b04c20b4c4c94151800a2b842df8acd00c60f74319804b15f22b240d3868300ca2bb456e84c915b2054432e854f02ce070c05d856d16111a0e56e8ae115fa197e2ac863c8c672b84319865f0abe2bf232fc3dd0c661554792463387ba00142df8acd00ca2bb40318add00c22b545648ae105360a8432f81a315b205fc572826104921a0c2b4863315e20fd4528468395ba2b84152829b15fa078c0e487b31395197e1ee80050b7e2b340308ad500c62b740328aed15c2012c31e8afd099615a427a863315e20fd447580b11fb118ce1ee8089064a18ca31ec1c920323ec2319c3dd000a16fc566806115aa018c56e806515da2b24570843908521bac8508b0515fa13342b484f50d562ba41c7837911ae02c42a643dd800a16fc566806515da018c56e84c900c22b545648ae100322bd431981c915fa159c19886eb07ba2c1457484d30c7a13d43768b010926432437b854f200e3f2a31ecae1159210e41528293085206fc57c8393034e27fa319cacd00c62b8457a8187159a018c56e804b00ca2bb426481670cda1a0431e8af90cd63c548918ad9095e002c319819b02c208c437f4633959a018c56e804b00ca2bb426481670cda1a042b381ee8b7f00142df8aed00d218ca31ec1a70ac607ba2dfc0050b7e019c319c13715a916fe56e800515c21324564807d00960e74838428b87ea0a2a27dc331067a30fa235cc3f0736313a1bec439086210a421a8b1f034641720a6cb53038e2f7206fc4f51fbd02361ce8b3e80ff0c9c6234035854a0a6c77f4033873a071c3da4005806a0534002803300fe16fc405815d01be0e94046846b06f22c7c3c6837c88d730fc029839b073a313c5a584f50ad2132c2a681dd14b22f42046c005006a053406f83a7074a00cc1b9807f0b7e202c0ae8439054a04b41498431085210d40978f1b0372403c1be846b20ba31a40d1808d22021a0a235c439086210a421a812f00a60e6c1ce8bbb16b6068c05e8073038618ca1bec87f163d0536096812f19863c6c75b40df806a16fc06f8b1f066600cc0ae807f10163dcc25b84c11fba2cb206fc035000a0dcc019807f0b7e202c0ae837901be30fc199873b006601fc2df880b000a0de406f837d006a30fc199815d08d615a40a6446b85260a940dc8141025a04bc4198f0a86fb057401985550abe3c9462740df806a00ac019800506e601fc2df880b02ba0a940968293025e3c6c0dc900f01be13ec2af83ab177631a40298f7308ce038a06fc373201e04bc0968f1b094610e42188429086a0df482e8c690346023406f867f09da260478a8309218a0f7c32f437d8ade04bc0968f1b0666037c0d18bc681bf13b44d24035800a0dcc019807f0b7e202c0ae82a5025a0a4c0978ac915da0de45748f1b03722b6480781a315fa157c1cd87b3136900160ae803300fe16fc405812d025e001456480df15b23c6c57480350383132c7ee403595da0c9c01a812f15fa157c1cd84c11672282c56686c90d8e02f436a87070386070417a40df85260a940a481b9000a2b2401981a302ba01fc2df880b094610e409680df15a20df42b484cb201e3cec235804509de3cac07a80fb07970a0c0c0437d95da04b40978afd073626bc3c8879320723cea06fc293054a05240dc8ac90066068c2df8aed00fe202c0ae829b025e037406f8afd0abe0e6c44189d706fa030a06fc293054a05240dc8ac90066068c0ae807f0b7e202c2518439025a04bc27a85690996403c2948f3b05ce13bc795835505fa2bc4013879507962c242f88b008113128c06f400582ba00cc03f85bf1016128c21c812d086210a421a812f01120c94199833f163e30fc78d905d034600140468c6901bf15a4798408d825e157c4c281ef1f862d3a002c02b0cfe1a0c31e8269011a00140374089806601fc2df880b0112037c58f487f87362cb206fc053006604b409780df16263c6c75b8b1d00e618b431786d50d960bd45058467165a3dcc3c6c39d151e2c3206fc05302ba128c01982a50526052401781b900e618b4315862f0daa3cf436590e7163a282c5968569201e11ac58b905709922a445864089806601fc2df880b02ba10e41528293085200ac06f81491eb206e4044838f187e1cee807814da19e313a044c0890066037c14982a5029206e42df814d11021e344d180c3008a0c044d88a9d147a2dba0a6c2e705260a940a481b9025a04bc0a6802701921cea32fc49f18d9053614982a5029206e4019802b0b7e011417e830710fe269c0618a3d16de038403b865f029928f6015812f00a6433c071807308ce18b478a814d017a2a440708b6516ee05ac81940df806601fc2df880b02ba10e41528293086210a421a8a3d03724174029802b0946433c0398bbb0c5615a48078f3d1e7611ac06f4a3d811200ac019815d00fe16fc4058f6b02f62f5402880730c5a18ac317863d0a9e1a0451e8fb11df13dae0298089005600cc03f85bf1016057403990cf0c5a18bc31e8681147a)) (q (ReplayFast.packedGroup 6 0xccc59c8c91001203fc03684d702e6070c64e81a189ea15ac2a541738666012c01580730c56190403e839d01590236004800500960a9414d8cc314b201cc3168f1502e602340b681e082e731845fe837d0d5a2eaa046c005030a05cc0258cc300122964039862b1e7a068425e8f73011a1cb460c86ff21021574596408d806613d42a68555183202320d0c005030a05cc033804b198600cc0048a5900e618ac79e862d1e2a00646028bb3164a2d4c5c881a101c62ce43748c47093e324464c8a8fa106325252cc33306963182396cb3f20162eea37fc6ff17fa2d146028c0d09720e861d08f7280130014035800903090c862618fb102ce073c5a2414d97ba2f948178bd080130014035829b00ca0a940f080690096030c52c832100120d2c5a9400986962c945c88bdd029a00ac03e80090c56317a190c06500d201ac0258321164a2e445a98bdd029a1cb2190c06b00ca2a3c693889106422d0c5ac8b0d00563e72190c077073e18ac1908be4951f006401984f5095e006c26a848d00ca01a4035804b0ace2a3c5a18b3d161a12fc01580730c5609a42a786fb1f4a138c5af8a9d892615fc5ae4a8f80d201ac03b862b0a9e402409b8b8294b30a6c0028065054a01ac0f08069003200cc5e58b45180a2c645c384bf00560d2c86d8f51181a18b4315826909ea135436a854f0df63ea47d28bf9182a1bb4608849309c615542a54a3d9e062f2a51cc45d0c2128b61f285cf177d282e26b8f8a93ff3c1c56e49d7839e0e84835407f80fe31824e1c293085214b429584ab0bf126c6096812f090a121c01343c787ca0f1a323c49f0432191a396c02b1ea201f4004862a82cb131c39640b7838e092405b8f4302c905761528293025e0274050803f037502a61968318806702a4019815d16520a9414981bb018e0f724d7c12d025e050c03580268d07128401d846d9eb63ce2054cc0900662edc0ae8b2908720a940968293085204bc0dd80a915f200bc23680650d06028c013838d02862f844d783250dce3e7465049af80a200cc5db802f018201cc1a88269191a1bec808468388da01940198bb702ba2ca457c802f008200f46258b75067e128406080770c5a09a436a86fb21ee31f41a98c8d147240bc650446d80662edc0ae8b29054a0a4c0dd8af9015204b40978c65066603042368be10286018c0138041007a312c1ad8b750942027c0be8c2c88db057459482a500660a4c0dd8af9066603045db802f087210a4097805f09922a44039800b0c5609a4051854f1e7a1bec1c689d7202232321eec439085204bc050809b00820e32054c429025e004c45a80a280670574594812d025e050401f846d17c202a41ee8f1b004e312c1748c6500be13240198af900622a42019c15d165204bc01f812d07ba30240a0802705d231942368be1054a0a6c5ab81e100650f761ee8b95136230221eec68308da03fc1ee89af16ad0f766048af908da2f843418c6501521bac6548077018211b45f0868318ca02a48508ca109a60f74264804b0c5609a42a78f3d0df605a44eb8245191a3c4c2b384e3092632921eec683009602a42368c0913622be41ee80c102fe0d6a4d8c68318ca02a42368be100c2015c5ab49af814e01b2341c04b015211b45f0806500d22be45ab8b950d06312c0188c09038e3d540398c8d0c56153c0b2824902fe30b2341c06900ca2be40258b57172a02a42368be102ba2ca401f8683191a12fc7ae8c2d1812071c37a85670cda19c4340826903de01cc0cd802d1f1a08c45ba4683972a2d5c5f082a505360a841a8817f181207846168261038e09244e140a988da2f84341804b15f20ccc1a5833f069226bc6328c8d189631f45ca80651f922d5c5ba802d02fe317c0548c2c8d070574594803f028204b40978f1b0d06009a236c46d15f11a0e1748c4b064e3192236c46d025a04bc199833f18ca312c0358f1a88db11b4025806300d62d5c57c8c65073a05ec64684bd1ee911b60ae8b29025e00fc0968f1b0282009c17480c102f60d6a0aec08708da2d5c4d889ff0d062be42368b57010e282c646815d00a2058c032806102fe0f72505caf900560144039862b1e7a153c31686d50d0611b45ab812d025e12fc7d4816918963c6c032806118ca2e54083831a8d072be4015846d176e1a0c646834b092e282c5f08051212201cc8409094941711b45ab808700c60572341c46d16ae021c34189ff97c2018c0024683976e1a0c62589ff13632be404389b093ff2be4028802b08da2d5c039862b0a9e3cf406089d786a20d546328c7d09923f2c8578167048a2e540e190148d072be40158f59181111b657c80a7087210a40438393054a0a4c2368005037e030c035868318c911b6043846d136310e4214839306660d2c19f8c65191a312c25390d100160572236c07d009a2f842368b9500563d443158009038e3022236cbe1005601344d78f510c5a18ac36a8f3d20ae31944d8854f02d2091423649b188ce12fc2638c8d1952413c1a8905b189526be199834b06923194646902118f911b63158f3d025a415c6328069023104060e784c3073e3a32004c13d0a9e059c0b2846d020200224d3c4150c95268e1a584bf21f5223e0e3888e8d070e74341499380ca33da4c2c3331459220e00580bc90ff418c17a480b8922138a3dac06301791e4e22491268f1b) (ReplayFast.packedGroup 6 0x2401f8ba100822fe4059803d16d200cc060836100ee18b436a8f150e8e052c0a98c110412206c298414d80ee002430e803f007a010400880b3011a021c13486fb0dea053402886fe829b09a437d862d0daa0ba40198bcb17a205345b2856709ea13540a58ff317d212ec2558bed0afe123237fc4970c5a3c540a986ad055e09a437d862b0a9e40444d190010ab6063482a901c8deb2e9c5d08b9d092a159c25f84e28c3b02cc04682e9001200cc096812f135e18741b9838b0dfe2314039862d0c561b542a7873b1e5e2e9c5e881410dea009c032874e918b04b4097804b00a2009c0a08b9c8dff023417489af0292061230ec08d05d226bc0048033025e11ae05181b7030902ce04682e9001200cc0978029006200bc01689af016612b41c58fef0622028c1a781b7175e28b45b140b3974e2dac25781b702c208c40c3408d801200cc04684f50dfe02cc0148031005e00b4235812f014606dc5d38b63095a3fbc18883e106bd02ce05988cd1e2a14fc0198439086210a421a812f095a0e2c7f7831101460d7c1ef819b036e1ab482e8bbf00a612f424980730dfa4322059c03309ea002c020803f0c3a23141b9809701661b541be8c3f174e1e062b38c188c3b00fc020800b087210c42148435033602540598f150d5a41743c08ba681671874097805300a201345ea8b4f03ba02ca462c03f007a010446288cd8c5a01da462c0331e2a23145b58a57174e155424b81530a5608642558c52918b3c5436a8033092a0bdc1e1878116de2eac0a5815318da082425580770b4a14ac134857f0aaa1bec63884bb1fe51e06029807304d21bec1bf46ff806604bc5fe8053097a1574039862d04d21b5478a86fb0dfe1cec0518041007a38ec5fc8b6909c60bdc0a58555078630447d789c28e770dcc1c58f2f17f11bfe019819b036e1ab45d0455d825e1cea234c6ad1e7e0c62046c00908d2050c37f808d0f0231a425c855d118a440c81748c5806604b40978c3f05ce01040138709009643ea3c0c033025e014c25e8f7300e618b41348f150df60e6c462837f189e1e041c586ad0336028a1bfc4bd06fd231625e8041189e0dfe24a90c8811b050c019812d025e00040148003006200bc01687810aba1c244a7874f00c6009c1738a5716d606dc1bf808d18a51c2621c8431085210d4097905d0e1230fa3c0c12f189e1c245dd474f825e2d2c3848b3e8dff11a40048033025e2ff460684bd0c821bfc39dc0290e7519065fe814300c605cc096812f005200c401382e717f111a60048033025e190402884bf08d22ff46068711168a1b243c68f730e7700c40178bf917421c261c581b701451b26028800b00522a42234c64100a2002404384690d92002c014803f00e62eec82a87808d9311a46348033025e159c60c8bbb036e028c235c0c107160d6a234c4bf00a200cc09781c90aba3ec438c863d0cda19c4234849503361c24134854300e600a4051838b08d51906004803317962f545f280530aba30645ce84af036e00fc0c3816104662fa4046c4931f0d00260468009015905ce3c68f72815b0014152829b00c6078c39d4009815a00cc27a8005011a01840318009130a1d3c0b98c6117ba2e44375917f193105ce04689850d92002404680ad130a1d3c01984f5000a01840318f8b22fe05cc5ea8b8f1f4a31c20b9c005011a0184031804b02e6190401580730c563cf42b388a7970e1ba460a474f800a0184031804b038602c43a78c6117aa1b24800474f800a012c170874f164a2f7401584c91f311d3e002804b0d9240045e58b17170642042b3802b173a1d3c4668073030e0d7c315862f1e5a1a045b281ef019a3aba364d1010ce102b601984f5000a023403080630012012c2b586c9114e31d405681c301620ccc002804b0012023403180610aaa31d423a88c5164a2c5c0b984bd200215fc2a78b310dee124c27148c58aaa001404680630012012c21c8429005601cc315862f0a9e1a040c28a59071e0d6c462808b03de30148008bca94b30304002808d00c600240058033086210a41af818714b2448428f8161050611844384a59881e104c43848a7800a02340318019003600cc24684af03091b262aa84d30c82318458f8bd5171e31c4015834b1f2e3e92320c173005619041998bdd17221bac64c4641896e0ce460c80730c5609a479e86fb09c63fcc24986411706229c5cd4641896e1ba481a8bc317da321c62b8cbb1eba0f7c61c8233115105ce5928b11162e2cd419c86ea815b1cec046c009000a012c0468c6117fa2d3c58f807d06963d44315854f0c8240245ea8173015a072c3648c6882e72d3c5fe8b1f06963d44315854f20122f540b986c9800a00cc26b816d1f1615ac63a41738d922d3a046c08d001200140258173067212f452c8ac9005601cc7b9862b04d23cf437d839d0cba012c0338b3d0dd22d7c5a284bd006612bc00d84f51ec22a748644ac9897a0ce4586911100ed296619c8a5900562c645868057162d296614d82a503c200140368339009600cc21c8431085210d4039862b0a9e29645a28b431f623f2c5ad824502262b245af84d303422d82564c0730c56153c61a807916a2047c5a44a59867212f4870437d892a0bd20b9c005009630145928b5300560ccc039862b0a9e05cc5c8806717ba13243784173806630145a98b25000a))) (q (q (ReplayFast.packedGroup 6 0x3dcc1ce854d03ba2d121cacc1517961bac1ca43a1982a131402980731ee618ac1ce8f3d168a018445343218066027c5fe8333001230041ac83211632433c0e08c0c86430b9c019808d013e2ff419980530012128c097855d0716028c0cd81b7174201cc61a862d0c56305478a8f3d099a3ce4233849f215e3dcc6088b870f1a15fc6068f1f09ea3d840c0414d813e2ff4080c3330181027e0a68325013e01945a282e9011a26bc5e58051001200cc0448c0d06422c6403e810086433fc419f8bf8829b027c0328b4505360ba404689af054a07845e580510012133c0198321163243640a64321813e0a6c174808d135e0a9403281e11796014400484cf0066157403a862b0a9e0c840a6cfe91819027e174808d135e2f2c0288009006604b40978005004e15747f8814117f22e84250833f029902360058005008202345fc833f0016001401e808d16d200fc5d0804117f200a4004809f17fa0e840be8bf5216a2634600804f20422e1a1d0c08d013e2ff4005800500822fe401f8ba1094200f45b4802900122f2c02880730c5a030436a835321ee3002087c4cf1fb9027e0058005007a02345b4803f174201045fc802900660024029898d17ea05f40e08bcb181a00d43888b44811b002c002803f007a01040148009011a0e843a386c9021e05f404f80531326265c4d18075131a18ac79e872c9347313c8658b4a932f002c002803d00522ddc8658b3a932730c48658b48931b3d6c01c409f987e2dbc5d5809f18412616316862b1e2a3cf418c846709823ce45dd410f80160014020808d0d92043c4a7c3590181043e004808d07421b240058005007e00f40978ee5017a025404b810f09da0302466c39b1d4d043e2688033094614ac296848309de05ac0be8293054208e47b688cd025a16e430b8415021e24ac2da8944919b0a4c21884290bf211842d28413128d1d1e00483a109a21bc67ee803287431bc4046803300120704005800500822f445ea832d00522f9401a84c107422d0a378c08d0066002436481c10de11bd62648e0c8de3058c014800b006a1bc45a790a116b11bc602880730c56153c79e8fb120ae31a2364c00b000a0104059c33f066630fa046c00b000a00240468fd100a2133c01f803d008200a4008800b002600cc2518f1901661b245b180730d0618b4315819b0daa153c8738fb106e6403c5bb46c980823c64028803f005200cc039862d0c561b542a78fb10d9243dc17a8baf19020dcc341819b201d1b2601f803308ce12840b38bbb03863fa2343c4a305260a842bf85a50b7209d411c40b39e3201440198b6b174e40dc7ce825d0c56313c629854f09ea12342bf8c57098e1bc45488b4a811b00240058005007e023405986c9008200a437a817d0e8e01dc31686d51e2a1a1c60e90ef17491a1e0058005008200f401f8293054208e421a842907d200a401988cd174e052c8458bbf06e62f1c2b785f10d0d2336019803921aa434c0cd8c5318b623162b78fae8e8f310c5d78c25013f128404f4039894200e237fc0e110c11bd604680c10016001401f803d16c601045b584a10052002401980770c5a18bc36a8f150d02439c79c83730336403c0058005007a2ddc2af82a505361bd40f38b3b03960e7c27689ec8deb04bc05e81c303e11b260058fd081670234004800b000a00fc01e804100522f445b28b9d094201dc31686d521622f641a980c0811b002c81180098066002404683251fde1c14046800900660c947f7833f188d0236004808d180a02cc62380310dfe2f743a38c610dea132402880730d9232dc31546f5811a1bfc5ee8051001230140598c47006200cc37a8073176618b425781b702c21b540c3823104662dc40a58c948e8f023437f8bdd00a2002460280b3188e00c4019812f0e8e002c03286f516a601cc5d9862d0c5606dc36a854f01463f1c1b990668e8f0ba40468009025a04bc3a38bb31037050401f80268e8f002437f808d17ba301402880b3188e00c4039862d1e2a1b5425086f505ee054c01e80e116e11bfe0468009180a02cc62386ff05d226bc01e803f16e22ecc250809f0e8e30a40278b91132e047c03b8c790c5a1b5487b4747811a002460280b3188e1bfc17489af007e2ecc250803d16e200c401980730d0618b40cd86d51e2a0bd417b814b02a60dcc1e18c950412028425585a50a62120c2f8852b00d615dc39dc61b018d1bfe059853e8deb02cc623861d894200c4097814d80e61a0c316819b0daa3ddc05140b3806604b409782e7095a01041c58fef0622028c0cd81b7176600bc0598bdd028626bc0138c610096018c033807316a62e44316862b1e2a3cf479c900b0dd2127c6488c9914ba2a3a059c02f00a201cc316862b1e2a153c79c8467093e1bc40b38c9516a6070c1ef899306bd02360468009016618740058041007a00fc0a686f50ace1bfc30d873b092a440c8178ff317762ddc25d809f196630c412b817703861d1c359868103e11d1e817814b208232ba39dcba7092e313c25c91048dff159c020803f007a0ba4019873b174e2dac5a58497009a01cc31682691e2a1bec0a984e3043212ec25c8c5318ae1bfc627473b8ace00fc01e82e9006626347978373018e02840cd80770c5a09a478a86fb0d5a40bc7f98b630976052c5dd8bc3177e1bfe27a857f09563d8237ac61d1c76) (ReplayFast.packedGroup 6 0x6dc5668ad115b20e7401b84688073000c01987b3000602341aa8ae1007201f426583948073000c046835515d22bb45708151064a00cc251812f028613440bd817d0072027c2bf907d15fa157c1cd8833091a02cc2cf86870a2614547fe40b3882625a204fcae515b200ec250812d05260a8411d8b0121a6199435a82f702960f0c8898ad0807305f4001835515d200cc0bd8ad9064a128c572809f161217c405986b70c4202b401c819b15a20f8c46240b38076128487382f706e60f0c7d6409f95ca2c142e38b00811b00cc251808d22be023401984a31e62000c57080030066027c0a840ad8076128479c409f9fde01f2046c0330ade000c584407d95da2bf45748add064e4282004c51f0139000e01982a5025a0a4c14d812f0012023404f8003064a01f40b9814309a2070405682490ade02cc1738fef004e018c0f380c3019605f40e582d50cba22e2124c033000600240b984d1064a3f020e0c3250c7d05ce019800900060c94044800300fa26040e0809f015a0724019800300fa02b4152829b03c60c9404f800901663fbc7e480050096032c0618061049219c41348173005600b458742499f6207061998bd482e70ccc62f8b8e819702e43798890815b0ccc634407d80060c940048079899e192a024c24f1389000e001809f011a00240968293025e01f40568049028605ec5d5802f074231a42af8079187e1874025804d004e2d3c05e817d1eda0304276880680f3050c019812d025e0b9c1c580270146012c031819b00e62d3c31781cb221d012600180ad00fa02340198009025e2f5402880cb029206dc384817f014600c4610837300e618b431586d50a9e0bcc17a80790786127402440cb815a000c5ea8051013e00cc0048bab005e01cc315854f019502b60468009025a10c4214812f05d226bc0568027028203041a9845d023b1dcc071c181050a1ffa056c07d001200cc7f882e9011a26bc04f82a5053604bc025806900ca078405b8d27015a06dc0bf80a306e6047401880730c5a18ac36a854f05e60bd407183c308ce23140b38bf0823b2e2c5e88c4f183a130c7ae40e380620bd4233849d02ce2fa205bc4cf1fd102b6056812f1776313c017868300e6066c31680a30daa43a2056c12f0abe02b40cd80a306e602dc7d8866d0ce21b2c13483af00e60e7c0188b4a816f2e745e8802f204e439a056c63d173a1a0c5e8407d813e0234019800909460a9414d8005003602b405b89af00ca434403e81e101863d948078d271e9e22443558b0c816f027c0018005009600cc0048b1f005601cc315854f016e018c5ea80cb9f62070463440b7854a0a6c5a780c301c631a437981e7211901f6046809f000a02b4025801b0066002425182a5053626bc034806521a207840618eb700e618b40bf807d162e2c4458680b7163501f6150829b04c2032c5e88b8316860b7c1bc807d0e8a198c45540cb82e6032c5c5811d167905ce60e8b49023b0de444740cb85360a841368249016e09845a58379115502b679d8373000a006c04f808d00660024152829b019602b44d7806503c2030c4468a0f1a4d02b6002804b0006027c0048033163e022401580730c5618bc2a786cb0159032e79d8373000a012c001809f001200cc1a88b1f005601cc315862f0a9e1b2c0e080ad809631a42af8fb1075e2f5403186f280070234004812d015a00ac01680031d6e330c5878fc902fe2c8c58d811d01f608dc065411d8012000c056802b005a2c3c75b8fc91646330c0bf8b1b07ca032e2e98b30800700cc004808d015a00b401780310006027c25180cb174e2d8c7f7835507162ebc18883c307ca2efc08e874f00ae0e743218b9d177613447ee411d80a604b403b862b0c623cf43708fbf081a2f0c2e983f5174a2dfc03082590231032e0198009011a02b4016803100a60c4c04f84a3025a0a6c0978141036e05840bd817f01460e2c5b58bd1183a132402b8f5d16962e2c0308e93004e03041ac811d0ec102b61d080ad00a60c4c0468009019605ec0b980730c563cf439686f300a601cc31686d5006604bc7b989850982066c05183730716439c627417380a604bc03187b1017a01cc3158f3d06423dcc26081728643014c039862b1e7a1ec41cd8173825a05cc65986e9172e05ac08c417389a216da065c05302e60c8401a806100e63dcc315854f1e7a0c6c1cd8be501962e5a190c17306410e8600484cb0de10e567848032829b006c7b440ad806600240e080ac81c7132c27a8569054a0a6c79b84cb0ad213d47998004815b014c039862b1e7a153c04f8009015a0534190846709822cb4071817b0e590c8621c8431085210d47b9839b073a2d6a0b9c4c109922f920a6c313147a349c0da409f829a023404f8bfd06660024190835517f200c40b984cd074226ca0b9c00906420d545fc8031013e2ff41998395098a2d140318bcb09921bc40b9453785ea3bbc79c44c5806200cc04f8bfd066600241ce8f7309823f74606439580120c841ca835517f200c4019808d013e2ff41998053054a0a6c3d889b100e618ac2a78f3d11ce2f2c2628b45201630342b4854d0a6e16f2262c09f17fa0ccc30d8c0d098219021cac00906420d545fc8031013e2ff41998c15098a0e540b9c17318190e5604f8bfd00660ccc190800906aa2fe401883a1072a305426284f50ad2)) (q (ReplayFast.packedGroup 6 0x149a1c1c45108760e0c1f749e78b262b024e2c5810b41270e502826f146526ce0b582cb1dbd26c62f08205055526be163913e82b305640c449a38282050c0c1447388e6154a427c0e1109d265e29c89ea93270804132498d857a0b624c2c51b0be92606397860292a703842c9821e929f133c246421d8b1608724a6c1e304fa0a7c0e34207877a0eec10348e784f20b6a463c4ab1d69096e12d81e0918b0804155421d82920872453ce851d7d223e7408d58911b12942d0484f9dd2087a426c01f00220272384c5b10e111aae164817282b7056c355481b8586167422985fc87030c941c0480b85763db22dec48308f616f2403c4ab0a5119de0a2814303c506be33b81ae8fff12bc29447b388f614a23d8c57f1db2167a3c6c0ff02c609823b9c239096608f20d6c2b7035a19dc2f7474f88aa146c2fe47479d2e180a3a2c72f0ddd074e29d81d287ff16cc1dc8407020e0ffa39ec08720851cee14f822903751cb623f84850a9115c6305851d0ae11c4629c8a6e8e1316bc527470583f60982004c00903711bd638e8e971add1bce272848c839b091c0e646f1899a16e20e6c24b039a429a374c19303751b260ab81bc8d6b0b0c89c46ab81d608e216ec51b05b91a1e02083e88d070184092466d828e18fa332c42122b1198e0af80eb022d19762cf823c8a6f114429b44fb89da13ea321c0d5022d187614f8291054a1872320c84d109e123231fc1fd004d18be22882fb08d60f9a310c36514dd105e1ad841706bd187676390930555186e0ab81848abb11d476c454580820c4229bc2fb0719144e17d841307d9088611082aa89f705ac0c344c587760f9a235c433071911a6280895288b715142a3848c84bb00dc12e4435897e202a1f2c33714b50f2619b8c34833b0abc0ce43af86623e1a1d0c4bd2191012624f804880ff13ec03f40a980a602a21cac0b1018d0e1e0168c5e83f30b0489d413f827e07e21c0c03b21cd06d602f81b486bb0d0c7eb4321856e45e218ec04520f1017602e86e8845738442e185cb0b92383a05bc4af016d0236115808c80fb12c403e4319857e231a16ac0471f19092678b8fef037107be16180ef0b3a08f20e3c16b1f090706226845a83430a640bbc28d037505ce3058ef482a30a7c147814b82ae06ea08ec1e303ce02044a6410f80c605da071c52505b9032e0ab8188816f00fc0db8160813f0e041c3843a811b034c82f408980a2400203ec045211d012e096812f1035012610c81528053018405e400380660a9414d8003005205445708af100922b3403e804b15da133c7f88ae90676022456e81e1038e027c04689d8813f0e7c7f48afc811b000c5708049159a022456e81c705360a940f0804b15da0ba403e8029006604b4150812f011a027c0a0817f004e01a456a826120d5027e001802900962bb403e803305360124152808903c22b845668add038e0234174809f00d202dc56a906b15fa13b40f4855f12d1027e14d82a503c204b40978027018e1cf2046cae1159a2b740e3829b054a07840a88ff115d22bc42148435007a2b441f483c913cd0226014800315e201f40a8803300962bb47f88ae906760ba4044404b80fa000c0248acd00522bc45708151006604b4097839d065e015c56e8143011a2ba417380411fde009c0338ad509da05c40b6804b20d50236578832f06260bbc4a7407d80060124566802915e22b840a8803315ea159c1a3807d15da0d7c1ce8059097a3fbc18c908715d101f6014800315e22bd41a38ae10ace01245668151006604bc174807d135e2b740e38f5520122ba4336838b0d02028c0cd81ee80fb2bc457a834715c20544005804115d20d847aa89fe8097070c0e581c715fa282c56e4049800601240328aed00522bc40308ad500c62b74264804b15c200cc19790a1215e1bac57e86c1160a19cc26981b50386068458440498052000c5788151006610c4214845d00922ba419d80c106b20d84174807d011326bc0bd817d007a2b6457290b515a101f61748af115d20cec060812d025e13b4044802700fa1dca044cae915e22b840a88429086a00f40878ad107d22bf41e4855f157d01f60a080e280d70a140c04049825a04bc17380411e36009c0a1811c8073128404f40358132149a014c03905d2000c019815115c201241928353069e2bd45748567092a00d44d78029007a00fc5688ad9011a2c04255806b00fa1be481784e315fa12ec27a8f610afe2c1203ec6d51e2a3cbc056837303360282035c033000601241928039069e2ba41a98af5092a0ba401a89af0052054401e8ad1007e2b640468b01095601ac0a18ae10ace04b48ae809700fa2bf425c902f20521be41e18f1502a6082429885a50be2120c2bb89c280fb000c01c8049006a01ac39d4035869e2ba41a98af515c20c9456e8f55159a01947cf80650069012601c800300fa2bd486e8003006600e403e8af520422b5457082e9054a0a6c1508acd01122bf40f3839f03963c4418e806b160a09ac0248adc80fb0304001815100663fbc3824039800600cc03e803902a23fbc1ae80c081870cc406040398072000c57a40b380be1bd204fc03b0a6d01f601c8003006604bc0a8835b00fa01041c5846a811b052c10c90b280fb2bd457684bd02860c94019812d025e0d6c17384ad00820e2c01383110146012c03183e10336) (ReplayFast.packedGroup 6 0x178462c8ed318a113ce05d8cb086cf1634371836709e61d123d5c4bf00a205a412286bf1826170c2dd8c168d7f17842ef863c8463011c12585e3086e1784154842f084e177c0a082e7096a08c43d58583182e170c35f47ab96ca01442f085df17fe158c35fc63d1825158e24985c3182e134c1d78c0e8463014402384bf04963ec435f85670ac608cc1188cb116f2124c016871b89c61bf447c456380a23ec425f8169048a158c2dd8cb48ac701447d885e10bbe170c2b146eb896a178c2ef823302ae329c599838b0a5d1afe023824b097e01440b48b6509a61afc04481c300ee12fc2f085df0c5609a479e86fb169602ec2aa84e30b66124c31e8cbc8d7f2d9426984d50bc2177c63985c318de18f61198a1e8ac7287c65844358ac610d202bc03111f1011e35f824b02fe2bdc5ef8051180e011c6498fb10abe19c431e8269033601cc018802d18922dcc11882d4808f092c0bf86bf17be015c830817f008e2d945b8871b1935011e0bf8c6315ee050423f84d319361bac5c9871b008e1c84030802b005a2c9c7bd8b728e37318c57b8c4900621c8202bcbdf180e178c153829d03c22d542a9805709aa318a35fc24b02fe2bdc35f833f18911afe125817f15ee1afc1998c628d7f2d94125817f17be2bdc60386bf09aa0b54649823116e600b47ce46bf96ca1354649819b00a22d44603424b830e1eac3d7829d0546092c27284cd09ce132c13186bf172a1c6c51d87bd8b5e331238dc5b119891afe151829d04c60504254894f06662e6c639424b828212a44a787ab0f5e178c2f08b65091a092c6208031067e17842db8bd700a231cc7cb8f6e84971afc018832d16e21c6c151829d04c6092c3de84ed0b621f6a3decb9517e5092e12585af138d1c6e153829d182e2fbc264871b09da1cb40f18cb5039202cc29c87bc8e3713bc38d8cc5039215b465a49c79f762d2a35fc5e10d7e16dc62c46bf97a613247b786710d7e014c2d7833306351eae5d787af02822bdc25489c716ca1eac57549c795be2b8c153829d054613342658263160e078c4e38afe8f57253c2f185e1091a1eac5b88b068f572b8c56f85e3053a0a8c2d4824b04c62f0c3ed87ab09da2e825e1c32715dd253e2f185e105d2253a5d2c4b50bc2177c5d24bbf8ba22c0a1e3c047078d2eee2e58b0696ef177c2e18b77186e0f7c3b947af8f5e307c5b28baf185613945d9cb9518791ebe0c38ae71766308c1968bcf054e0a740a084a917ee1ebc27284e70996078c61981c901662ede29c89de8f5f2fdc5e785e3054e178414e848d176e078c61981c901661ebc29c84ed0f792ede396856d18791eae153829d0a6607240f185b10f552ece2f185e102820ba45d78c2b0952253a5d7c4df030d2e9e2e385cd192e31ec5d2c3df0b3d2e862a48afe973b0d1481f4b9b854e0a740f18bff17ae31ac4e3c24b039216bc4e34b9798ba0cb458547e18b5e1f825cac295053a177c5c8c2d30c251bc62f086f097172e2c6114b8f87c6167a5c5c5d118dd2e1e61e85cb19892e0e198833d18812dfe2e58c728bcf162c27f85e696ef172c2e48c2696eb156c5ff84d5181d2dc62f085b696d711c42db4b6989a6154a5b2c5e30bc2050417384b509192d8e2e58c5896c3328c8178c4c8e2f1c5c2e88ca6816707240594b5f98c631241968af696bb12542498c5496b70ddc24c887f90fe0ed259ec2bf16792d660d28f3896af069469e48d796ae23cc28388d696af141428188d884b70a7c12d4b538062126417b4155806e127c0aa4b518abe18f25a7c02f00e52d2e2648f6685f300ec17c4b498e5e1c7c3c94b458c9e04d25a1c433084a0f9a322c64512bd2cfe04c81bc85f33bbc17c4b3d8c1a17e259dc28115112ce60fd827722392cd615e909c96630afc30582dc8e6f185c0714595831a1cdc74f43d1a1ca16541e84b2d8b5e100227dc27d09f50f9601783e4809300dc0244677854a000c27f8293037d047633b811c965301847c046c385961b0a4d8c12d13612c9667e833d1a312c8e11d8ff704712c7e1468264963b005400580a296370054005809a9633137424644fd80820c32116c38b045906660cc84fc96272c4467e8b131a312bc657883ee962f0a5c146823a960b035407a473b82822c5a1edc3bd07b5198e0e48b0482bf0b040af86630e7608e2588cb111c5a0cb47244b17828a06ea589c32b1a152c4619c83451c3d2c3e27f80028c3f3c5c184861f0962045a586c4a5095208ea582c4c31e992c06253830e95fb448411d473b85821cea57cc45507192bd614180ef141d2b860a08ae095e33c5c08b4ae9812e009a1edc1fd20fd0f5e1ed83d695cb1b3c1e74ae18286060256ec2c11cf915162568308845b12b42a24221845a088256cc58f0e291c1603080630e0918fe763863f05551dce23e84710b3d0f2e0ab83ca8e7b35040d48d968cbb1dcc32e421b8562193c3448639026a1cf410d4ad5820e04e2568ce9f1d9e11a2566cecf0bd92b260fb8a3c953b0fec6ba4a1f896616824f3ca1f13ce28a250fc591143d2a460308110951f0b540b084af07192976158844319a9296e13d82da92a309fc4a84a1f8b1e287a52cc377150d160e26c858288e711c42394a57850a45f251ec18d055e18e2516c47d1f69038e16280e2941f104c0954a0b858a0aaa379c4e90de527fe0dc84f5095e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebe1648f468f570e6c278870a815b0694056470b89821c2a3c4c7f105e21fda3a2c1a31a910d365888337069a0d0c710433586520cd467f4717862a1fd2375c6eb0e2d1c6e18a88308e330f3410c87c886830d04686471785d20b9c38b8cfd064e342a38bc2e905ce0ccc19f8e1e8e1b113445a470b80be07243868fb08e0311fc23b84ee8dd70d2417482e706760cbc67d46e383f60b048b046bf9d3620c2359c2e905ce2a6a31ec45908ae3aea2e1c58f103917066f883fb1af5160e1a5849500620bd435885828b1b11c423d852a8b070134852446d80a600bc2364509892e138a0a7c49b0e023c54284814f0bca08242d045638b3a2ce2279c49b16b1136e225845c89770b6c16982bf0c2112d624b83a085ef00ec17b4493889e2cf221acc3d0baa327a1dac09901890d9e1b382f486ff12fc2b3871a86fb155c7fc43678d6223e21a2c5e31ee10ce62f182a7053a152405d84d703c10aa6419855f1815016602c839d2035090e2f084db048507162a0853b151501d65778c6b17fe319c02ec0510cbd015e2af81c9073627b2023c04700ba0c947d5805d00ae011c0bd8aef0696318a02ec057008e05e40bd814100ea12cc1548c2318c601746208b6509b62dfa02ec141008e01d425982a900ae0714633817b18c62ffc2b3805d0bc6177c19c837306f214bc0db8b2086731254018887e86571acc36583b4838b011c0bd8057028201d425982a918c62ffc2b385e3086e178421384ff038a0e341ad8c4106ee203c5438f610ae5071602e804700ae050403a84b305522ffc0bd8c6316ca12dc3c44075808e3bdc0e284ff00ea017402b804702f205ec6118c6306722ffa0e2c1c500ea01740238179065612bc6178c0b0673440c38b432b838a015c023817902822e2c154c5e30bc20ba458c41c580ae011c0bd85e30bc205046318c8f05d21374257848c80eb011c0bd817900ae12dc0e284bb00ea0aa20e2d11b18c501d62d6824b1936174461d405d80ae011c0bc817b0bc617840a08af715ce2bbc17484dd038a123202bc05700ea2bac02e804702f62bdc25e817915ce17842ef832b0ba22c0c5858a1f0b3e08dc5ca83c315a61554814432b808e05ec02b8af702f22b9c0e2c4b3177d022626b85e3073a154c0ee8ace80eb011c0bd805715ee05e45738b6509b62eea02ec04702f6015c57b83131e91015e199804702f605e402b8c2b00ba12cc044405d808e05ec0bc80571856014c02e8c4900ea022664b85c70496326a03ac031008e05ec2f185e10bbe287c2cf8157078601d431686d516a60bcc64783730a5d0176023817b02f230ac2f085df16ca136c5d38c9a80af011c02b8b6509b601742e885d50b9632245d28cbc80bb011c02b8b6509b605e45bb8c3a80af0ce425e8053008e05e402e8c1f0112015c7f9408980623e8202ec089008e01740e285cb0553092c65e41c580a617842ef84b3173a18b436a859f0786071202ec33900ba2474360405d808e0ce402e8b8d16c6178426d825f0b8101762f0805d205a3162044c04702f202242e88c1e8113011c0bc833900a600c47d08088849717848164089897a3fcc2e880578aaa2eca023c24b008e015c5e6808917a60aa45eb837f00ae011c56f808917a6092c1548bd700a61bec1348b9c85531afc5f582590b862fba12cc5e10689022602b824b008e02245eb842f05ce050425a84270bc610dc154858317de1afc2e18bea8113015c56f824b179a011c35f8beb09260ce488183a080e702dc064405780e61bdc2a7824b00ae011c35f8b030b862c1c2dd824504b21c2c56b40738496015c5718047097e178c21b82a9085e109c0a0807315d60b9c25a85670d7e2c0c24985c309c62c1c2c18f4880e7092c02b8ae3008e12fc0398b030bc2170c5838b0b01120cac577834589b216da044c5e10bbe3fcc817855515fe184c13c8ed280e71afc125405784961afc02380730a9e1bdc02b8339049602241a284350ce209a40289107097e178c2ef8b5d09c615541b385c316660df46534367808e01cc2a786f700ae0ce425f84e30aaa01441258089068a1c6421a867104d2441c1b384f30b76134c13a8b61016e2cba279c5e30bbe01ec59b837d836e1ffa1b3c5e30a922dc465a434580a21afc60985c30ac62dc460b4089808e015c028824b16ca1afc044856318250226125804700e619c4134854f0dee015c19c86bf00a2441c21a80470112011c12586eb09260e82044c3a109262ccc05b8ca680af01cc2a786f70ce209a402384bf049617842ef8057068a18f45b284b505ce178c21b82a9085e109c0a08089092631bc64285830b9232f21a2c6bf00a22e7462a85cf1889071624a83451fc5015e039854f0dee19c41348047097e092c35f805716ca071404442318b8601ea0e2c0510922124c6378ca70696441c1a78fef166502261a584e30ace2dd202bc24b0d7e01cc2a786f70ce209a40238b5d069612fc27180570ace2fea039c0470696092c2f085df0c7a092c02382310f56071437d826900ae0144125804704621eac37d82691f62402425f8169048a02240e18b4d06ce3e945c680611fc201cc0168b6c86cf31442f18b6918b107165ae80511f6212fc0b482450112070c21a84e30aaa13cc2e1858d00620b7c04481c500a23ec425f8169027a23e431682690daa0df41b38fe28b1b) (ReplayFast.packedGroup 6 0x963cd870d02ba008475d401b857a0d5c009845708b21834307848508ee1e6c04c8527004218f414d801b05a50086153843c8037004c167860f0c1a121423b835708b2115c3cd80990a4e082c17482e7065a1afc76f863d02fa01fc29f40138036008407a8013226a0bda009c025089e112c23b84890b3e082c174844d090a004c17380210a5e028c2ba871b1cb2353c73f8e411d060e6c1bc85c3106d03d6012844d089e112c23b84890b3e082c2108485048214bc07a85750ee1090623f8489057a0b6416385b90e921d042d882ea81eb082c24284770a5e15d438d80f51d05009639f8717004a090400d811908fe12242db90a30e591cfe12082bf22e10bb6198834b19f5094616389da8483090441b882f06ae453c41584110ecd0906128847f091209042db82ed0e2e0baa176c27b1e810bae10582e91d120e6c72e424185d6082c128848508ee009400d8013004202f489a8d770aea0b6c29782bb04da03cc17682bb06ae10143a588431076090470b47398e961daa175c0c70e7109461288753090a11dc012801b0026008408882eb0a4e1cfc051871b1a9e04c46b8473f88fe12242db82bd226a0b64163873e85d7121423b82eb05ce1c341c7852901321ce2128c35708fe11dc20a84ef04a203023b8c47f091216dc24284770a521c3438d807b14b61c5a3a9c357004a004c16d812122da03ca39fc7170e5b006c23f8f05004202f410582e91d1239746c58d5d13ae375a359cecf1e5109461738250841705241ab872d05ce1cfc386856b0ad21acc3b0820b0e5a1cfc0a4870d0ad60b9c2b483570d67105412880c08417052439f872d04161c342b5847f090a154c6bb82bb004a004c07982ed06ae1acc20c42ed88ee12242d082ec8e971dc48a7877c8e7f1ddc39681490f12183c1ab8405090a11fc00980210aa635dc89a82db0576028c13680c90e961d4c8c2873e8eef1cb40a487890c1e121423f82bf0eed1e260a4835708fe0ba424482e70ec2104420a87fd0b6e1e243f785af0fb638a23cdc01b000a3aec14a82a7008e06e23c4c7890fdd1e3e5c7823883eb0aec0fa47779aee154a3a6cacd0c091c6e3c7885b0f461414414437586ea16ea38bc5b10fc110f602381ba84a310f4128470197062d7a35fc047054e0a540dd465d8ffa1c5c3f742ed85ce0bb4320c45107dd05260a488028bef16c403d43cd8886164c75c421b858a14742fb420b88aa1c020a4c71b029106ae229860b0a3a27820a4c6bf10aa45f4244847708fe1214320820b0d7e215415f81ab0f7214ec3a683cd1042111c3bb865d0fa2052484e87e70c0a07dc137821b0e5d082e0d587b90cba1f44158848508fe11dc00984890f3605843e4864103d6152c29d8dd91b3a082c2ca47c98d7e45f442a47199d9e181235fc65d0fa211240d587b91dc61c7474b86be835706ac32e87d1029211dc012801309121c6442a85a10b2235cc66980f28e33428c0d5c65d0e3219743f382c908fe12242dc85b103561c6e142877683570b4c15f81aa8e330b2423b801304f205ac1699051052205840f181830ada12ea32ec2bb04fe3db43a6832d8036008417bc0bd018d07e630580a4829305243bb41f584e6426a0a4c8030292037442a802500360a14091811922321f4445388468293295c0a441ab90aa11dc24487d10b4216441378e1a82931d340a48821091211dc23f84850c8207e420280dd035620f407087d10502255c3dc884702463a7c1dc85af01fe45a20d5c48908ee11fc2428641065a07e20a4c2f710aa122423b847f090a19040fc80dd05d20f343cd82b502921f44070883d0826205c277884709c216dc2d7871b1ca905261e6879b057e122423b847f090a1904140895722f61ee40f5818d0cba13fc2f88117047a05240fa81aa8cbb0bac1738af8879b0bac173852501323bb217bc0dd0bca0bdc1e6883d01c21f4414082bb0bca122432e829705a50f3623b848905ce0bb422883ef1676168217bc48908ee11fc242864103f2208417b883d065b104c1d5881685ef179424480dd078603843e8828105763a4414b865c83f31bac3fa881682a305440fc42418b1e0bda07ac0f50482112c3bb424181ea1dac3bb844f0b1e1df207ac35701ea11843bb40f585ce03d475d8c5b05d231d4149829b04820f340908b0905ae0cb4401841501810f361738c5b05260a84176823d16f60fbc14083cd0fed090607a8ebb052617e41738c5b05da09045bd83ef079a210c17bc5910f9109061738c5b05d231d4012801301f62c2420980f9865a030207ac2a3052a011c1ab80f501f209040238bc905ce31741768b7d07de1c62120c0471792048461e82150f9903e61208121047503d607c83c3004a004c1738c5d079a03d45be40f9808e0a54151802500260bdc07c87c901ea09023ffc5b70f790bde1738c5d008e2f2401d849d05da0fbc3ff8209101e0c9485982f6901f11fc244880f0b6e1ef440a480f85d231dc1738b968fff009400980f28f9b11fc24485b70f7a1f3207cc047179200940098209043203e45be479f9d2e17fa380c2eb05ce28fa1abc7010f3e13b41ab47f585d20b9c1ac470185d20b9c1ac870106ad1e7e37580c08f1f1e3c41285070f3d1e3e28085030f1d0d5e37582e905ce0d5c06047f183ee45022e0c5c11bc51f6e38b87fc8353379c6ca81a91a7d)) (q (ReplayFast.packedGroup 6 0x1404445409d866a33ea010c047054e00840dc856b0239005600a800b01390d5e083826f0b663ab21a2c40b05e210fc1e9432d894a1a3a18ec399073636e2078c18f1dfa078476280f103710bae018833f06cd0ba6040803d002503f62698ef309ea03f20bbc18f02ee3b7a173c065063d0aa627a84d5029d0a7622684608537042c0868148820701041168311096217f2009c01302050996009866c84b3004c31f424b8026187208ec0130239090e00985108427004c22d41c580263c020b7c01322b90596009859a81fb004c07e414f80261232013c013004d053623d837080b30cc47e28058827704ec6ab839d1c9904ee1cd839f1aa902ce22083d080bb1044450404980920172044c01315c21bca024c5df0166012414a829d011213a45c840898026011c2f185e115c21234268818080df128c2b7852880bb0124023818880af01445a740498092015c60380c106962b8a02bc05d02760124059804700de015c0a680891b622ed45dc8adb175a0d2c4d58491074215cc37b81851e7a01640a78b408113011c0b28f49092e06140b786f90dee3c5479e86ad000200bc57783af2036022457f416f8ace12d428485ad048631ca0b2cc8f15ee318c24d833308d9053602b813b0bc6177c2568fef0a5214bc2b5814d15ee2c9c63185bf19250536009814d0aaa011c2f08f490f1626942878185096e05bc28489830df2150478a9123165d0536023816480af04ec02385e30bbe015c2568fef0a5215542b5814d02cb2b6c5d68b150b7e2ef20a6c1a3164e2b2c60c8b2080af011c0a680571772323c3c08c6680af053402b8041008e06942b28bb5175a124402983af20de084c1ce8b41030a053e2f184d703ba154a0a6c04715b6069457d406f80923eac0374057808e053402b8bb8829b06940d18b2a8277011c153829503723fbc010405d8092017462480c1067e2bda02ec05d00eb0cf4060406f808e061202ec0471752125c2b38aeb069600bc1bf8c1900ba2f4a024c17d009101767d58c4080af069c58a40498166178c153829d00ae012426786e70ada3cda024c049008e0a9c14a842f053a109c2ef814d03c606ec037805d15fe320c6518213069215943c581c513550176023807517622f6c579805d18fd01d6023855f00ea2b7c56d8afb039206944c4877f038901d6023834900ea2f8c5dc81c90986014486b8b4e80eb157c21b84270276253c25384e9071a296403a413b808e1e2c3d681a503922e7a037c04718062f345d18c0f15c60d2401790db21ba2d1a024c047054e0a7412c902103c601245e68ba3182e2e240b28ae280930a8c14e902104d61784125813b17ce2e1456f855f0182013c017833f00de2f4c31684a71fca0c7478a856f16ce2f8c02484f1034a053c5f5413b853604ec65a8265160d0a6e8108b9915ae09960178f9c827704ec1328aff02cb00bc0b24265898e016c12781690ce607243d487a7129e16ac24784e908de14d44e5424b85460a741358047177a2e7c5e28b810392157c12787a713960716274894e82bb069432f4075808e2f4c6268aeb1752314402ec1a500b9015e059801300ea011c2f182a70bc20a5414e80570aaa15b42b784e509d2078c0dd848d02ba0ccc408878b0f5a15041098c0e82bb2b7c5718aff0f562bea02bc07502ba0a9c14e834503c607141998adf15c6015c57f41c5854e0a740f18047038a2ef457f8be7196a00bc39042418482150429c89f4848327a429d8ab6838b07145db89d88427011c5de81a5194505362b78a3880eb2f5c2f185df15de2ffc0288075094615bc836852918d6066c5a8407597fe011c5d685e318ce069403a856d1ee102ce0a68c7701660ccc585415d8bc20a6a059c15d01662fcc12587bc8167090464f815d016632e426585e10ffd02ce009853302c6090464f814d18ee178c15385e1053a306c0f181c901661eb429c86f313bd05761208c9f029a31dc0ae8047179205f45f98b0b169600bc360863511f105362f185e10426090464f84cf02990906060834b1615084e0608c5d067e2c2a0a6c4a7029a3c3a0aec15d187a084c3788cc50b8e173466082411915084e61e80470bc20a542ef82a3193e10d42e88b87191633042dc87b108e2084a0aec15d04ca3eac63b4265802605740a18c3d008e2f242f182a70bc20a541518265193e134424684a5094e128c5868cc1172e32b460d81bb042a06944c5426582ba178414e82a3055240b413242a982ba097c5c3415d848a30f40238bc9161600bc14e82a317e6098c130904f18ee3f2c33586711e2a09a486983e51982322c0ae81531ffe125c64f429b899a16da120c0470bc20a542ef82a3094a1e3c44642139f120f8c11c415d808e2f242ef8209042a084c660863716f90526009809115d103c600984af01e1012e009804b0009003e0078f9a8027004c0a4824102b9004e0ae80130fde1bac202814908221ff43fb85af0772180c3988ef10cba0ff2120c41506ad082e213842f08c10576009876081eb0ae409a401b858e006a03fce871ba607247024025857a2a3200dc27321bd004e0a4820b090a11dc17483570026183c306845908ae006c294870d0e3600cc75d8c6719460e6c154401b80360af41ab801308ae1164306860f004a13fc0018ebb00fe0d5c20a840f0e7101fe23f847705d20b9c27787010181) (ReplayFast.packedGroup 6 0x112416f82e50b1e0f3a181c44905be0b94733858f1e890aa6307898c85370aa417082e30536183430488050fe61fec29c8e9d0e621ccc778862505d20bde09b83a285d30b9417085af08050b3e397913685530aa416782e505c61124351863b0e3a1cbc75485c50c050b3e41a884b059e1d448858463226e1ccc31282e105c60e8c29c88590c1e2022154c2a910960aa416782e505c61fec41684490d0a1cd42318e9d0c1e212214dc2cf08c50a2614d828884870b9417082e30c76090a167c405082a1dbc154c2e505c216bc1fe829b9de21cc489b42438dae090a023c1b1008d0a2620d82438b5e0ff2109c26f1235071622785fc82df0b2c13c89a881e302643324077869601da004c00901e1059600482ce829f0024174414980120a6a0a2c009055103f600480fc828700240a440138012004a0a0c009048501fe004821280d700240e2405b801205ba01cc0090dd900d60048164804f00240a740238012009a00fc05b1fa500667f585f8802311544c2400980120044035807f0e862b8413e801e802301ac03f875e801311e400881450046122c0a080190e8601fc24682bd0012066c0dd884d06e60e2c570828504fe0e3407985a1064a00d41f6840f10e100d623c848b0b42004401180f302820c0c1cc8d610072359a010c41109b500660a1814100321d7c1448181003f0a0c3ec826d0f86031c0fb80a70cb21fe200cc07f057a00d401081c30032007c17b4497814e1962144c14302820a243af448d828a0504802807e83a702ac0c681d28913395c89b448788aa17f2242c57709ea15e2240c4cf08ff01a4191446f89ae07747c54225844a271221ec4f3034a18ca21cc33321c10f3622984a5094617d219ac33f00ed0b3e096816f0ced080e06e813481e30b2c0c781e102ea177c16280f102de04b446240f1858a177c165818f0cee080c07841c18c120702153c0e10799096e19b833484970a5c12d42218586158a0aac21902a9073e14c824a839b073c0e6415f81d6057a023c0470441056e141815a84970a9c125406b887a0b3a010c011004601ac6bb82c9004210e2035c06b0eb110f6162843c88b7177c5054035890e11e40a28141037200d439d42cf859e2b8422d87d904da1d7c14187c303ee45043fc445b84fa1d7a22cc4a105d50f4e20a8462859f0f4c16785df08de01fa1e9c2bf05b2428c16384870902152c22c848b19a616e43ac83d30a763a2222cccd30ef110f628e873a88730b242374427846a0a1a02cc39d00b10f4e2d8875c8743136c2258d4c871b120423c8143028213bc0c24303887a1da203fc30300fd051e2b48d9c80ff051c16382c900fe1e9c3c383a10bca0e3423c848b0b420f4c167c2cf15c10f4e15b81430282381c6ea848503921c642f4407f874217941c6814705920b1c2408479091616e42d0807f0f4a09bc2d88e1b059e3a2a03fc47909160e842f283d30b420e340a3848b058e12042dc81430b623a2c03f82cf0ada268a1e9c3a10bca0e340a382c9058e121c24084790916152c2dc85a1090e11e42f2852907a61dfc3dd85030bed0f4e0a185b100fd0e860a383a100d60b243ac43a18742051c16482c707a6122c24085b9090e006400f8553017a109c3ee87df0a8202ac2d78d5a884f07dc51e879123061e5a1e9c7c10f8a460c3e543a1828e0b1c39783a10f8216c430385410f890e860a382c707420f4c3ae872f0b62181c2a0876487a7051c16383d30e5e35621e9c47909161fac249860d1d4216921d0c799055a1f8a1c6c58b028e0a340a18141071a0e843c185930f2a114c2fc82cf03010e861c681470b16124c16482c70fc61edc15687ce871b051c16482c707a60e341d084ff058e10e45a48d588743122c16384810b720b24213845b08b2140c1d044598fae1fac3df82af03ee1652213c2c9084e116221cc5910f81109e24384810c1e154c2ba43d187aa0e221d0c07b0b2216c43e0438d8fae1fac3df82ad855e0a560c6892c828f051c14a8e93055a0b4c23c848b0bbe1684240845904f216e43f185b119790ab60a3829505b20ab474984790916051c2ef85a1086e109c243860f009214a421c83a107a2215c1c682fb0aca0e64609443988f2122c2ef85a1085e109c65385a307310f4623c848b0bbe16840a0850308b62f040d28c12855b3a4c23c848b028e177c2d0848707a6304c66087990c1e14a43ce8565194d051e15682bf028e09fc169430384fe2b820a3c2ad0022007c00c8145028e0afc155800501462cc4214800309fe17f421c848108f2122c2d283031d4a0bec57c43a18742215c28288268743141c2818822855b0ab423f83a105760f42242ce07034a37021e8c479091601ac2d083d10282381c6e081a50ea911fe23f83a185a63a4c03582790ef61d74896875a87330e842c88398855b000c76382ad08ff0b4457042ad80d60aec16d82ad04f21d6c3bd83d10eba11242f7871d0d220d5c3b64477867a3b9a035c143028201aa237c145028e0af439d8b0f0555116e3e9859110ad11663e7859110a110f6070875a80130af400881450282007c004873a886b113487c43e587ca0ccc19f8d6287cb33341938cca8383113c0e0851b22b10f4e3c185910f410f463ad85910ef50e863eb859310810e7e14682608733163c3e3437f899e40c21b3c5b11161047646b88811112))) (q (q (ReplayFast.packedGroup 6 0x24ea10dc959121a460c49740478b72011c4af897712fe25a422283650572453c89b848912e21cbc2c585910896193c38f863b124e1e4c1db84ff1526191a023c5b9057a086c1649051031e14044ad895912c214e415c84490e9a122427f85911dd606ec48f804704e6044c2dd85b5125d140625582b90a021114234874d0e3a14e474b86548437086c4ad8959121a25848c182b9089224bc24490c70b22247a10dc4b30c0a1cbc38f85b3074e086a2dcc61d0c1a276c05d82c7064225dc4b48917230624e2190c5bb09663a242d783208a5714ac6b78e9915a914ae8a78932896b06ac0b984b512be23ec4ac8e9d0e5e1ccc38f867903a6243430e8eb112c112d624184b512ee16e44bf44b58be614ac4808979096a0adc222874c8a5716e4255c3a712d5120e30e8319092618342c684ab0a56120c2db80bb0cce25dc3228969122e16bc2a080ab1aa2356c335cb1d0d75199e2598e890b5e0e9c4b24655a26e25922dcd1370cba1cbc2dc89048c6f18dc30cce850c3118de480896d0caa248a0d5c86502e618dc0d5465d8d6644da31bc945127e18dc4a582b9127e111c8a78489226e250c2c585910e5e112c48d864f0e3e3ca43c988f709fe2a4c4a083650c760edc323c647081e0faa323c3ef1e2e2b7231bd13d1282251420285af0c6e250c20783a5127918de1b28447077218ec39786d70c0e0e6c1fe4619888a3ca477188f48bcf0e944b243218b6224d2126c90f1222233c489423b84ea08ea0e5c53b0e9906ae49f81ab129106b621f82ce83570e9c4a041a1929207ac47b419d849a04e20b9c94702e606744ae8445035624dc6ac872f0e3e3b8c492815704fe3a4c0d085e7162d06ae8638925056616442448974833b25744a38903056e141c2228637124a16440d583210e3a1c8c39486571d2e1a2c0d6893704de07dc0ce86a8835b0adc16389af04f20a3c14886190e9a029c0e5853303ce24520d5c59106421c7474b865d0b220c8438e8e97056e141c22281ab031a24543a686030a6616a40b741ab8a0e111404581ac82e7251c323897d0d56182c0b982db053206ac4be89470c8e240c30582db0cce09fc4924667928e191c0b982c7126e16c4355891515921cbc303854112cd19766ac89368ca73de4319c5b104de18cc0fb91168c8f25ec4ae83a712cd18fe13c8f40890b106445484ed090918f622583ea8b87170c32542cf87720b3a31bd0c7126e1acc6ac4633856224b230ec60d214517de1628523094a17f211fc23f018d170e17385c289eb063c16584f4813b2c4c1a6809c8beb250c070891a8b8713547d581e48a97022c42e44b38a76152a10ec1bb043a17f2177c2ef06b1020e04184b306e115c602d85088967065c0f14233815e02c4011421b92d225ac15c8ad08357182c15f821b0a3a06ac0dd84b30466170c2b845f38a02141448345ef88ce3dca16fc45105bd074e0f581d28bdb0b044334509858a14222f4c27f0a6111de24a8476806f00dc32345d7866623322e2c0950191170e51685a48b731c7c89445b3923244a448b45ad91ba14ec448436f8a7629c20ccc36f033116ae1158e628b47013c12e42499e2e09240dd459b88a20c141f44571857a14742b8817f0375158e14281868aa717cc28a87568a9714e4487453f88423ee229ac4711cd914be09686668a531c3c0de44858aee12142a9446b884611aa266c4d9099a0d7a293c6ff10d913e61af8359094e0c42041c4f901060dc2109c213125514467c88a090b1e2802287c5230b49142628e8ec489eb080422d44e19f6e376226bce910b162902269c2bf213912d64bb853912c912be17d840f06b112862d88a30883f16c4528441b88ea4162201c41522b5090e1218ff8879f055c32942438e06090c3524399a08e04421c6c36307250c0e309846085fb0bbc1e742e9871a17aa172c72b0c050b8e45e88e905c6183416d828510dd0b8e4768449057221bc17188a30576431c7488281115e0a5c6ac872f0e3e399c2f5913111c10b8e4748ebf0e3a3a5c32b912d0c0a22bc29982c7213a09ec14782911e82186447580a71d3e079c44942e185fa1c92144c4cf21e5090e144880105c60a24422877504860ba420280ff025209ec17042e385122114224885305c61f94083839885c70a2415f909d0ee909ce139880a85c3100c3f242df85f62d0c1c7429b831a3a8a144c2e108860b7c144860d05c20a6c269830310250b7e14d8463080a0b7c121881285bf118c202824305120b8417282e3105a0ea41d28849103e107c59886d105be212a181c30310950a2614487fa85c3128420d8289896a0b8414d87ed08120a2220dc4a105c212bc14d84a109c2106c40684d71031138617282e308920b3a26bc4a10b5e0a6c17282e10c1a124c59884d30b16135c46480c108120ff436e86c50d321c4c26d883f0fd202941ab87d489b713842eb44d789ae10243b144d785c20a22257c4090512090a250c8390ff60a6c40984af105a0ea425088488837111c20d84d385ca0b8c16744b585361fb43fd840904850ba617282e30db20ba220dc29b083512be208876e81c7183407144a18c1e118a181c40b060512360358023060e0fa2245c0410aa111e6325831f08e2002c186441b90260e94416440385ca0b8c6c48d6e873344dc65582e8859f18ec167438d8b1617b427f862e85bf) (ReplayFast.packedGroup 6 0x3ac2298a05146616c415881f703a2180a075c0e1017e06ac0048509010e03aa004c009016215c40b284f4817f073404380bf138603840d5851d14de27445028a3301d615040fb82b10b62114c30381d1843a1cba0e6c0e10356147416281bf031602fc53789d1140a28cc2d88541056242b205fc03501c209f405f8087011e0644534812301ba29bc4e88a050a820ac422381350c9a3a5c30385a9018e1ed41334191821a073205fc03504fa03840d5851d058a06fc14c8191017e00a413041cd8216016a0d5c1ab222a03820d5c1cd006a334c07081cd006a07440d58e9083a3038416281cd006a032454682a9010e0384162909d050a02ec0e88ab913ee294c51385411d3609bc3988dd90d2a18ca0e8c54b03a216d42a585b10c021cc434a8251079907460e886048553038416281b7151a023c14281810f6a031a128c5b1044309bc31984e083a31cc4311872f0c9e27ec52182b114ba111c525813508a603742fe812b0b161014209870909b603020e6c0e10e6e0942075ca3314ee270c0e88a0481c3038416181cd01d61d3c2c5851b10362cc453b8443044229f20cec18d0a8202ac31c819d03a9088620383b9226e0b3c39783630d9e0bf457c41cd81d60734070860b22d907360e68a330b62180c39a865b14fa442c56a41cd806a03841108a7714fa29a431081ac81c307340758a57133e07340758a57140a07340758a5701c10a561ef853e81c303844e18a3314fa07dc22240e181c227440e684ab01d507be58e80a300d61a1a070c1cd01d603840e181ef0a36114c13e80c7019202040a485b90bfa1ed410fc28f073d080610080e7228d07be0c6824514d2111c537854103de181c2d78a7c83df0d942a080ab0e5e1ccc39a863b0cf2189432d81d5074604e41d283f9138d03860e680eb14ae03820e8c1f70551038650282af03a2270c53b8a330b2603840fb85b105ca087a0e8ca0503a20734075829508aa146c53b81ef14f90a5607589d114ee29a42c98d2d01c21944368834509f6297a0f7c44304e60a9c1dc80870d9a0e3435141d194ee03240438a5d0c9a3a5c74d8a6e839b03ac4a38b31008d064e0a1819281d703ac0e68a53052a074454182811d260a5c2d881ef0c062afc3988ef107fe2b0a14ac0eb150607444dd8a27055e0afc54689af13ee0a5452941d181d625ea0e6c0eb0b322a0a075c0eb057e073454681cd01d60afc14289af05a60a5c15681ef03a2261c4cc89b71d3e1cc477883ff1371074615f828505a60a5c0f789af03a227244f785b10c061cc477883ff13e507460f581d0855b03ac15f81cd050a26bc05d854b0bba0ab40f589bf139212140fb914113e517766ec848503a2263c1378998890b26fc13789c8855b263c4c389990ca63a7a0e8c18d0909073615680eb217a240c07582ad04fe177448a89371d3e07ac0c6853b056a16c475187330cf207440e684e189c2376a2eec0eb218e0ab607582ad057e3db41368925135e24dc0fb914112e90ab648185dd0176152c15689bf13f607ac2d885bb1c010ab648a82ad126d17762cc80ea8b6b27ac1d389e2879b284c1d38a1881d716d41e689470e22181439a865b0506031c05380af016203ac09c43cd940a1c441e68a33138607dc8a08a7c879b29f430287350cb61cbc36786170b6a28144a382a714ee05ac13e899b03020f340b0803f01da02fc4ee81228b7309f409483e3024516d653780bb13a2267c0f585390c2e380a2d9c4130c5d166615f89ae8a9714ec4cb452ba19a1cca190c2a70c520c820c9c39107260c1c1b6802280e30c9403840cb83d2064407240898196064c2cc80888a1b0ffc2fd8ad4843b1a2431c818b043914062d78e3f226d12ae13e816b1336060427481d702c1125e035812484a329a41288a82890b14ec8858ea2890703745a24445892e031a190c2b112a50aa61588a5d0b26213a130c1bf017e0a7c0c887b504c109ce52e9143054d09461d38a6e843b0b1410e40eba2e6039607280eb004506ae14c829705061ad20b9c0e50045011e0b981ab006a21a402382e30c1e21ac12882a9226a0b1c42f918310c5094612882e30cba2172128c0470c1e094422588750d560afc87e80b90142152c171886b020a217c2d785411a6e03f469a425190d2011c12882e31e8209b4436840710da16bc56c4251808e21d4355886d05c621ac42f824d86ca1504280404790d221cc02384ab05c616bc894871d0f3e21aa0fcc59105661222023c86910e6183424191350176094419040358356011c0b9860f05b609b42318405006a07e44ad89610b5e086e89b872f0e621c7c31185dd09be226c2bc41f982e606ac02380350c1e0b6c136846303f20aa489a82c70b76044c202821b081e03042f385af1b160e940838930843709cc126821b229e14ac055896283f305cc02381ab0c1e00d40fc8463081e03042228d770576179c1d2861912d5111622280c683f3183c8b681f8888b19ac064421b92da43c449a41f98c6e24a44bc8907088a25ca01ac6ab13b60b1c01a821b12b500d64ed82c70632143424990fd0d56183c231848503f200d420780c109ca15dc29983a512ca23f4487892112620ad40c690c2890b1aac8b684848a0310fc2d78dd0896b0fe41d14445854e450c69643b7889e18342304047835605cc02384b484e725ac4bc89192306)) (q (ReplayFast.packedGroup 6 0x9e4131437982e6031a195c6751d39098e1658f6d051e05ac131425786f20cac7d4410f830a062412b810e803317e477980190a1d0cc61a483311a310d260f28347065e34320f2c34b06920792069c07d01a60f6c57e45b587d642240e24423884642da176c5b5067a0bb2088c0d9022116e6665833d199d125e24b8f168b6b16d419f83271a1916d667f83331c4116b64e98a7114fe460c51a45498482274c5388a7f088e15222d5c4490e99109621290728b5310948324527939a299c5329183145d09060238a6b0b52080c29382408b532aa453585ab148a23242d48aac8b572a9c55483570d2e1b6c1ff8aa30822118c2d4860d155916a64538aa684832aa452285ab154616a4556844f0c1a090423145ab8a322aa22d4c4490572163c2838aa68a4f431c535452580122b1a0fcc52503f223ca292c5a905c6230415f85251aee225a292c8c111de21cc4648525116507e622482e303f2149a2d4c2e31182149c477860d114e23ca293c5a91166230429387311de223bc10182e307fe23944398519850214622d4c203218e2302293c2031ab2431c4594525a3062372282cdff0ac237e224fc04120e91176004838c887f0ea41d58a64883f159470043dd808203221e4c5af121632ac2ff4375937a002444342df8a6e10b42d342a588e21eca12dcf0904b5047608e831911aa221c28288ee82e705cc09680b1000a050c0234173850a05ca11ac00500960a94149800309fe06ec1ee417385920a4c1694137826e36020a0c0cb02ae0504371808f03d205ca0a9c5650abe159c7384057866e00bc02b849f079211b4316862b1e2a153c0a981b5046a3f2a130c33f16b5090616185f90b1609045388a6b074a2984126c415008d090620282c3008e0a04464841506ea0b5c30f82c904822ac455e8a4d230627c2120c261049a02ec553841f152e09041788e44849b0b7c522824d13950b7e28680c101560e944f2426195422a2c55b8a47087e0bc41dc826107fd080e51389270406118c16f841108ba28aa16fca25140e249c513861d11920b7c50d445d9442453c51242df9382460c4fe4203840628845128a07144e18348a78a2a8407289c22584111436281c3068a2b08ba0ae42248a250856122489b858b04061cbc1f582bd166a193c38f80dd13fa1e4c09a918309fe021c76289c08407162c515858f144228942d78ed1132228ac15b82df08921e4c27f8a27144a112c89b872f0c9e249c208820289f7157476e44b59142149c6b94497881e44821e7c27d008d0d8e0c789ff1d890d36461815f82be2a02006c00d00160d8c05e42c19cd63d5c737415f94e6057c5318315058229b420485af226e1cc439987351de2189432d83fd165a10741dc84b5069a29ec4ea83cf12950b060af8a63074a29ca0afca8109f6252c0af8a7b150a1b6c20a890b14f603fc1a6812904ee09b428885af0a49057e542865b081e169c231842d14e6252c7c785af058227540af8a6d0a6e0bec2b783608583031c05380b1015e125c09c415f86ca1504303872f0e661cd4312865b096a111c31d415b8bc2178c01340cb82ae0b0475e80cb212d056614690a882830b04141815902be056c27281ff0281166653e8009140a16164538a848a930d9474d872f0e661cd431d86250cb612d2101c435010e080c2a440f181e20a7225ad1330a8202ac25a4571880a14022a9c05b0191152e17d85370be20f9a115c51b002214fc2458664835706ac2d5822b1c26173473d41ab8b161b941158e650ba63852075c1ab01d60d2c19f8e2c8a9342dc80f45478b0a151c2db4525880e176a28ec16b1299141e37a85ea859f0b3c283450981323baa283c9d30a72273a27dc735226d13d6268826689b70a3c58f44d58a4a42fa255c71f0c9e0ae43c9813509fe021c855421d803a087224bc0ff08a3104c24b421d850603942f6412f825e08720c9c451032501b6058806c86c702541b144a1825a13d2246c5df0aa500662f0801888a7104c17d835906fe0d820e6c413039a0a142294485890a1cf40d38b56890b36bc3a28dec88ab0324229c0c705fb0bf4095444584de1fc21fcc33f1a250f3e1a08201821608021b6c1f704de1962097c12f06d90f3607d812d20790db6228843b06da08721d1c4d9206106be0c681ae873f16b42a08539112d0e5e13e8a0c864307dc1378320871b1844669436f8b1e12221a6ca81020e28da042c195015e0db404880848683031c06480b10285096e747854882db3d2c548406d82da01b204ecb13013a0d3412d834086d73c3481841e5866639220f0c4e709d6009a0e7cef703ca078476b8ed509aa073a1b1c18f058237f21a2c4ed06bd0bf60a78128833b3a6c39787330e6a19e432d819c85d3020401141cb8a060adc0e542e585860b7216fc991142a3ca451542cf8a820dba157c5af09410ab60a180c885530c741fe426195ca1b5a128c5af083d090e38f82e8841f13c412141af88920abc04581af1e521c7439386a10c4e083a11ac1f7147a0e5a10ec451091906be283808b035e3ca20e8c10b1325073617d8f2b06d60e4440382de83572c94075c33b068e0d2467f40e180c23c740144089808a0c3201ac00d110500260709115035600d452b80e1035600d40448008817f04a411a8124811314741e7828301120542004c0e10356147405f80091386) (ReplayFast.packedGroup 6 0xb1424985fd019206dc0c083cf0599005e00e8017017903ce091804681af10cc1b880db046e1a4a025c04b01ae0f7c079404b8096031a081c0090c1a0b6a079c0c90a1e0b1404c81028097012c03680e985fa0322036c06d0191012e064850f00963b041628103012a035c0048493018e108c2da80f30466128407380e9050d03ce063804b058a035c76080950a1e002421185b5029e17f47f78325036606dc04784ff0006124c87e819b017602f400b806501e615241678eab0b760abc2938dbd1cb634c41d3825281e7088c079845b04ea0b3206bc50f058a17f427f80030bf23b0400484570192023c08183d50919012e28782c500960f7c88a81030191012e258826d001243f428782c50192023c04c8095020601f4186859d0b2e0a8c036812508c6031c0c8819f005217c405386830b760abc06b807b0096077c182820314fe232c51a42a3801206c6306846280970a7c042818500d206c4025845a853f0b140bf81e10a2a1ba2075c0eb06c2030214cc3ab01810a461de83ee83c703040f18f1107c9094e236802f0bdd09260048178848f143c227817883530c540604183830627e203fc60f00fd069e2d782e2834706a40d18d3b034a35120d1c1a3034e36aa112c225064e0ccc682422587f2389a110ccf3066637aa10bc5e5013d081e3468cf506663822102c2c30c120b72042c35f010a03020fbc35b0be5079e17880c083cb163c28341e38b720cfc1a58d6483b343ac59141cf8ace39d20e6c573013906e606388be833f3bdc0cbc19702fa0d7c060419782fa02120cac2cb0a39060e45389f282b305e459a8cd3057a0a147658f6d08ba155404f8449030615bc0ac80c7011e00a4091870901ba12ac4c04183857a0a147b685630192031c04787b481af023c02d80d708a105e645f8871032a23c415f8179151a22520bcc8bf032a23c44388183013e334c1b386030e621a542aa82bf1162070c29d828505a60a5c14c8179110e1ad411088a482f314ec0e18555056a06340f5859502f2091c2704195857211240c188b110e222fc4478d59114a1cbc15d82810e3e399c2f584d711c5060e43888bf04f60b1c86382d3114a0afc47888a705c505e6295860682e7183c1e940d5856e267a04fc09f150a027c52a897d157603544ab89f923062b1206aca2904de1fc4562409f813a027c0048a5710e1027e00488be813b25ec04e8a53013e080c0fb80d4813f0a0c04f40d5813e09b404e8a531586094c04e810714a5027e4778a830a4a2b0c04e8a531ade1cbc327871f013e27dc4ab905104060ae44dd81f708921e4c7548639033e04d410b87f0813f2b0c04e8a5323062ae204ec09d15060b1c25d409d84fa25ea046c16b04f20b2c16d89af05220afc2f081e28107338c1738cc880df0b6430782c913b60af40c7905100de06e40bc911506c6078a037d051050a01b604c804680d701b416c8457011a0c94024806b20a2063c15e844b04c60b2485e8395018e0594057836b05564454103824908760bb40be808280db112c16c808d064a0124035818f057a183c16489db04c601bc04f8113217a01b40b282ab040e445404e82491db60f9a04ec325222a092404e409f85923b24035408d80d60b24764806b20a2063c15e82c913b6098c060844b081e169c211842f08620aac04f83e9011a0e8204fc2ff0602088c11283ea80df0dac0e7406b81aa103c06080d5081e098c04f811300d6065c14f82d9018e03240ec85c300de0bb41f08041228e08ca037c60f0592276c03790bd0a2d035604f82c900d606540cb82d90c1e276c13180c7019202c40ec8173018242f406a41738e4a0c0417d80a281ab0c942e1808500de145a04fc06b05222a32042c34903ca0cc4685406b80d6112c16c82c913b60de404289570822008421183eb07d210bc25889c505560b440954085808e42f404f806b08960b6430782c913b610441a081cd08460fac0968049010a166c2d0843513623b5c16882fd03cd027e1a0826302260b64035860f0592276c0969147077a0a8c10280c706d6021416f809f08ae03541c180c881ab0f7c76d85f2813f407c2cd85a0810b231c80f864108ae027a035c38f01920b6406a8457018e05cc207804907b20e140588143059214bc16880e9010a01ac01e82630c1e276c0c185178b76162420f8517040516262d78935124644b44bc441f80f60c162ab841e81ab0e3c06380b10192050c06a80e9007a0b2422582d90c1e276c8ad85a9085e2a3c29782d1060a3df446383e6860b14fc16f8305078b06248af8180871f0e3c064418382663b54836816103050e3e01e80a3015e031a16cc2db050a01fe16482d9051e098c03f83c50b12011c226829d084a10ac089838f01b6050a2c4c2c905b2098c1e2807f051e44d406380c9022602bc02080230146036c215829c80ff0b244a880f708960b64148828f05b644d44ed82630b76178c2c4846308c20f8420785c30bf601fc76a8ee10a7e011a2fdc1e302fa17ce17680c08bc70b244a880f707c6118a28bc939225a25fa03fc07f09d215e428b804688bf03dc1ec845e88eb11d45b545d9a1323662131c5e304c60b2413c82d31e820a447ab85d88bdb105422a45e7931e3ca450945e391ce09e40b5800905920b4c14885d90bc3061c2eec56d0c21176e6f985571be9143e227800884c7)))) (q (q (q (ReplayFast.packedGroup 6 0x14c2df80711b3a18ac087c1dd02663cf4087825503da2a746d04163840e058c0c24077840e0622025ccd7040e366402586fb04d201da0e6c4b920c23672025c04b04c236541038d99039a364c24a825920c242646ce84b9043909860e68207062607da0e6c1cd04b20d3c1038417008d073612c8cd7069e365402982071b3212f420981cd0242357c016817900e20324134822d0df6366c2488561043907366cc8d910b9617446d18da11b3e41f481d9099039909661038d990322335a103c05519ad051e0d48a1881531adc31a807080ab01546ca8101028e105427380a906aa364c018805300e2175c3168d9d0daa081c0fd824f86e6011a103c4991e12366a0a3cda300aa365408083551b2600c42eb81791b3a00242ee40a980aa365408083551b2615540a980a91b3613040a340a98aaa04040a98d9b0ad236741cd82071ea602a20b4c00b061d01568108d7506a609640be8d8d02d2368412784c700aa43746a942599f5606020b4c35320f501568108d7500aa0d4c0b4867104d2335c0ef83871b263f246af425785ce031a076c0ed03a5094e69181011ca508de5a49136838311041b7400f801e2c6c1cc41ada26e29f20a7c2e3117216bc0a788bb0772101c22191370e623bc4154414f82f20b8c0a7834d226e1cbc38f8865082208da0a7c179085a06b40a78f2b1172219420881c10477078c0fc414f90ca021c0a788bb02f20b8c2088253010e053c45d8179082244f411d414f847606b4171914f04e60d340a7889884770b8c2d788b9226e1cc4778823b11760ee420383fd08860c7211dc1f902f222e411d840f03c508ee45c81f90a720b8c2d781ad085a1084215823b0582184c2a581e2847705e417191370e5e1c7c0d6842d084210ac0ed8865046e0d342a58462835b22e445b81ad047609320d6c8b9116e06b4126c3a703f106b645b82e311720d9412681ad117509360bc82e310ca10441268253869a44dc7678236849b05e4432841105c616bc45c90fd0c1221f404583d303b606a46a1907b1a9508ee0bc824d117608ec2088864849b22e445b8365035a0b8a11dc087116e05e4171842b0142111c87e834d226e0ae439784890c9e162c09a80dd0c7908de0bc842b1d523afc2c5889901de18f2112d14b0699088e53f82030fe228d2110c4850376068a10ec32509c5085e192840c840f0c941d94205864a0bca0fdc32505e907b6192831a83cb0c9418b40c1868603020f1c3a90181078620580c083bf0cfc06041db881203020e2c337018106ee19780c0836f0ca406041b3864e03020c8c34b0181063e1a380c082cb11040f241579b661762069c0d101a5047627f811c828309f40a040cb8506032a057c355015d055619e825682a700c41304151a27a00220a7c2050491053630e80088297002c17040f780f203aa044c4a7011103ce19d80c081db19ec89940e7a1d607da06dc20302a2268206bc6170c2a155410b40b18b820fd41f98d82815f011c2088f26812b35e42e083f71bd5023e0c782bd05920aaa025c0c702f100660a985db0ab615846fd40138256011a006c0090a1e012c00680132172002487e804b001a143c075808f0026025414f80c1003213540ef80ed01ce0a1475580c7046610fc2d640958b2e1312047c04b09aa003400c8129008d006600680190236115200cc013058a003c0898f950b3a07ec0ab823a8027012c00680eb00260dfc06340138096003400484d521fa0d640608013092610fc12083a514e1004e025800d01d6143c2fb800921fa0d64277801309aa0644454400d801a031a009c4dd09a207da006c04b09aa002487e850f058a066c2ef808f038601bc05780b102ca053c00c800d0b8a008c00984a1082a03242dd80c105ce078c0fb85f709de12dc23e847b09a208742d283710bfa089421d82af036e0364110836903da19fc33e8f150a9e05540b38d8e8027003404780b1015e0024037804b09aa008c2508013050e044c079405b840e0302009c08f016202bc0118019029e0594162818f0096135428785df04b2076c0098371083210ec1df81e10c35004e047818f058a14540a5400d8032053c04780b102ca02bc0c7804b09aa002428782c50bbe016c07b800d04ca008c0098b0508760dc427b81c501ae06ea02dc019029e023c05880af0096135400490fd0a1e177c20a80e501920b9c04a81f7079a17dc0a684ee8033053c04780b102ca002416280af00de063c02590fd0a1e10ac22b8ef30bf20324291805b036e128400c845b03b606cc06d8237082a088c17385f2846f109c0c04223882a039445484ee8367044c08f818080330b1414b81fd0031053e04780b1015e0024037804b09aa43f428782c50822103c2e181f70bee13bc23d84cb06e226cc089814f08ae17e405283e30445053e0b2804b0a1e177c1eb83d90522154a047c009011e012c26a8411008d023e02584d50012143c16285df002e053c04782370bfa17e427f851508ae000c1b880c9087606cc22d8587078108de287804b029e023c05e806503ee17dc3da8029001243f400b803509aa276c0c880fb0b4a22a42bf858109de09ac20a8223850e03ca0c8c3cb008d053e0a7808f811e03220a7c0bd0f6a01940a781910796077e02584d5008d0646004850f009607dc2fb84d521fa22a412684ee829f143c02584d50012) (ReplayFast.packedGroup 6 0x389c0808d04809f077c027407f899e08fa037c30b019101ae11288ba8013002454287931cce3ca427f8a7714d208040c9401b8156150474d87330e6a19e432d81d50f1a44ca007c047001e2cc400d8875001e006c17185af011a183c03581f50226023a035c01b05c6229c430401b80d6011c0078b31011a01fc00d806f12f2244c48082b9033a18fc49a406f808e01fc598806f1232460c31f893a80df16bc3078463080a3d04136821a80d7011c0078b31011a183c4b2896b114e45b4490401b8a3e183c078400f808e006c00788fd222a21aa007c00f00362594035815700de25ac758871d1d2e35bc498826310d501be007801b00d60534435406b82ae243c0f584b3017604dc14d401b82ae01bc00d8503057214e42d5401b82ae023403582e3001e011c29c85af10ea124c30683190a42078c04780c500363a247848ed7028a12bc45440c5857e02343068493008e113407e8fff1cf2159c701408f8b763cd46c5406b80de02340ab85390c0a1cbc39887330e3e3bc433c81d3011e0314131806b1d6225e449d83ff12e503167588918811f0234249860d029a040c2c58463018a244a037c047011e01bc88a890080df0234047806f09261834081858b08c60316136857080df011c04780c5222a01ba062c08d008e023c0ab85390c0a1cbc38f9115120e1e4c27f82df03c5023e0468157008e14e442e80e305c621d4302914f03c6112415c872f10da103c121408d811a24dc0478903049225f415b897512ce05944b780c523062452062c93712ea35bc3988695008e044c1ab892507b60d040bc408da18e2494124897d12ce3b3474d808d1229023e084896712ea21c40478937218e229c492408f808e0ae404c82bd1ade1cbc38f879309fe14240df89150316150486186c9124901be483914f11fd003e00780ed12cd003e0ab8047001e023c171806f0189023e1718113058e098c4ed890112f2244c22481ca801f003c08982c7218e276c4b588a71241003e0ab8047011e003c08280c581320384062410581fe0414195400f811e011c0ab816301c203fc0b6842d018e003c795818282db023c0ab816301da038407f85a7018e060a047c08f032a03b40b180ff0226098c0078263008e18340ab816d07220bec0c1416d88360a9478485b702dd023e076806f022605b412584650f5e0ce40ba8235011d03b60ab817901fe011c089826301c2245407683b512050656473811283070f24436416383c6055e439809d129225a44bb81571272460c48b806b029a25c48a7897e82af027416390c713b6080c453897e82ab15940e741278342242208dcced01f2377a087c1c5036e33a2073c3d11601035e1c5856f01d503362ae81aa80ef3b5418740599a0e06cc68a404f8366344a026c18703123eac073404b832a0e5c2a381c68073060c4df402d86f606ec675402b805a335c0158d97009e01440298d751b1a365401c8d9102fa36642e480d68073335c0288d8d00a6365426e804f1aea00ac6cb85d30b9a367c7918da0805b00b46cc804d0072365426782e32062031a01cc02b1b2e00e46d0807719ad00e666b80591b2a00e4023802d1b32013406684a705f6012c0aa896f1b3e163c084c24912f903360668059805a366466b802b1b2e0d4402c8d92819b00ac1ac402d8056365c2e78d9f0b9236842ea8d91021e3c846ba84d90afe137c0268cd701d63f9c6af802d019a01c4315864907e20422087c02b09be021206bcefb1b4102a61d388b8809b035c054804d023502a60158d97021e00ac6cb81db008e0dcc20381271aea0fd46ca835119ae364c027803101520812093c02b1b2e3ffc6cf85d31ff6364208dc02b1b2e043e6d0907707e635d42408d94809b013466b40d78056365c6cc85c90b9e17546d08d9f1b2241040c2404d8072365402682891b2501360268d75009e00ac6cb8059818200c47ff8d9f01520d72026c0391df6365201cc02b1b2e07140158d97007235d41fa80d70097014c189802b010a118c02c8162807300ac6cb804b0236364454f80390ba6367a025c10f00a6357c01680710c56153c026804b0b7501366af802d062600ac6cb8d75024e0a2c0ab4039821e00ac266804d1b2600e4315854f0b7a012e122825f0095035e087804d1b26014c06b8d911b460c4c0158d97010a129c0b186bd0dc2085c2e983c302aa367a0b1c1ed03ca1304264839d1b3a36346a9856d2095035e6d1810f009a364c02981971b3e058c0bc800913ce09dc14080d682c70c4c01581631b2d065e189802b1b2e12c40aa81638786085c36f8f3d03da13240abc1971b190556124868e821f36840158d9700ef3fb402cc6c10c6a2a7a026c31300560bba025cfcb1b1900ae66b82590096103c1038d99009a15846cd805903ee08b469c802b1b46365425e81570aaa10e46a98a951b4211bc3908d8c80b3335c02582071b3201340ab8259082a0d3c8308d931aa6093c2c1404d99ae09641038d9900ee354c02680591b2a0d3c6c9849500623bdc66b8259040e36646c684bf00e21bf410e407799ae09640258415040e366403b8d95069e07346c98031008e0dcc23b407782aa34e40b18d8d19ae01dc12c804b081e081c6cc8313097a014c0fb822d1b36124410e83af0dee043c6ce415582c6363466b807704b2081c6cc802b02aa364c1a78d95097a)) (q (ReplayFast.packedGroup 6 0x3492046ce390322341a045c3dd03ed01f60d3807c80db065401b4017895e002600b809d049200244be808b00da249475f871d1d2e3a744b3408b8012251a036c27f00d90026004801704920e32004c1b100120234537808b0195023612481c68117005c04e81790132022a01cc0db0072043c6ee408b874e29a2039c2c71d2a4272036c01704922a2201cc0db021e0304675401b80e6061200bc0170362006c2aa809f057205e4384808d02b2255c01c87470e3a399c4db89ef1496067455740399d220a5c14082bb01de08f4091858b01fe3aa4063871d014e455a00dc555002e027c01c80dd00363afc38e8e971ab2229c527401b8aaa005c04f801b0492284c49289fb0b62356439787310e3e3bc4754858b13ce144c0368a23020e051c200406d83b6288a01cc555013e11240bc806d13f63564397864f007101b622481791d7e1c9c31380399fb603d200dc01700361c7474b87090c05006e1b980170362155404f8ebf1d52399c794858b0036240c2f389b705760a0454c401b802e06c40ac8046802f0354863824901aa05e4131803900da006c00b813906ea2aac0458447008e0924158827b158a44dc139872f1582193c51e813501ba08441068a0f03b6140209cc139035e229c5524139914e26e200bc01b049203540bc826300720b1c0a881ad0e6a09ec32d82d3018e05e40538017027203fc10f8063055906b612489671d361cbc38f8ebf12f9006e12480d502f2098c01c806d131e06341638279135e0a3c00d8a1881ab251c0368009933e09241a680d502f2112453e8599035a12240e082770e5e162c53b871f167200241468705018d01b60df806d02f106fe1248b35037e071e502858514f906fe0a08178822715e42bb80c7019241840898085045a104c7f741b9805a33b40808de2836328cc53e81ad0e6a196c56a80a70371045608a80c68357442c4d640438302061c0218954834316bc2a081978c0e1cc43998ef10c4a0ff4200841d05ed065614c81f8832709f401d80fd09ea13ba052c37b037603cc67d405d808e01140fc81791e820a041368173014a183c0bc82e3034e16ec0ed8e6f00ba1c52052c04503f218fc0bc4045806e0ae4234871d1d2e44dc1714037814a23640c988ab1ab21cbc38f8ea91cce162c4698037113a22dc0bc8047050203bc208804507d9064e01b889d218e22da052c037113a22dc0bc860d014a07d445540a5806e227445b81790c1a029446985b10c061cc477883ff05c500de45b804702f200dc469841105c6229c0d888d8806f05e401b88ab119223641598e730e461b4415382e2806f0c84171400784ba001c01b418b87ba2c020b6c1bd02c70b8c0bc887d02c621e40b68885032607d40c5887b059221dc1ff8ef104fe1cc47a086ef03f1064e0bc860d229e222a0c5c16310f2265442e416d90fa058c43c885d0a3205e20b1c163114e222a0b1c85d02f22324222887a82a33a6c30185af156904766f48d8107ea37ba069c60901a60542059c415081e003c05981171286453c4a54117801e2512059c415001e251420a80470c120b9420a8047081e1014059860901a7146c212908506aa15e2059c00f1286003c1dc891b129617d405940cd82da38d40b18d1e816300ec836407d823a14b403d4045857605e40588045019a01f40fe80d304710336225840f07c20f541ef8af080fb01f415d8f630472045c14b81ff09620b5c306859e80fb1054208861e808b062c009807d008a0c4425390c70199062e00980ef008d02c60bc9121092e02c41138229084618f2058c2bb0162448457a804681633c5c5914095816202520c1c03b09dd05d60178070815b0be4056416f805e142c869416d82da07140608e2a82db345c0db8d0882c703e4727415385920b4c7af8ec28237156427881c90986150a06dc11b1bc500ee25384a309d213ac238814d007609040fc80db06ee058a06dc14d09d213ac25484a7094612940a9804f02ae04dc0b7816d020236946ee80db1c1105be141820302de336467d82190376332c0908cfc82df0dec0808da51c3e08640908d6282db33646748cf501b7069410a80db02da080a0a9c4eb08e213a40a6823f03f100ee274814d03f213a40a68373095213ac238816f047e05d40d98153091e33ac66d81a5007602b421e866103861c0c7bf837d1a2105d627584e9094e12a40a6837309462cfc0b78471047e123c0ba81011bba36940d2802f087a13cc0e186611efe1c0c1be8e2482eb0274226847119d2336467d81a5136a0e6c12d8d0282df128c25384eb08e2058e11f8136829b13ac0a684eb03c60a64468817902c6179425384a309d214fc226830309d6078c2538163095212940b78079009d05be2c8889f04fe05b658b8e9282c713ac0f184a502da058c0bc849311bd053625384a309d205320b6c4eb03c622e40b1c4a7094613a4275814d88e23b5411f8145826e15942ab8de103be33c209bc1370366040468041379c46077c68741138aee41840fb4109882a0dfc1ac41059a3a06440ef81011cc238c47f28e4c8207346c0808e4a81fb11d476e40f1a2ea0a0c8b280e481db03b40d981011a1103b668b81df1c55038e0ef8d2081c338c471281c51a050316501859314e902ae2f886b8811f023c6878d1b036e3402047c08f1c5e0714711408f818203e4725404f809e) (ReplayFast.packedGroup 6 0x7e03c807501b60384071807901d241ec03d8fab1b9e0eb46c2801f0ce209a406083e1070e35aa074c37b1cbd038e06d80791c6d038606d80791a41036e0c88d0101b6063c68d40db81820f7c695907b0461030618f80c10c95033606f811d063e03062388168811f030c0c88d14810703d4008405980b2077c0808e2880a333ac68781a519b500b604e805e8003000406340298abe19a2000c08f00be0f7406480811fde095c042907506e600042aa856d005200b40808de31c9639340288dcd02f61ed46d481c3005e10f2028cde300a2198a016cced1a36347468584f109820e6c1d886c70e0e046c2a18ce503861ed2014c08f0192095c016805f000202741ee808520ea02647f7837b0376343c01481a519b605fc07481db022d00a60ed899c8003023c0648257010a3fbc04080a71ebe060c26880c102fe038401481c3019a00b4041800106f606ec6888cdb1a1e157c21e40cd84ae02140c184d11ebe0414064808f07ba095c042907501323fbc0dc81030abe036c0d2843d00020332070c08f0192095c042818309a23d7c1ee907501323fbc1b48083020a06e408180cd034a036e66e81011b5103362af89b50cbe0e6c6e64083805a0dec0dd80831a22336c0ae8d0e818303a4001408f837e01fc052403980720334018808f0ab2030407081b701f102ae53f82730405004602f80df001e02ac02f80df01b2015406d80110005036e02f80df008d02ae02f80df008e017c05583e101b6037c12b8405000625144a085af035235a40cb81310a66351c7f785748157059c02f815f01be05f427f82371289004628d8295002101d603a80e281170ef420c4031815603cc0458fa301ee00c40848eb303ed022e07980ab01ee00c40848eb3011503de03680f3835a0eb4055c0f70156011c0d8819d0ade07dc0798fab0242061a00ac015063d03ce2b782e30196027409180f304ee06d2079c5bb01e506d61a688a7113106c612b80f7035b06742b781f68357095c0fb419d81ee02740558545035a037c43240f780da042407b81ad03ed03de0ce907b05c611e403c80f38b5e0232055c0ab01e602740388535030603aa079c0ab036a06c407984a31dba060c29a8159048e17c435c81ab05c503ce05580f701e506d605581b50ade06fe12b80f2836b02ac0188109047e03ca055cf17095a3fbc0da81b1015601c416885290a5902ae0d8854501b204440ac80aa836315bc0d841b58d4e004a0d5c5af116e06ac45d81e71c6506c60d78084835b0f747d141098ade00c40c140f381e60422052c0a5035a33f40d98d0a835f11e407b40f981f23472060ce4d01c2030468841ad8202077c70f40f3831e06ec0798e20815307e405480368357076c0f08a74833b00c411f41098212387c0618e2c821306cc03a8e488013042400440b381660022069c0d3001106568b5800882e705cc00440af815e00220bed085001105e68aa800882eb117c004416f8bda00220b3c42500110566211800882af16a40044021804200220aac3d3001105461db8008829b100c0044147886a002209cc29d0011049e1058008823b269c00441119f1e0022087cf410011041e7c9800881eb115c00440df8822002206dc40f00110366225800881ab105400440cb8c12002204ec60f001101c6306800880bf118c004405588c20022029c44d0011000e0018156806316340068534800700c4063800303ee41841d1800f1282045c29c85af1c02159c73b4003808e003c064838b00a6031c018801920c2155408b8f5700aa000c2b08c071bca30146fb838907f6017c6be40038716000c6f38c0b00f60e241fd8d7f00bf01840884055808e0e2c04c80970aaa159c2b28127191e000c728807b04660e241fd80d91b09014e00480470062014c22b81550a09014e06480c7010a03ac032838b1f3e0062018c0c9008e026404880c70062027c1bf8539022e014c0078555024e02ec014811c80a700240238031022e031c1bf809f03c6005c29c800f0846029c04c8097010e08cc47b8943088606ac74e832b056a24ac39780ff090641a2018c0470aaa027c0f18355013a002406581c3008e027c0f1800f06a60d5420780c7014e026404b83730aaa01542af856500e2014c0bf89550412017c54f862d0c5618c436a854f0d3e03546e58dc700620814138850d128903560288167036a119c1758e2480bf003c6738d1119f2017c26481670cde25144a1869f0a1a09c2029c05319ce340c6888cdf00be13241c086af02cd014e06a8e251b4e372c02981750992435a06ac0d50d6e18d419a4071808e026404f80cb00aa15942af80c7012e08cc0f1817b001213440968047001e0d4c1aa840f089a0dcc2aa814d02fa05ac0ad807101b634a46998cf9070a3ebc22b82130c8610ea06dca9f00a618b436a80d51c8e369c7058e3d02de3ebc72140d580620e040fd8dbf1b6e12747d78dba80e338946888dad066a1ac41c040558386078c023853906a60d541b98de919e23784029803100e218b431586d50a9e0e040fd805508ce05ec0b38dc28197011c04f81e3001e0d4c1aa80c7012202641b98555024e00a43da890906d214f40658dc31bd233c46f08d81099200c422c807100aa18ac0bf854f21823762065c009089a132c06f8e8f0a99027e0078940813b002422684cb04b5023604681df00ea))) (q (q (ReplayFast.packedGroup 6 0x2c01a804300260b1c13d81d108aa04ac863807309a2060c0228017029603ea009c0350086017c1428455025201440098041004a00c2009c45500163d7c009803903f1014614284550086017c005805103063d7c2688153073e069c72d8d31038a39a2028c285025604a40688017029600c485e80fa808716ec13d909d025604a415e825f218e010a01ac4cf050a11fc094402780e2237c15c8449114e227c14082bb218e3a44456829702ca141c89888da803b013c00e85af004e227c0fa89950b760b2405d839f1d11009e01385af006a134c45388de806b22b42dd826f1c39009e136828104f6227c3f888ac803b334c2d7801d22320aec1408e910b7605bc14b800104ae037c0ec8058803b01c4027801d0406287422482b9091244dc8a7858b0e5e285c38f80df22521e4c0008a1109fe16ca00ec0c7014e0db4028827b04c605bc01a800104ae037c2988027003901464538a48809f002c04f404b80162502020c071013a01f2018c16f05c6035404e812b01a20464034806706b206041e380bb0b5e0e7c7348e190ba63a1a013c5930b222aca010c4190001006e432800b8036002c171401b8042002e00580d5022a031c276802701e241842b98ef70035008600581730042002c0188173069900860a7914f004222ea018c00b01960552013c00b01aa0d1200ac28305a9002e018801500be002c05280850ade051c78b8026801701e47d58031002a03ac0d78147063e0eb4256851f0016049436980ef02c20612013c001044205b200ec04f1602094c06181911a2500560188001002a02947f78051010a017c058801d0126009c05c804b02ee05fc17e4027802a021402f80b1013a000417180011172076c09d401d802a0214028805f0162012404e8001014a3fbc0208b01094e2c6c04d801d0332139401383bb029e04ba028c0a5093e021200ac01500022c6c18f4015802a414c03c909e802b000400a403f814200f408a80a280630064018805100a500c600c80d501be016c1718031007e07da018c2e30b5e00c202dc19500320b8c06a8079015e037c02d80cb00b9016e00c805a80bb22dc45d88b903ce06a4715405b85c6037c2d7806a80a70b8c2d7805280630354066803080a7037c0ca806a80a3035406f8053019608ac02a404d80ba237a022c045008d00de1268036808b01b406a805f015201c401b824d03f2011446f404b80c602d201fc30908ea16bc019c08f1a4a040472a403180f241ec04640298b5e251200cc0290066043c06a803100fe037c0c58019055e16ec02c403381aa00c403f80df0316006401484fb0306016c02c85c7009e03b43b980f502a20aba018c0d501be00a402640198052037c06a8019031243ac059402387ba0c3a00cc0d501be00a400c80c9018e0204011812301ba012c05e817103d2099c10f8031001a032c65f81788063139403f818b00ea016c0648087021e1554122815f065a013c2888209028216dc1388b1d057215ec34d869d06e6112434086cb026a07cc0f883b10c9a063432b86a12266033c09f40238052032408680c70102042c011803f030205ac3da40198052035400c81930076043408583c50192031c01f82e8803300a400c8031213a037c06a806f07ba0c3c23a84db0292032200cc02901be035405990eb00de0f742a886d30192031c00c8087012205240558123162e1c14072403181aa07dc7d581868053037c06a811f00ee01bc0148031032606aa018c0df01aa01dc03781ab00520a1406f80d500ee01bc03f80508053037c06a807700de00c403f8283005100c606381f702261b9c0188572805300cc01480ec80ef0a1406480df01aa025c8758077050602da04bc0c9023e035404b8fef018206ac0648fef00fe064c028c4fb00a1030604b80d501923fbc059807f0ade03b2059c0d50355025e06480970242031c08f80df01aa01dc580848b061e006413e80b28157037c0558a78816715740c281331f5615cc128808f1b0e35b473d8d250b4636d2044ca79146a143453f407781aa037c0be816704ae07dc141802880a30abc02c4033806203b2014c01f018e437400f818b016200440198075005206cc0808d0309e20e6c0588d030e1633842688077030500a60c58075016200440288e2519f600bc6d281d702f625546e4819b005100be01781a509e61e143304051831602c4008849903be0ddc688805100ef032c04e85310a22013a028c18b0192004407e81830482016425b84d1115242fc04b8ce3009e255409e857d00a2083a03ac0750366077c675407599d204046ee4019802215842b2801919de04048298de48067007c0198019018e1b9c0fb801f006600642aa83dd00ed00ce00f85551ebe060c267818b0289007e06a80b300050046044801f026e004479380531602010433280750066015203ac075003e0dec08140338112007c09b80111e4e014c5808041072610dc87580750066030408080da8023004403a801f06f6040c06f80e1801e219206dc1bd0346058a008c01f026e0224019800101b6319c00840db820201d2008c011018303d40c580c907ba0f541c4907480eb007c09b80891a1e06ec0818fc915f600cc0608d2f01ea01d402080e68183007c09b80891a1e06ec05781028113007c0448d0f01863482044c1910202394203accc702623342009c0890025) (ReplayFast.packedGroup 4 0x1fc0048047094e0094000818b09ca056c00a83d501063f2401380c9000e2dbc1c44027894e009a003c4a7004a00040c584e502b60f540418009008e0c1c00a83df07863f24064838905420a4c6368aed000e2eac0bf823d12a9009e064809909f900960048002803b336c0ef8da4801f004c007401986ee02b200ac00b009e06a408b400d8572057a002c12d000a050c11a40098032004c00581110032002404280eb08aa003400a8ef70309002600c8001022a056406380c90026002c00480d908a6044400681ee801300640008115018e1154064801300160074092803d001202fc072822f00ca0d6427c822d090e0442004c0190002032406380090032007409280c90026031c05381570016009c01f817d06fe129c01580890b760abc012807b1dae16940188565012a0312018c5651c0900ae00c8eaa804f0064000801d024a032401e80c701320dfc27c4025818e029c009800b01120abc20f4009845a002200ec01908aa05fc01d800109ce0a0c13e80c700c2067c06480ff04da004c00585bb00120c8c1168223055e01ec20f8ed70b4a15940158df11c0a33cc6e280571bd5006606a80190026002c00bc23b1171004e00e800b0026035411d8016803b00640094017802e00741714017804e0b8a009c0130ac6004c77b80848027)) (q (ReplayFast.packedGroup 3 0x24001801f005900160048003000a03240008009004a15cc2bb8047003e035a002c4ed0003095c0048003000a07dc004802107860054003856f0aaa000400280750022126c00c802f19f5000600a800900020084003809d0ade13940028405018e00740bf804700522514235804b00b23f342dd864116521b0c0d08908803b007408081b319b1001e0768005800a00240234005804e04e41ee804904ae001c00480c9018e02647f78003013a15cc0118389025a00141198063145a061c0c282d504ea0abc7d980328047001c0648fef0012000c2b980c707ba00041ea808b004608cc2394027800200240418020800f) (q (ReplayFast.packedGroup 2 0x400380a8801300140008037000f00040708003029a00140008013002d00160018001000e0274087800500aa03642f4800b024e10a413f816702ea12d2003c001003500160838003801e053c000c001001200142998003008e007c00380d300be055c2b586050a6e1cbc38f834d001a39cc4a140078002) (ReplayFast.packedGroup 0 0x3000a05440008005000e00240264005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29955 : (runProg 6 (evenMask 217) (s29955,get4 s29955 0) p29955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u16 (R u15 (R u14 Z778 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z779 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z780 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z781 14) 15) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4535 u32 32) u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),(R Z5601 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2214 u47 47),(R Z6466 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7683 u88 88),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4804 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1451,(R (R Z5741 u32 32) u107 107),Z1451,Z1451⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,Z7846,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4960 u12 12) u107 107),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1753,(R Z6018 u68 68),Z1753,Z1753⟩,⟨Z2748,(R Z6843 u68 68),Z2748,Z2748⟩,Z3811⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z5418,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1956,Z6240,Z1956,Z1956⟩,⟨(R u113 Z2928 113),(R Z7339 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4604 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1335,Z5634,Z1335,Z1335⟩,⟨(R u109 Z2313 109),Z6498,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7735,Z3328,Z3328⟩⟩,⟨⟨(R Z297 u78 78),(R Z4831 u8 8),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1494 93),(R Z5792 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩,⟨⟨Z607,(R (R Z4983 u12 12) u103 103),Z607,Z607⟩,⟨(R Z1814 u103 103),Z6068,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2777,(R Z6869 u68 68),Z2777,Z2777⟩,Z3875⟩,⟨⟨Z1106,(R Z5460 u32 32),Z1106,Z1106⟩,⟨Z1996,(R Z6354 u88 88),Z1996,Z1996⟩,⟨(R Z2994 u124 124),(R Z7510 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,Z5670,Z1358,Z1358⟩,⟨(R u45 Z2335 45),Z6536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,(R Z7762 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4855 u8 8) u32 32),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u93 Z1531 93),(R Z5845 u48 48),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),(R Z6708 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5004 u12 12) u32 32) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1832,Z6116,Z1832,Z1832⟩,⟨(R u63 Z2807 63),(R Z6975 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4004 u8 8)⟩,⟨⟨(R Z1147 u88 88),Z5517,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2133 u107 107),Z6392,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7565 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4738 u8 8) u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1407,(R Z5713 u32 32),Z1407,Z1407⟩,⟨(R (R Z2485 u80 80) u104 104),Z6578,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3491,Z7819,Z3491,Z3491⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4883 u8 8) u107 107),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5982 u68 68) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2645 60),(R Z6808 u68 68),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3729⟩,⟨⟨Z934,(R Z5027 u12 12),Z934,Z934⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6166 u64 64),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u40 Z2852 40),Z7212,(R u40 Z2852 40),(R u40 Z2852 40)⟩,(R (R Z4080 u12 12) u32 32)⟩,⟨⟨(R Z1195 u88 88),Z5549,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,Z6430,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7648 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4492 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z5606 u32 32),Z1307,Z1307⟩,⟨(R u60 Z2250 60),(R Z6474 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3304,Z7688,Z3304,Z3304⟩⟩,⟨⟨(R u14 Z255 14),(R Z4809 u8 8),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1477 29),(R (R Z5763 u48 48) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2518 113),Z6648,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,(R Z7851 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4968 u12 12) u32 32),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1759,(R (R Z6026 u64 64) u68 68),Z1759,Z1759⟩,⟨Z2756,(R (R Z6847 u64 64) u68 68),Z2756,Z2756⟩,Z3821⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z5427,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1968,(R Z6248 u88 88),Z1968,Z1968⟩,⟨Z2942,Z7390,Z2942,Z2942⟩,(R Z4328 u32 32)⟩⟩,⟨⟨⟨Z35,Z4616,Z35,Z35⟩,⟨Z1342,(R Z5645 u48 48),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6510,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7739,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z314 15),(R Z4839 u8 8),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1498 93),(R Z5807 u48 48),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z6682,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3596⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4989 u12 12),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1820,Z6082,Z1820,Z1820⟩,⟨Z2782,(R Z6874 u68 68),Z2782,Z2782⟩,Z3879⟩,⟨⟨Z1114,(R Z5468 u48 48),Z1114,Z1114⟩,⟨(R u40 Z2036 40),Z6364,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2999,Z7532,Z2999,Z2999⟩,Z4375⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4679 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1368,(R Z5685 u103 103),Z1368,Z1368⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6548,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3422,Z7776,Z3422,Z3422⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4862 u8 8) u107 107),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1581 93),(R Z5954 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z6735 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3690⟩,⟨⟨Z883,(R (R Z5008 u12 12) u32 32),Z883,Z883⟩,⟨(R u40 Z1836 40),Z6126,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7017,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z1155,(R Z5527 u48 48),Z1155,Z1155⟩,⟨Z2151,(R Z6400 u64 64),Z2151,Z2151⟩,⟨(R u60 Z3060 60),Z7588,(R u60 Z3060 60),(R u60 Z3060 60)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4742 u8 8) u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1411,(R (R Z5720 u32 32) u48 48),Z1411,Z1411⟩,⟨(R u49 Z2491 49),Z6586,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,Z7828,Z3498,Z3498⟩⟩,⟨⟨Z495,(R (R (R Z4889 u8 8) u48 48) u107 107),Z495,Z495⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5990 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2667 84),(R (R Z6819 u68 68) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3739⟩,⟨⟨(R Z960 u20 20),(R (R Z5032 u12 12) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1886 45),(R Z6186 u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2867,(R Z7264 u64 64),Z2867,Z2867⟩,(R Z4094 u12 12)⟩,⟨⟨(R Z1199 u88 88),(R (R Z5560 u103 103) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2184,Z6438,Z2184,Z2184⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7656 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩,Z4499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4558 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1317,(R Z5617 u103 103),Z1317,Z1317⟩,⟨Z2281,(R Z6482 u88 88),Z2281,Z2281⟩,⟨(R (R Z3311 u124 124) u127 127),Z7716,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z277,(R (R Z4818 u8 8) u103 103),Z277,Z277⟩,⟨(R u93 Z1486 93),Z5770,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3572⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4972 u12 12),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1763,Z6038,Z1763,Z1763⟩,⟨Z2764,(R Z6852 u68 68),Z2764,Z2764⟩,Z3854⟩,⟨⟨(R u93 Z1076 93),Z5439,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u104 104),Z6270,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2959 60),(R Z7501 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4632 u48 48) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1347,(R (R Z5657 u32 32) u107 107),Z1347,Z1347⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3355,Z7750,Z3355,Z3355⟩⟩,⟨⟨Z332,(R (R Z4844 u8 8) u48 48),Z332,Z332⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5819 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2556 113),Z6692,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4994 u12 12) u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u40 Z1824 40),Z6090,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2786,(R Z6879 u68 68),Z2786,Z2786⟩,Z3883⟩,⟨⟨Z1127,Z5474,Z1127,Z1127⟩,⟨(R (R u40 (R Z2054 u8 8) 40) u48 48),Z6376,(R (R u40 (R Z2054 u8 8) 40) u48 48),(R (R u40 (R Z2054 u8 8) 40) u48 48)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7552,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,Z4386⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4702 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1382 u31 31),(R Z5694 u107 107),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2360 109),Z6556,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,Z7782,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4868 u8 8) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1645,(R Z5962 u68 68),Z1645,Z1645⟩,⟨(R u113 Z2605 113),(R Z6759 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩,⟨⟨(R Z906 u20 20),(R (R Z5015 u12 12) u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,Z6142,Z1847,Z1847⟩,⟨(R (R Z2838 u103 103) u127 127),Z7032,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R Z4043 u8 8)⟩,⟨⟨(R Z1170 u31 31),(R (R Z5537 u32 32) u48 48),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2159,Z6410,Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z7625,(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4746 u8 8) u12 12) u48 48),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R Z5728 u32 32) u103 103),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z7833,Z3505,Z3505⟩⟩,⟨⟨Z505,(R (R Z4896 u8 8) u48 48),Z505,Z505⟩,⟨Z1723,(R Z6002 u68 68),Z1723,Z1723⟩,⟨(R u49 Z2682 49),(R (R Z6825 u68 68) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩,⟨⟨(R u84 Z970 84),(R Z5038 u12 12),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1920 u103 103),Z6210,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2888 u88 88),(R Z7286 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R (R Z4100 u12 12) u107 107)⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z5568,(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2188,(R Z6446 u64 64),Z2188,Z2188⟩,⟨Z3195,(R Z7671 u88 88),Z3195,Z3195⟩,(R Z4520 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4583,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1327,(R (R Z5627 u48 48) u103 103),Z1327,Z1327⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z6490 u64 64) u88 88),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3317,Z7728,Z3317,Z3317⟩⟩,⟨⟨Z289,(R (R Z4827 u8 8) u32 32),Z289,Z289⟩,⟨(R u93 Z1490 93),(R Z5777 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),Z6666,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3579⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4977 u12 12),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨Z1788,(R Z6054 u88 88),Z1788,Z1788⟩,⟨Z2773,(R Z6863 u68 68),Z2773,Z2773⟩,Z3866⟩,⟨⟨(R u93 Z1088 93),(R Z5449 u48 48),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1978 40),Z6280,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2979,(R Z7506 u88 88),Z2979,Z2979⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4651 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1354,(R Z5664 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z6526,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3368,Z7757,Z3368,Z3368⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z4851 u8 8) u32 32) u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5828 u48 48) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2576 49),(R Z6700 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3642⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R Z4998 u12 12),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1828,(R Z6098 u64 64),Z1828,Z1828⟩,⟨(R u63 Z2795 63),(R Z6947 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R Z3976 u8 8) u12 12)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5494 u48 48) u107 107),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),Z6384,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7559,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1396,(R (R Z5709 u32 32) u103 103),Z1396,Z1396⟩,⟨Z2473,Z6564,Z2473,Z2473⟩,⟨Z3463,(R Z7790 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z447 65),(R Z4874 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5974 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z6796 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩,⟨⟨(R u84 Z921 84),(R (R Z5021 u12 12) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6154,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2844,Z7165,Z2844,Z2844⟩,(R Z4066 u12 12)⟩,⟨⟨Z1190,(R Z5543 u103 103),Z1190,Z1190⟩,⟨Z2166,Z6422,Z2166,Z2166⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7639 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4470 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4800 u8 8),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1444 84),(R Z5734 u32 32),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2510 113),Z6630,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R Z7839 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z509,(R Z4956 u12 12),Z509,Z509⟩,⟨Z1737,(R Z6010 u68 68),Z1737,Z1737⟩,⟨(R u113 Z2719 113),(R Z6835 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩,⟨⟨(R u84 Z1017 84),(R (R Z5045 u12 12) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1937 40),Z6220,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7334 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R Z4106 u12 12)⟩,⟨⟨Z1278,(R Z5579 u48 48),Z1278,Z1278⟩,⟨Z2204,(R Z6454 u88 88),Z2204,Z2204⟩,⟨Z3207,(R (R Z7677 u64 64) u88 88),Z3207,Z3207⟩,(R (R Z4530 u32 32) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4536 u32 32) u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1293 93),(R (R Z5602 u32 32) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2215 u47 47),(R Z6468 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7684 u64 64) u88 88),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4805 u8 8) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1453 84),(R (R Z5743 u32 32) u48 48),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2515 113),Z6640,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3550,(R Z7847 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4961 u12 12) u48 48),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1754,(R Z6020 u68 68),Z1754,Z1754⟩,⟨Z2749,(R Z6844 u68 68),Z2749,Z2749⟩,Z3813⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5421,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1957,Z6242,Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R Z7341 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4606,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1336,(R (R Z5638 u48 48) u107 107),Z1336,Z1336⟩,⟨(R u109 Z2314 109),Z6500,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7736,Z3333,Z3333⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4832 u8 8) u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1495 93),Z5798,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3591⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4985 u12 12) u107 107),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6074,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2778,(R Z6871 u68 68),Z2778,Z2778⟩,Z3876⟩,⟨⟨Z1107,Z5464,Z1107,Z1107⟩,⟨(R Z2003 u47 47),(R Z6356 u88 88),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2995 u124 124),(R (R Z7511 u64 64) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,(R Z5675 u48 48),Z1359,Z1359⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6542,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3385,Z7763,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4857 u8 8) u32 32),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u93 Z1533 93),(R (R Z5853 u48 48) u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),(R Z6710 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5005 u12 12) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨Z2810,Z7002,Z2810,Z2810⟩,(R (R Z4006 u8 8) u32 32)⟩,⟨⟨Z1148,Z5522,Z1148,Z1148⟩,⟨Z2136,Z6394,Z2136,Z2136⟩,⟨(R u60 Z3054 60),(R Z7574 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4739 u8 8) u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1408,(R Z5715 u32 32),Z1408,Z1408⟩,⟨(R (R Z2486 u80 80) u104 104),Z6580,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3493,Z7820,Z3493,Z3493⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4884 u8 8) u48 48),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5984 u68 68) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2651 u20 20),(R Z6809 u68 68),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3733⟩,⟨⟨Z936,(R (R Z5029 u12 12) u103 103),Z936,Z936⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2853,Z7248,Z2853,Z2853⟩,(R Z4083 u12 12)⟩,⟨⟨(R Z1196 u88 88),(R Z5554 u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,Z6432,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7653 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4494 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1309,Z5608,Z1309,Z1309⟩,⟨(R u60 Z2256 60),(R Z6476 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3305,Z7693,Z3305,Z3305⟩⟩,⟨⟨(R u14 Z267 14),(R Z4811 u8 8),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5764 u103 103),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u113 Z2519 113),(R Z6652 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R Z7852 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z541,(R Z4969 u12 12),Z541,Z541⟩,⟨Z1760,(R (R Z6028 u64 64) u68 68),Z1760,Z1760⟩,⟨Z2757,(R Z6849 u68 68),Z2757,Z2757⟩,Z3823⟩,⟨⟨Z1042,Z5433,Z1042,Z1042⟩,⟨Z1969,Z6254,Z1969,Z1969⟩,⟨Z2946,(R Z7397 u64 64),Z2946,Z2946⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4624 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,Z5648,Z1343,Z1343⟩,⟨(R u109 Z2318 109),Z6512,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R Z7740 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z320 15),(R Z4840 u8 8),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u93 Z1499 93),(R Z5809 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z6684,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4991 u12 12) u32 32),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1821,Z6084,Z1821,Z1821⟩,⟨Z2783,(R Z6875 u68 68),Z2783,Z2783⟩,Z3880⟩,⟨⟨Z1117,Z5469,Z1117,Z1117⟩,⟨(R u40 Z2042 40),Z6366,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7534,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,Z4376⟩⟩,⟨⟨⟨Z88,(R Z4687 u107 107),Z88,Z88⟩,⟨Z1369,(R Z5688 u48 48),Z1369,Z1369⟩,⟨(R u109 Z2356 109),Z6550,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩,⟨⟨Z406,(R (R Z4863 u8 8) u48 48),Z406,Z406⟩,⟨(R u93 Z1590 93),(R Z5956 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z6754 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3691⟩,⟨⟨Z901,(R (R Z5010 u12 12) u32 32),Z901,Z901⟩,⟨(R u40 Z1837 40),Z6130,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2835 u127 127),Z7020,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4028 u8 8) u107 107)⟩,⟨⟨Z1158,Z5528,Z1158,Z1158⟩,⟨Z2152,(R Z6402 u88 88),Z2152,Z2152⟩,⟨(R u60 Z3061 60),Z7593,(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4446 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4743 u8 8) u12 12) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1412,(R Z5721 u32 32),Z1412,Z1412⟩,⟨(R u49 Z2494 49),Z6588,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3500,(R Z7829 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z499,(R (R Z4890 u8 8) u107 107),Z499,Z499⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2670 84),(R (R Z6820 u68 68) u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3756⟩,⟨⟨(R u84 Z967 84),(R (R Z5034 u12 12) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 Z1905 109),Z6194,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2868,Z7278,Z2868,Z2868⟩,(R Z4096 u12 12)⟩,⟨⟨Z1205,(R (R Z5561 u48 48) u103 103),Z1205,Z1205⟩,⟨Z2185,Z6440,Z2185,Z2185⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7658 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4567 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1321,(R Z5620 u48 48),Z1321,Z1321⟩,⟨Z2283,(R Z6484 u88 88),Z2283,Z2283⟩,⟨(R (R Z3312 u124 124) u127 127),Z7720,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z283,(R (R Z4820 u8 8) u107 107),Z283,Z283⟩,⟨(R u93 Z1487 93),Z5772,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3574⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R (R Z4973 u12 12) u107 107),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨Z2768,(R Z6853 u68 68),Z2768,Z2768⟩,Z3858⟩,⟨⟨(R u93 Z1077 93),(R Z5443 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1974 u104 104),Z6272,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2962 60),(R Z7502 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4636 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1348,(R (R Z5658 u32 32) u48 48),Z1348,Z1348⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,Z7752,Z3357,Z3357⟩⟩,⟨⟨(R Z347 u79 79),(R Z4845 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 Z1507 29),(R Z5821 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4995 u12 12),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u40 Z1825 40),Z6092,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2787,(R (R Z6880 u64 64) u68 68),Z2787,Z2787⟩,Z3884⟩,⟨⟨Z1131,Z5479,Z1131,Z1131⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u48 48),Z6378,(R (R u40 (R Z2055 u8 8) 40) u48 48),(R (R u40 (R Z2055 u8 8) 40) u48 48)⟩,⟨(R u60 Z3009 60),Z7553,(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4388⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4703 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1383 u31 31),(R Z5698 u48 48),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2361 109),Z6558,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,Z7784,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z440 65),(R Z4869 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5964 u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z6766 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩,⟨⟨(R Z907 u20 20),(R (R Z5016 u12 12) u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1852,Z6146,Z1852,Z1852⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7083 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4044 u8 8)⟩,⟨⟨(R Z1172 u31 31),(R Z5538 u32 32),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2162,Z6412,Z2162,Z2162⟩,⟨(R u60 Z3068 60),Z7630,(R u60 Z3068 60),(R u60 Z3068 60)⟩,Z4454⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4747 u8 8) u12 12),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1440,(R (R Z5730 u32 32) u103 103),Z1440,Z1440⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z7835,Z3506,Z3506⟩⟩,⟨⟨(R Z506 u78 78),(R Z4899 u8 8),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1734,(R Z6004 u68 68),Z1734,Z1734⟩,⟨(R Z2705 u61 61),(R (R Z6827 u68 68) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3773⟩,⟨⟨(R u84 Z972 84),(R Z5040 u12 12),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7291 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R (R Z4102 u12 12) u48 48)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R Z5572 u48 48) u107 107),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2197,(R Z6448 u64 64),Z2197,Z2197⟩,⟨Z3198,(R Z7673 u88 88),Z3198,Z3198⟩,(R (R Z4523 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4590 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1328,(R Z5628 u103 103),Z1328,Z1328⟩,⟨(R u45 Z2298 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,Z7730,Z3318,Z3318⟩⟩,⟨⟨(R Z294 u78 78),(R Z4828 u8 8),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1491 93),(R Z5779 u48 48),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),Z6668,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3581⟩,⟨⟨Z594,(R (R Z4980 u12 12) u32 32),Z594,Z594⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨Z2774,(R Z6864 u68 68),Z2774,Z2774⟩,Z3868⟩,⟨⟨Z1095,(R Z5454 u32 32),Z1095,Z1095⟩,⟨(R u40 Z1983 40),Z6286,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2989,(R Z7507 u88 88),Z2989,Z2989⟩,(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4652 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1355,(R Z5666 u107 107),Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z6528,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3370,(R Z7758 u64 64),Z3370,Z3370⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4852 u8 8) u32 32),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1527 93),(R (R Z5830 u48 48) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),Z6702,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5000 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1829 40),Z6102,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2796 63),Z6950,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z3990 u8 8)⟩,⟨⟨(R Z1143 u88 88),(R Z5499 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2115 109),Z6386,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7561,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,Z4406⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1400,(R Z5710 u32 32),Z1400,Z1400⟩,⟨(R Z2482 u104 104),(R Z6566 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3465,Z7792,Z3465,Z3465⟩⟩,⟨⟨Z455,(R (R Z4876 u8 8) u103 103),Z455,Z455⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5976 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6797 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3722⟩,⟨⟨(R u84 Z923 84),(R (R Z5023 u12 12) u107 107),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6156,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u40 Z2846 40),Z7168,(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R Z4070 u12 12)⟩,⟨⟨Z1191,(R Z5545 u107 107),Z1191,Z1191⟩,⟨Z2174,Z6424,Z2174,Z2174⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7641 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,Z4476⟩⟩,⟨⟨⟨Z194,(R Z4801 u8 8),Z194,Z194⟩,⟨Z1445,(R Z5736 u32 32),Z1445,Z1445⟩,⟨(R u113 Z2511 113),Z6632,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,Z7840,Z3542,Z3542⟩⟩,⟨⟨(R Z510 u78 78),(R Z4957 u12 12),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1749,(R Z6012 u68 68),Z1749,Z1749⟩,⟨(R u113 Z2720 113),(R Z6839 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3799⟩,⟨⟨(R u84 Z1019 84),(R (R Z5047 u12 12) u48 48),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1940 40),(R Z6230 u64 64),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2893,(R Z7336 u88 88),Z2893,Z2893⟩,(R Z4114 u12 12)⟩,⟨⟨(R u93 Z1281 93),(R Z5593 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z6456 u88 88),Z2209,Z2209⟩,⟨Z3208,(R Z7678 u88 88),Z3208,Z3208⟩,(R (R Z4531 u32 32) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4539 u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1299 93),(R (R Z5603 u32 32) u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R Z6470 u88 88),Z2242,Z2242⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7685 u88 88),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z244,(R Z4806 u8 8),Z244,Z244⟩,⟨(R u84 Z1456 84),(R (R Z5745 u32 32) u48 48),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2516 113),Z6644,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,(R Z7848 u64 64),Z3553,Z3553⟩⟩,⟨⟨Z528,(R Z4962 u12 12),Z528,Z528⟩,⟨Z1755,(R Z6022 u68 68),Z1755,Z1755⟩,⟨Z2750,(R Z6845 u68 68),Z2750,Z2750⟩,Z3816⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5422,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨(R u113 Z2934 113),Z7383,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1337,(R Z5639 u107 107),Z1337,Z1337⟩,⟨(R u109 Z2315 109),Z6506,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7737,Z3335,Z3335⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4833 u8 8) u48 48),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1496 93),(R (R Z5802 u48 48) u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z6678,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4986 u12 12) u48 48),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨Z2780,(R Z6872 u68 68),Z2780,Z2780⟩,Z3877⟩,⟨⟨Z1108,(R Z5465 u103 103),Z1108,Z1108⟩,⟨(R u40 Z2031 40),Z6358,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2996 u124 124),Z7522,(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4675 u48 48) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z5676,Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z6544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,Z7764,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4859 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1535 93),(R (R Z5855 u48 48) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2589 49),(R Z6712 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5006 u12 12) u32 32) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,(R Z6122 u88 88),Z1834,Z1834⟩,⟨Z2817,Z7004,Z2817,Z2817⟩,(R Z4013 u8 8)⟩,⟨⟨Z1149,(R Z5524 u103 103),Z1149,Z1149⟩,⟨Z2145,Z6396,Z2145,Z2145⟩,⟨(R u60 Z3055 60),(R Z7576 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4740 u8 8) u12 12) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1409,(R (R Z5717 u32 32) u103 103),Z1409,Z1409⟩,⟨(R (R Z2487 u80 80) u104 104),Z6582,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3495,Z7821,Z3495,Z3495⟩⟩,⟨⟨Z488,(R Z4885 u8 8),Z488,Z488⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5986 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2661 84),(R Z6811 u68 68),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3735⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5030 u12 12) u103 103) u107 107),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1873 45),Z6182,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u40 Z2856 40),Z7251,(R u40 Z2856 40),(R u40 Z2856 40)⟩,(R (R Z4090 u12 12) u103 103)⟩,⟨⟨(R Z1197 u88 88),Z5555,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,Z6434,Z2182,Z2182⟩,⟨Z3158,(R Z7654 u88 88),Z3158,Z3158⟩,(R Z4495 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4555,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1310,(R Z5612 u48 48),Z1310,Z1310⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6478 u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3306,Z7712,Z3306,Z3306⟩⟩,⟨⟨(R Z270 u8 8),(R Z4816 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1484 93),(R Z5766 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),Z6654,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3569⟩,⟨⟨Z546,(R Z4970 u12 12),Z546,Z546⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨Z2762,(R Z6850 u68 68),Z2762,Z2762⟩,Z3825⟩,⟨⟨(R u29 Z1044 29),Z5434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u104 104),Z6256,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2949 60),(R Z7489 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4627 u103 103) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1344,(R Z5653 u32 32),Z1344,Z1344⟩,⟨(R u109 Z2319 109),Z6514,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,Z7748,Z3352,Z3352⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4841 u8 8) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1500,Z5812,Z1500,Z1500⟩,⟨(R u113 Z2554 113),(R Z6688 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4992 u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨Z2784,(R Z6876 u68 68),Z2784,Z2784⟩,Z3881⟩,⟨⟨Z1119,Z5471,Z1119,Z1119⟩,⟨(R (R u40 (R Z2052 u8 8) 40) u48 48),Z6368,(R (R u40 (R Z2052 u8 8) 40) u48 48),(R (R u40 (R Z2052 u8 8) 40) u48 48)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7535,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4694 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1374,Z5689,Z1374,Z1374⟩,⟨(R u109 Z2357 109),Z6552,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7778,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z408 1),(R Z4864 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5958 u68 68),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2603 113),(R Z6755 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩,⟨⟨(R Z904 u20 20),(R Z5012 u12 12),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1838,Z6132,Z1838,Z1838⟩,⟨(R Z2836 u103 103),Z7029,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4032 u8 8) u48 48)⟩,⟨⟨Z1160,(R Z5533 u32 32),Z1160,Z1160⟩,⟨Z2156,(R Z6404 u88 88),Z2156,Z2156⟩,⟨(R u60 Z3062 60),Z7598,(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R Z4448 u107 107)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4744 u8 8) u12 12),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1413,(R Z5723 u32 32),Z1413,Z1413⟩,⟨(R u49 Z2497 49),Z6590,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3501,Z7830,Z3501,Z3501⟩⟩,⟨⟨Z500,(R (R Z4892 u8 8) u107 107),Z500,Z500⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5994 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2673 84),(R (R Z6822 u68 68) u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3763⟩,⟨⟨(R u84 Z968 84),(R (R Z5036 u12 12) u107 107),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z1906 109),Z6196,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2871,Z7281,Z2871,Z2871⟩,(R (R Z4098 u12 12) u107 107)⟩,⟨⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5562 u103 103),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2186,Z6442,Z2186,Z2186⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7668 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩,(R Z4515 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4568 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1322,Z5621,Z1322,Z1322⟩,⟨Z2286,(R Z6486 u88 88),Z2286,Z2286⟩,⟨(R (R Z3313 u124 124) u127 127),Z7721,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z285,(R (R Z4821 u8 8) u48 48),Z285,Z285⟩,⟨(R u93 Z1488 93),(R (R Z5774 u48 48) u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),Z6662,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩,⟨⟨(R Z562 u107 107),(R (R Z4974 u12 12) u48 48),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨Z2769,(R Z6854 u68 68),Z2769,Z2769⟩,Z3860⟩,⟨⟨(R u93 Z1082 93),Z5444,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z6274,Z1975,Z1975⟩,⟨Z2965,(R Z7503 u88 88),Z2965,Z2965⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4643 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1349,(R Z5659 u32 32),Z1349,Z1349⟩,⟨(R u109 Z2324 109),Z6522,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R Z7753 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4849 u8 8) u32 32),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5823 u48 48) u103 103) u107 107),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2558 113),Z6696,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4996 u12 12) u107 107),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1826,Z6094,Z1826,Z1826⟩,⟨(R u63 Z2789 63),Z6897,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3885⟩,⟨⟨Z1138,(R Z5484 u103 103),Z1138,Z1138⟩,⟨(R (R u40 (R Z2056 u8 8) 40) u48 48),Z6380,(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R u40 (R Z2056 u8 8) 40) u48 48)⟩,⟨(R u63 Z3018 63),Z7555,(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4704 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1394,(R Z5700 u48 48),Z1394,Z1394⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3458,Z7785,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4871 u8 8) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1654 u88 88),(R Z5966 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),(R Z6770 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩,⟨⟨Z908,(R Z5017 u12 12),Z908,Z908⟩,⟨Z1858,Z6148,Z1858,Z1858⟩,⟨Z2840,Z7138,Z2840,Z2840⟩,(R Z4062 u12 12)⟩,⟨⟨(R Z1174 u31 31),(R Z5540 u32 32),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2164,Z6414,Z2164,Z2164⟩,⟨(R u60 Z3072 60),(R Z7631 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩,Z4455⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4749 u8 8) u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1441 84),(R (R Z5732 u32 32) u107 107),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2508 113),(R Z6598 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,(R Z7836 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z507 u78 78),(R Z4953 u12 12),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1735,(R Z6006 u68 68),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R Z6829 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩,⟨⟨Z979,(R (R (R Z5042 u12 12) u48 48) u107 107),Z979,Z979⟩,⟨(R u40 Z1925 40),Z6214,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7308 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨Z1254,(R Z5573 u107 107),Z1254,Z1254⟩,⟨Z2198,(R Z6450 u88 88),Z2198,Z2198⟩,⟨Z3205,(R Z7674 u88 88),Z3205,Z3205⟩,(R (R Z4524 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1329,(R Z5630 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2306 45),Z6494,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,(R Z7732 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z295 u78 78),(R Z4829 u8 8),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1492 93),(R Z5781 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),(R Z6670 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3583⟩,⟨⟨Z595,(R Z4981 u12 12),Z595,Z595⟩,⟨(R (R Z1812 u103 103) u107 107),Z6062,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2775,(R Z6865 u68 68),Z2775,Z2775⟩,Z3873⟩,⟨⟨Z1096,(R (R Z5458 u32 32) u107 107),Z1096,Z1096⟩,⟨(R u40 Z1984 40),Z6350,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2991,(R Z7508 u88 88),Z2991,Z2991⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4656 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,(R Z5667 u48 48),Z1356,Z1356⟩,⟨Z2329,(R Z6532 u64 64),Z2329,Z2329⟩,⟨Z3373,Z7759,Z3373,Z3373⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4853 u8 8) u32 32) u107 107),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1528 93),(R Z5839 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),Z6704,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5002 u12 12) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1830 40),Z6106,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2797,Z6952,Z2797,Z2797⟩,(R Z3994 u8 8)⟩,⟨⟨(R Z1144 u88 88),(R Z5501 u48 48),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2116 109),Z6388,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3049 u107 107) u124 124),Z7562,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4736 u8 8) u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1403,(R (R Z5711 u32 32) u107 107),Z1403,Z1403⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6568 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3488,(R Z7796 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z459,(R (R Z4879 u8 8) u103 103),Z459,Z459⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5978 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6799 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3724⟩,⟨⟨(R u84 Z925 84),(R (R Z5024 u12 12) u48 48),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1868 u68 68),Z6158,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2847,(R Z7172 u64 64),Z2847,Z2847⟩,(R Z4074 u12 12)⟩,⟨⟨Z1193,(R Z5546 u48 48),Z1193,Z1193⟩,⟨Z2175,Z6426,Z2175,Z2175⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7643 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4802 u8 8) u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1447 84),(R (R (R Z5738 u32 32) u48 48) u107 107),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2512 113),Z6634,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,Z7844,Z3545,Z3545⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4958 u12 12) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1751,(R Z6014 u68 68),Z1751,Z1751⟩,⟨Z2731,(R Z6841 u68 68),Z2731,Z2731⟩,Z3800⟩,⟨⟨(R u84 Z1024 84),(R (R Z5049 u12 12) u48 48),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1943,(R Z6232 u64 64),Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R Z7337 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4116 u12 12)⟩,⟨⟨(R u93 Z1286 93),Z5594,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u47 47),(R Z6458 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3209,(R Z7680 u88 88),Z3209,Z3209⟩,(R (R Z4532 u32 32) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4540 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1304,(R Z5604 u32 32),Z1304,Z1304⟩,⟨(R u60 Z2245 60),(R Z6472 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7686 u64 64) u88 88),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z247,(R (R Z4808 u8 8) u48 48),Z247,Z247⟩,⟨(R Z1462 u124 124),Z5757,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2517 113),Z6646,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3563,Z7849,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z531 15),(R Z4964 u12 12),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1756,(R Z6024 u68 68),Z1756,Z1756⟩,⟨Z2754,(R Z6846 u68 68),Z2754,Z2754⟩,Z3818⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5426 u48 48),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1967,(R Z6246 u88 88),Z1967,Z1967⟩,⟨(R u113 Z2939 113),Z7386,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,(R Z5643 u48 48),Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6508,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7738,Z3337,Z3337⟩⟩,⟨⟨Z300,(R Z4836 u8 8),Z300,Z300⟩,⟨(R u93 Z1497 93),(R Z5803 u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩,⟨⟨(R Z615 u68 68),(R Z4987 u12 12),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u40 Z1819 40),Z6080,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2781,(R (R Z6873 u64 64) u68 68),Z2781,Z2781⟩,Z3878⟩,⟨⟨Z1111,Z5466,Z1111,Z1111⟩,⟨(R u40 Z2033 40),Z6362,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2998 u124 124),Z7527,(R Z2998 u124 124),(R Z2998 u124 124)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4676 u48 48) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1362,(R Z5683 u103 103),Z1362,Z1362⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6546,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3417,(R Z7765 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4860 u8 8) u103 103),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1580 93),(R Z5864 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R Z6726 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5007 u12 12) u32 32) u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1835 40),(R Z6124 u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2820,(R Z7008 u64 64),Z2820,Z2820⟩,(R Z4016 u8 8)⟩,⟨⟨Z1154,(R Z5526 u107 107),Z1154,Z1154⟩,⟨Z2150,(R Z6398 u64 64),Z2150,Z2150⟩,⟨(R u60 Z3056 60),Z7584,(R u60 Z3056 60),(R u60 Z3056 60)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4741 u8 8) u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,(R (R Z5719 u32 32) u107 107),Z1410,Z1410⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,Z7825,Z3496,Z3496⟩⟩,⟨⟨Z489,(R Z4887 u8 8),Z489,Z489⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5988 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2664 84),(R Z6814 u68 68),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3737⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5031 u12 12) u48 48) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1879 45),Z6184,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u40 Z2859 40),Z7254,(R u40 Z2859 40),(R u40 Z2859 40)⟩,(R (R Z4092 u12 12) u103 103)⟩,⟨⟨(R Z1198 u88 88),(R Z5559 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2183,Z6436,Z2183,Z2183⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7655 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩,(R Z4496 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4556,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1315,Z5613,Z1315,Z1315⟩,⟨Z2279,(R Z6480 u88 88),Z2279,Z2279⟩,⟨Z3310,Z7715,Z3310,Z3310⟩⟩,⟨⟨Z276,(R Z4817 u8 8),Z276,Z276⟩,⟨(R u93 Z1485 93),(R Z5769 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z6656,Z2522,Z2522⟩,Z3570⟩,⟨⟨(R Z559 u79 79),(R (R Z4971 u12 12) u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1762,Z6034,Z1762,Z1762⟩,⟨Z2763,(R Z6851 u68 68),Z2763,Z2763⟩,Z3830⟩,⟨⟨(R u93 Z1070 93),(R Z5438 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u104 104),Z6258,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2958 60),Z7499,(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4628 u103 103) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1345,(R Z5654 u32 32),Z1345,Z1345⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3353,Z7749,Z3353,Z3353⟩⟩,⟨⟨Z329,(R (R Z4843 u8 8) u107 107),Z329,Z329⟩,⟨(R u29 Z1505 29),(R (R Z5818 u48 48) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z6690,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4993 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u40 Z1823 40),Z6088,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2785,(R (R Z6877 u64 64) u68 68),Z2785,Z2785⟩,Z3882⟩,⟨⟨Z1120,(R Z5473 u103 103),Z1120,Z1120⟩,⟨(R u40 (R Z2053 u8 8) 40),Z6374,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7547,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4696 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1380,(R (R Z5693 u48 48) u107 107),Z1380,Z1380⟩,⟨(R u109 Z2358 109),Z6554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R Z7781 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z420 1),(R Z4866 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1639,(R Z5960 u68 68),Z1639,Z1639⟩,⟨(R u113 Z2604 113),(R Z6758 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩,⟨⟨(R Z905 u20 20),(R (R Z5013 u12 12) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1846,Z6134,Z1846,Z1846⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7030 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4033 u8 8)⟩,⟨⟨Z1167,(R (R Z5534 u32 32) u103 103),Z1167,Z1167⟩,⟨Z2157,Z6408,Z2157,Z2157⟩,⟨(R u60 Z3066 60),Z7618,(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z4745 u8 8) u12 12) u107 107),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u60 Z1417 60),(R (R (R Z5727 u32 32) u48 48) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,(R Z7832 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z501,(R (R Z4894 u8 8) u48 48),Z501,Z501⟩,⟨Z1712,(R Z5996 u68 68),Z1712,Z1712⟩,⟨(R Z2675 u124 124),(R (R Z6823 u68 68) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3765⟩,⟨⟨(R u84 Z969 84),(R (R Z5037 u12 12) u48 48),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z1917 109),Z6198,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2877,Z7285,Z2877,Z2877⟩,(R (R Z4099 u12 12) u107 107)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z5567 u48 48),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2187,Z6444,Z2187,Z2187⟩,⟨(R Z3183 u61 61),(R Z7669 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩,(R Z4516 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4572 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1323,(R Z5625 u103 103),Z1323,Z1323⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z6488 u88 88),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7725,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z286,(R Z4822 u8 8),Z286,Z286⟩,⟨(R u93 Z1489 93),(R Z5775 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),Z6664,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3578⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4975 u12 12),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨Z2772,(R (R Z6855 u64 64) u68 68),Z2772,Z2772⟩,Z3861⟩,⟨⟨(R u93 Z1083 93),Z5445,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u104 104),Z6278,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2978,(R Z7505 u88 88),Z2978,Z2978⟩,(R Z4346 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4644 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,(R Z5661 u32 32),Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z6524,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3366,Z7754,Z3366,Z3366⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4850 u8 8) u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1509 29),(R (R Z5824 u103 103) u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,(R Z6698 u64 64),Z2575,Z2575⟩,Z3641⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z4997 u12 12) u48 48),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1827,Z6096,Z1827,Z1827⟩,⟨(R u63 Z2792 63),Z6899,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3886⟩,⟨⟨Z1140,(R Z5489 u48 48),Z1140,Z1140⟩,⟨Z2083,Z6382,Z2083,Z2083⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7557,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4714,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1395,(R Z5708 u32 32),Z1395,Z1395⟩,⟨Z2467,Z6562,Z2467,Z2467⟩,⟨Z3460,Z7789,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z446 65),(R Z4872 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1655 u80 80),(R Z5968 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩,⟨⟨(R u84 Z920 84),(R Z5019 u12 12),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1865 u104 104),Z6150,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u40 Z2843 40),Z7154,(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R Z4065 u12 12)⟩,⟨⟨Z1187,Z5542,Z1187,Z1187⟩,⟨Z2165,Z6416,Z2165,Z2165⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7632 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4799 u8 8),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1442,(R (R Z5733 u32 32) u48 48),Z1442,Z1442⟩,⟨(R u113 Z2509 113),(R Z6600 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7838,Z3531,Z3531⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4955 u12 12) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1736,(R Z6008 u68 68),Z1736,Z1736⟩,⟨(R u113 Z2713 113),(R Z6830 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3793⟩,⟨⟨Z988,(R (R Z5043 u12 12) u107 107),Z988,Z988⟩,⟨(R u40 Z1936 40),Z6218,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7323,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨(R u29 Z1255 29),(R Z5577 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R Z6452 u88 88),Z2199,Z2199⟩,⟨Z3206,(R Z7676 u88 88),Z3206,Z3206⟩,(R Z4528 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4599 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,(R Z5633 u48 48),Z1330,Z1330⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6496,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3320,Z7734,Z3320,Z3320⟩⟩,⟨⟨Z296,(R (R Z4830 u8 8) u103 103),Z296,Z296⟩,⟨(R u93 Z1493 93),Z5784,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),(R Z6672 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3585⟩,⟨⟨Z601,(R Z4982 u12 12),Z601,Z601⟩,⟨(R (R Z1813 u103 103) u107 107),Z6066,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2776,(R (R Z6868 u64 64) u68 68),Z2776,Z2776⟩,Z3874⟩,⟨⟨Z1105,(R (R Z5459 u32 32) u48 48),Z1105,Z1105⟩,⟨(R u40 Z1987 40),Z6352,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R Z2993 u124 124),(R Z7509 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4659,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,Z5668,Z1357,Z1357⟩,⟨(R u45 Z2334 45),Z6534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,Z7761,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z4854 u8 8) u32 32) u48 48),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1530 93),(R Z5843 u48 48),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2579 49),(R Z6706 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5003 u12 12) u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1831 40),Z6114,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2805 63),(R Z6973 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4000 u8 8)⟩,⟨⟨(R Z1145 u88 88),(R Z5516 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),Z6390,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7563 u64 64),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4737 u8 8) u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1406,(R (R Z5712 u32 32) u48 48),Z1406,Z1406⟩,⟨(R Z2484 u80 80),Z6574,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3489,Z7818,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4881 u8 8) u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5980 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6802 u68 68),Z2628,Z2628⟩,Z3725⟩,⟨⟨Z926,(R Z5025 u12 12),Z926,Z926⟩,⟨(R (R Z1869 u68 68) u104 104),Z6162,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u40 Z2850 40),(R Z7203 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨Z1194,Z5547,Z1194,Z1194⟩,⟨Z2176,Z6428,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7645 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4490 u107 107)⟩⟩,⟨⟨⟨(R Z218 u13 13),(R Z4803 u8 8),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u84 Z1450 84),(R (R Z5739 u32 32) u107 107),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2513 113),Z6636,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R Z7845 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z512,(R Z4959 u12 12),Z512,Z512⟩,⟨Z1752,(R Z6016 u68 68),Z1752,Z1752⟩,⟨Z2734,(R Z6842 u68 68),Z2734,Z2734⟩,Z3803⟩,⟨⟨(R u84 Z1030 84),(R Z5052 u12 12),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1949,Z6238,Z1949,Z1949⟩,⟨(R u113 Z2921 113),(R Z7338 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4314⟩,⟨⟨(R u93 Z1287 93),(R Z5598 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u47 47),(R Z6460 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7681 u64 64) u88 88),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,(R (R Z4534 u32 32) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29955 ok29955)
