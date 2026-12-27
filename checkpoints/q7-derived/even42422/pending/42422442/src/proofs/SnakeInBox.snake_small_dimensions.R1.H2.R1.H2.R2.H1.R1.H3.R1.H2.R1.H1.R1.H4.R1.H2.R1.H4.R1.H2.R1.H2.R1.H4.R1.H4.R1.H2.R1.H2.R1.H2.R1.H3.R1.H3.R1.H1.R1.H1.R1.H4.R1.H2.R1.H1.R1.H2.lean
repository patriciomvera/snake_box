import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 139648580960286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 16846340214) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958123) (lf 17181212708) (lf 1958123) (lf 1958123))) (node (node (lf 83572078723204) (lf 954858784151683107) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318524477583) (lf 7896107279136445759534) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 1130512371275055172) (lf 16309199059) (lf 16309199059)) (node (lf 1684415537856004182) (lf 8560036937906308562980) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 1130480481410842632) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 6789140484234552836104) (lf 1827027) (lf 1827027)) (node (lf 3375377) (lf 8560226100085774745656) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 6420241642551826022428) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 1071941932995690510) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 792710506137124876) (lf 7852597349) (lf 7852597349)) (lf 3178841))) (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 7084333445201925619756) (lf 7046733833) (lf 7046733833)) (node (lf 1044949476249747592) (lf 140748495478820) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17248936169) (lf 129754184122416) (lf 17248936169) (lf 17248936169))) (node (node (lf 237581) (lf 1144021519816441908) (lf 237581) (lf 237581)) (node (lf 4362477615) (lf 7822284277342989189172) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 138001997561926) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985273) (lf 7305703377987562766374) (lf 17248985273) (lf 17248985273))) (node (node (lf 86321931657349) (lf 94568200896536) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 7674638242969750470664) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1044920335634071572) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 878307491057238046) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 139649520484396) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027415695) (lf 1130533259983028262) (lf 14027415695) (lf 14027415695)) (node (lf 1153052362330144976) (lf 127556503011396) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 3154370575) (lf 900825483422752832) (lf 3154370575) (lf 3154370575)) (node (lf 1089970077883973778) (lf 123158187999296) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 8707800042780114944038) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1130484879725854732) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 882780299661443080) (lf 53332690018385) (lf 53332690018385)) (lf 3195187)) (node (node (lf 10551960982613777399822) (lf 9371846795140289593372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276495052932) (lf 1130537656955863062) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 90169885884436) (lf 16040911015) (lf 16040911015)) (lf 3162487))) (node (node (node (lf 10134560903) (lf 864785690951942188) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7379508373079091216430) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 1130533260654116912) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852679253) (lf 15570108504) (lf 7852679253) (lf 7852679253))) (node (node (lf 5435924489) (lf 1144024264971190339) (lf 5435924489) (lf 5435924489)) (node (lf 103916265447573) (lf 7896161332227578953792) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 6493920521460625080328) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105569) (lf 7674728336952530599984) (lf 2105569) (lf 2105569))) (node (node (lf 963857191877664914) (lf 7822320290746845429784) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523358271) (lf 1062934733606715404) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 7674485122781442850828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205)) (node (node (lf 1351717) (lf 7379481342685233922078) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 13288824902) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 96767089967126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 954846689523949592) (lf 548871) (lf 548871)) (node (lf 7046750245) (lf 8265006123018195828766) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614661) (lf 747687708499165220) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 11140792358) (lf 16040911023) (lf 16040911023))) (node (node (lf 109961364447366) (lf 1144021519413788718) (lf 109961364447366) (lf 109961364447366)) (node (lf 105015105872015) (lf 8265096203806836424750) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 138001863344196) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 7305703376888051138596) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 9371648634557661675544) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532881048) (lf 698140414741495816) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 1153011673687425032) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 7674737355146901635140) (lf 3522833) (lf 3522833))) (node (node (lf 828746454143238280) (lf 7379472334386467536924) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 1130485979774369812) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 1153030365653811212) (lf 7315693637) (lf 7315693637)) (lf 3391835))) (node (node (node (lf 1335443) (lf 963877533110681628) (lf 1335443) (lf 1335443)) (node (lf 7046897673) (lf 9371729710346070769708) (lf 7046897673) (lf 7046897673)) (node (lf 1663115) (lf 1130504672680280102) (lf 1663115) (lf 1663115)) (node (lf 17248936113) (lf 17181311024) (lf 17248936113) (lf 17248936113))) (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (node (lf 401453) (lf 7822320306140008218676) (lf 401453) (lf 401453)) (node (lf 134704470204565) (lf 1130534361642156102) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913526968) (lf 1153018272770555942) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117108257235077) (lf 8264916047727113371672) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 85221278679048) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 8781442887394336833544) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 140750776631366) (lf 3440927) (lf 3440927))) (node (node (lf 1279055281468424204) (lf 109961632350236) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5704851525) (lf 1130537656821645332) (lf 5704851525) (lf 5704851525)) (node (lf 7986815079) (lf 130851414065166) (lf 7986815079) (lf 7986815079)) (lf 3342691))) (node (node (node (lf 13221601413) (lf 963857187447791646) (lf 13221601413) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 8265006130714777223212) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040845521) (lf 828759098861748272) (lf 16040845521) (lf 16040845521)) (node (lf 1153052362061512880) (lf 114362497499206) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 96217938911367) (lf 954870336271843392) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 123158724870216) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 76974940848136) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884026638398) (lf 8707908129171172032550) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256777031044749778962) (lf 9371756720948718764056) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 499757) (lf 747682759690207244) (lf 499757) (lf 499757)) (node (lf 193520556769360) (lf 891787498916200456) (lf 193520556769360) (lf 193520556769360)) (lf 3391803)) (node (node (lf 999903581552459926) (lf 9371954881531346681884) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 11007123492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 108861583835156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277175))) (node (node (node (lf 11208351879) (lf 963864884029186092) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 105564793733166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 882806692436803640) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 134155988795496) (lf 7852433461) (lf 7852433461))) (node (node (lf 1225023080049508360) (lf 963886881576763476) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702322458773) (lf 9371909865326282195008) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972287513) (lf 91268592222216) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 8560181059691454447664) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 9371900836136794882072) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 140747891376140) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 91268860657676) (lf 1876163) (lf 1876163)) (lf 3211591)) (node (node (lf 125906229502117) (lf 9371729702649489375262) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 16846028880) (lf 57729796874311) (lf 57729796874311)) (node (lf 893029) (lf 792716003695263766) (lf 893029) (lf 893029)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 1143997876692082712) (lf 1106053) (lf 1106053)) (node (lf 3825524745) (lf 9371846796239801221150) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 1130504672546062372) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 135251071254566) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624254603) (lf 878307492533633076) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 1130533261996294212) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144050111280365782) (lf 8560118002699601379364) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 83418980732527781374738436) (lf 86871619387416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516139) (lf 738675560167014408) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 7674593206973476683784) (lf 1663131) (lf 1663131)) (node (lf 3293461) (lf 936856480538820676) (lf 3293461) (lf 3293461))) (node (node (lf 101165338640520) (lf 9371720694350722990108) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151792) (lf 1130493676355878932) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 1153051256375050252) (lf 16443580645) (lf 16443580645)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 878296495940796446) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 7896017206044386557996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529741) (lf 1130512369261789222) (lf 7315529741) (lf 7315529741)) (node (lf 15906709681) (lf 129754720993336) (lf 15906709681) (lf 15906709681))) (node (node (lf 94568470126730) (lf 14362894422) (lf 94568470126730) (lf 94568470126730)) (node (lf 11879702701) (lf 8265096207105371308084) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1062963871671484496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753864818872) (lf 8781478932684030279718) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 117110136348821) (lf 7084333434206809341976) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 1130533257969762312) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 7231952413996934955016) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 1107999865461997648) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 139648446742556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377215173) (lf 1130494776001740822) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 7674638246268285353998) (lf 7449927751) (lf 7449927751)) (lf 3162479))) (node (node (node (lf 1105927) (lf 1144001175226966046) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 9371846803936382615596) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624729743) (lf 891809493645049904) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206178758790) (lf 1144019869408149568) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 6789032397843495747592) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099197104318) (lf 828759094365454384) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 828747552983023628) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 8560226073697495678984) (lf 140752589668572) (lf 140752589668572)) (lf 3375425)) (node (node (lf 303139) (lf 7084324430306089467934) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 11812429872) (lf 13490512007) (lf 13490512007)) (node (lf 1908967) (lf 134150351650836) (lf 1908967) (lf 1908967)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 878300895061114926) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 1044936279022436408) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 17181802604) (lf 16443547861) (lf 16443547861))) (node (node (lf 1225023082331209736) (lf 1008923970718318627) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9002839869819446395028) (lf 9371900862525073948744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 108860778528776) (lf 778315) (lf 778315)) (node (lf 3285391) (lf 1044931877553242160) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846103) (lf 6641539521041959993372) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325167) (lf 738675560569667598) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 9395961868) (lf 1892515) (lf 1892515)) (lf 3375437)) (node (node (lf 1026915284114751620) (lf 7896017198347805163550) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 15570526312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 101166076067876) (lf 15906676909) (lf 15906676909)) (lf 774702703288090648)))) (node (node (node (node (lf 1597573) (lf 878300893853155356) (lf 1597573) (lf 1597573)) (node (lf 3288637449) (lf 8265105202209998159902) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035209) (lf 1044925283906158628) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718383) (lf 108863462883376) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 963869282075697204) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1130538759554515012) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249001705) (lf 1044925280483475492) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108257235091) (lf 8264852997332330070040) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 792718755695558664) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1153012773199069192) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 1044942872669519940) (lf 3375389) (lf 3375389))) (node (node (lf 1286299) (lf 7895990175650529263644) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 1130500273425743892) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 1495254455284219916) (lf 137999850078246) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 17248886993) (lf 17181376568) (lf 17248886993) (lf 17248886993))) (node (node (lf 2080497675) (lf 15033983072) (lf 2080497675) (lf 2080497675)) (node (lf 1466419) (lf 9371954894725486215220) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 1130537662458789992) (lf 65426915254343) (lf 65426915254343)) (node (lf 25502318700) (lf 1153029267886997542) (lf 25502318700) (lf 25502318700))) (node (node (lf 7822230220957885309074) (lf 8264925054926368129048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 140747891343368) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 8560117987306438590472) (lf 2089183) (lf 2089183)) (lf 3391789)) (node (node (lf 8117414155484147122316) (lf 8265006121918684200988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 85222218203158) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 828740402667782158) (lf 16577798375) (lf 16577798375)) (lf 3309935))) (node (node (node (lf 2617434119) (lf 810742501865848876) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511141) (lf 9371909854331165917228) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845455) (lf 138000521166896) (lf 16040845455) (lf 16040845455)) (node (lf 16577880243) (lf 130855843250256) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457225) (lf 954873085252239432) (lf 3288457225) (lf 3288457225)) (node (lf 101716973740181) (lf 7822320312737077985344) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 6493893499862860808200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067201) (lf 9002839867066505691184) (lf 17249067201) (lf 17249067201))) (node (node (lf 118208171532435) (lf 7822284261949826400280) (lf 118208171532435) (lf 118208171532435)) (node (lf 864795044384964764) (lf 936833944040112140) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 827459) (lf 140746615881736) (lf 827459) (lf 827459)) (lf 3506497)) (node (node (lf 1351843) (lf 8264916051025648255006) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 13153894427) (lf 15503777927) (lf 15503777927)) (node (lf 1908937) (lf 792714904183635988) (lf 1908937) (lf 1908937)) (lf 3441021))) (node (node (node (lf 4899151881) (lf 864786796906020910) (lf 4899151881) (lf 4899151881)) (node (lf 91276186993368266130636814) (lf 7896071250339426730030) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 1130537659237564472) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 17181884534) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 5829873772398985314328) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 9371909876321398472788) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 135249057988616) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 7305793459875714990136) (lf 3416479) (lf 3416479))) (node (node (lf 48932092846089) (lf 7822131141761518780444) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568176) (lf 1130511268139532302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 6493992581253686394892) (lf 1990851) (lf 1990851)) (lf 3539277)) (node (node (lf 95668720124038) (lf 109961766567966) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745221) (lf 15973179502) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291503) (lf 127554355527716) (lf 69826438291503) (lf 69826438291503)) (lf 10201096216))))) (node (node (node (node (node (lf 286725) (lf 900803493189935128) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 7379562407478526738462) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 2097179) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 96768163708966) (lf 16040943791) (lf 16040943791))) (node (node (lf 900803497552822404) (lf 1008901980485435427) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 8265042160611307880494) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 936856485035114564) (lf 14295916691) (lf 14295916691)) (node (lf 1684411689229664342) (lf 9002758795676143108132) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1220629) (lf 7379400274593406222360) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 698136016694919176) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 738665111585325064) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 1153035866164822072) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462613) (lf 6641602571436743295004) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187618913452080) (lf 1130534357884059662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 7674674273965792755724) (lf 7047258181) (lf 7047258181)) (lf 3211609))) (node (node (node (lf 1204363) (lf 900827138327379996) (lf 1204363) (lf 1204363)) (node (lf 3825606665) (lf 7822203208151649861676) (lf 3825606665) (lf 3825606665)) (node (lf 1044949476249731208) (lf 792724804284579878) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040927441) (lf 130853695766576) (lf 16040927441) (lf 16040927441))) (node (node (lf 368653) (lf 12885426211) (lf 368653) (lf 368653)) (node (lf 401455) (lf 7896071253637961613364) (lf 401455) (lf 401455)) (node (lf 117112149942421) (lf 1044943975603830854) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443580601) (lf 792724799788285990) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516339658901) (lf 7084324427007554584600) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 792708307113869320) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 8707800060372300988486) (lf 3522845) (lf 3522845))) (node (node (lf 10478020865789331144716) (lf 8264952078723155656732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1130531059751780372) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 9530179598) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3228003))) (node (node (node (lf 13221568645) (lf 900806791725080606) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 7379562415175108132908) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966988999) (lf 1071947981182058534) (lf 14966988999) (lf 14966988999)) (node (lf 1153052362330144944) (lf 134153572876356) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 96217938911371) (lf 900827140743299136) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130537662861443182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 1153035864956862502) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47830433718291) (lf 7822230218754297856024) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094074909) (lf 10403020812) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 8560172030501967134728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277107)) (node (node (lf 105014031999119) (lf 9371900838335818137628) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1107970730551590934) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 96766955749396) (lf 16577781959) (lf 16577781959)) (lf 3211639))) (node (node (node (lf 11208302727) (lf 900814488306475052) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 7822230230848925761582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978771065127054) (lf 1130537658700693552) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7852679221) (lf 15838576728) (lf 7852679221) (lf 7852679221))) (node (node (lf 5436219405) (lf 1144024269602144328) (lf 5436219405) (lf 5436219405)) (node (lf 101716973625493) (lf 8265096213702441074752) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 82472499068936) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105537) (lf 882802289893998640) (lf 2105537) (lf 2105537))) (node (node (lf 963853893275631750) (lf 7896107267041817853976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228243487) (lf 1130533258238197772) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 3557138469) (lf 7822203200455068467230) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 16845946950) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 101165136543766) (lf 1941613) (lf 1941613)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 954870333587488792) (lf 286739) (lf 286739)) (node (lf 3825606695) (lf 9371810767442782191646) (lf 3825606695) (lf 3825606695)) (node (lf 128106595147973) (lf 792723704772952100) (lf 128106595147973) (lf 128106595147973)) (node (lf 2089199) (lf 127554489745446) (lf 2089199) (lf 2089199))) (node (node (lf 109961364447364) (lf 12080930868) (lf 109961364447364) (lf 109961364447364)) (node (lf 131403384938639) (lf 9371900848231422787630) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1044942876092203076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 8560081973902582349860) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 6346391613663047041048) (lf 46732801155093) (lf 46732801155093)) (node (lf 516157) (lf 1130485978969063432) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 6494001586253917896712) (lf 2056403) (lf 2056403)) (node (lf 3178773) (lf 891820484265033796) (lf 3178773) (lf 3178773))) (node (node (lf 84122707067016) (lf 7822194192156302082076) (lf 84122707067016) (lf 84122707067016)) (node (lf 869299194305118384) (lf 9932333076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 8707800028486463782924) (lf 7852564549) (lf 7852564549)) (lf 3490139))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 10920724719606016802824) (lf 7084360466799689891884) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7315480589) (lf 882796796832153638) (lf 7315480589) (lf 7315480589)) (node (lf 16040730801) (lf 114361557975096) (lf 16040730801) (lf 16040730801))) (node (node (lf 774704907278172292) (lf 14227767363) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 8265042163909842763828) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364932) (lf 140754334302278) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999134904) (lf 7231952430489609371686) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117110136316053) (lf 9371720692151699734552) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 137997836812296) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 9002803816279254106120) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 1153049061244076102) (lf 3473695) (lf 3473695))) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 6778691653) (lf 1107970730417373204) (lf 6778691653) (lf 6778691653)) (node (lf 7047274567) (lf 135249460641806) (lf 7047274567) (lf 7047274567)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 963877533244899358) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 9371810775139363586092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966988943) (lf 1130504673351368752) (lf 14966988943) (lf 14966988943)) (node (lf 1153051262549885104) (lf 13288276038) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10671480967) (lf 963875879145439267) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 6051162634893771505672) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106334) (lf 1153049059096592422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777027746147745798) (lf 105563317338136) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499741) (lf 1130494775330652172) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 8560181037701221892104) (lf 141302345490641) (lf 141302345490641)) (lf 3473723)) (node (node (lf 999903581552459918) (lf 6420241643651337650206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504384708614) (lf 16845668388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 114359142055956) (lf 1908841) (lf 1908841)) (lf 3342711))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 109962840309806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663625) (lf 1130511270958104632) (lf 663625) (lf 663625)) (node (lf 13724904574675183108148) (lf 135255500439656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389090457404407816) (lf 1008922877850550356) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 6936804533563976614036) (lf 9371954901322555981888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287234073) (lf 96766150443016) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 1153030368069730352) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 9371909843336049639448) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 698139315632504846) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 96766418878476) (lf 1876131) (lf 1876131)) (lf 3260743)) (node (node (lf 125905692565637) (lf 7084360459103108497438) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 720923) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 936831191771381782) (lf 7315693613) (lf 7315693613)) (lf 1335363)))) (node (node (node (node (lf 1138821) (lf 1144021517937393688) (lf 1138821) (lf 1138821)) (node (lf 7046897703) (lf 7896161313535881281566) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035269) (lf 882795697320525860) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943791) (lf 17181229094) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 900818886352986164) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 105565196386356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610133) (lf 1130534361507938372) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001717) (lf 1153022670682914852) (lf 17249001717) (lf 17249001717))) (node (node (lf 83418980840614172431630340) (lf 7084261376612771282968) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417835) (lf 1130493675550572552) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 747672310840082440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326231) (lf 8560226106682844512324) (lf 3326231) (lf 3326231))) (node (node (lf 101165338624136) (lf 95667980976156) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231119024) (lf 747682760227078164) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241477) (lf 81373390077966) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 810734798842003486) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 8264952087519248678956) (lf 11745468587) (lf 11745468587)) (node (lf 7315431437) (lf 936839987327189019) (lf 7315431437) (lf 7315431437)) (node (lf 17248919761) (lf 130854232637496) (lf 17248919761) (lf 17248919761))) (node (node (lf 774704907278172292) (lf 15033172003) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460911) (lf 9371900851529957670964) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 127553751547992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 9002839861568947552294) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283269) (lf 7379481339386699038744) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 1130537656016338952) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 7305739390291907379208) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 140751447720016) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 7379562406379015110684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853765) (lf 1130500273559961622) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 792711605648752654) (lf 7986798663) (lf 7986798663)) (lf 3211631))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292621) (lf 8265096202707324796972) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040681615) (lf 1130512369932877872) (lf 16040681615) (lf 16040681615)) (node (lf 16443662547) (lf 17181491270) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739465) (lf 1144019866924638272) (lf 1006739465) (lf 1006739465)) (node (lf 93089501971846011145191444) (lf 123159664394326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 7674476113383164837896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9408965512754617893054) (lf 8560118009296671146032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421443301511) (lf 123155503644696) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685058221) (lf 1130504670935449612) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 8707800026287440527368) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193)) (node (node (lf 319523) (lf 7379472335485979164702) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 16845766704) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 135249863294996) (lf 15638257865) (lf 15638257865)) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 11677319203) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 139649654702126) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712329) (lf 1130531062167699512) (lf 1712329) (lf 1712329)) (node (lf 16443547829) (lf 135255903092846) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 1008923970718318659) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 9371909869724328706120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 140749300236336) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 86871887822876) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 747682759824424974) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 1026919682161262724) (lf 8264952079822667284510) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 16846225512) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833233580) (lf 107763145932836) (lf 130307833233580) (lf 130307833233580)) (lf 878300893584719896)))) (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (node (lf 7046832165) (lf 9371909846634584522782) (lf 7046832165) (lf 7046832165)) (node (lf 1044949476249747652) (lf 1062939682415673380) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960233) (lf 114361021104176) (lf 16040960233) (lf 16040960233))) (node (node (lf 106507) (lf 963877534721294388) (lf 106507) (lf 106507)) (node (lf 3288719405) (lf 123157382692916) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 140754334285892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249001657) (lf 140748494929956) (lf 17249001657) (lf 17249001657))) (node (node (lf 99516339626131) (lf 9371657641756916432920) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 1130500272620437512) (lf 1548459) (lf 1548459)) (node (lf 123160135106716) (lf 6789194527430081380360) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391773) (lf 140750642413636) (lf 3391773) (lf 3391773))) (node (node (lf 1302683) (lf 8264925057125391384604) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 1130504671472320532) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 96766553096206) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 116559775957036) (lf 15772016811) (lf 15772016811)) (node (lf 1495254454881517580) (lf 1044926383417786406) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17248886961) (lf 108864805060676) (lf 17248886961) (lf 17248886961))) (node (node (lf 3154239499) (lf 17046986878) (lf 3154239499) (lf 3154239499)) (node (lf 11289920812058490978322) (lf 109964048269376) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48934106488855) (lf 1108013062084804712) (lf 48934106488855) (lf 48934106488855)) (node (lf 25502318652) (lf 1153030367398641702) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230218758660702340) (lf 9371729699350954491928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 140754333794312) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1153022668803866632) (lf 1826975) (lf 1826975)) (lf 3457325)) (node (node (lf 1302559) (lf 9371810766343270563868) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 1044920335768289302) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 8560117990604973473806) (lf 15638257863) (lf 15638257863)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 810742495423397932) (lf 4764917767) (lf 4764917767)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159878) (lf 1044931880975925296) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16309182643) (lf 134154378182736) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435940873) (lf 963880277192015939) (lf 5435940873) (lf 5435940873)) (node (lf 99517816152213) (lf 7896107289032050409536) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 7674485120582419595272) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 9076626843361478115376) (lf 17249067233) (lf 17249067233))) (node (node (lf 118208171532423) (lf 7896071238244798824472) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 85221547114508) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1153049057083326472) (lf 942183) (lf 942183)) (lf 3522881)) (node (node (lf 1368227) (lf 9371720695450234617886) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 13154607172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1153018271562596372) (lf 7449976939) (lf 7449976939)) (lf 3473789))) (node (node (node (lf 598025) (lf 878307492130979886) (lf 598025) (lf 598025)) (node (lf 97318524510375) (lf 8265006131814288850990) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 1130538758749208632) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260759) (lf 6494001601647080685604) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161191059) (lf 6346382606463792283672) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 9371954912317672259668) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 17180983304) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251))) (node (node (lf 10330573011789929414664) (lf 7895918118056491204636) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11806208975238779568176) (lf 85221681332238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 6494001588452941152268) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 126455515504802) (lf 116558836432926) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 16846274670) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648386740300103782) (lf 129753378816036) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 13087473688))))) (node (node (node (node (node (lf 548869) (lf 900803493190197272) (lf 548869) (lf 548869)) (node (lf 3825524773) (lf 7822284265248361283614) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 2097307) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 101166210285606) (lf 17114718439) (lf 17114718439))) (node (node (lf 109960357789828) (lf 1008901984982138926) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015240155279) (lf 9371846805035894243374) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 1130517868833275972) (lf 16309215443) (lf 16309215443)) (node (lf 1684415537855905878) (lf 1153012775078117412) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 46730922074131) (lf 7822122132363240767512) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622745) (lf 698139315229851656) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 8560027915313891016712) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 1044936275599753272) (lf 3457297) (lf 3457297))) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 1098963530759962638) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 828739303156154380) (lf 7047258149) (lf 7047258149)) (lf 3277145))) (node (node (node (lf 1335435) (lf 954848888546943004) (lf 1335435) (lf 1335435)) (node (lf 7046897713) (lf 7895990184446622285868) (lf 7046897713) (lf 7046897713)) (node (lf 1663051) (lf 1130500274633703462) (lf 1663051) (lf 1663051)) (node (lf 16040927409) (lf 134152230699056) (lf 16040927409) (lf 16040927409))) (node (node (lf 3020136461) (lf 12886237248) (lf 3020136461) (lf 3020136461)) (node (lf 4362477615) (lf 8265006135112823734324) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 1130531063107223622) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248886969) (lf 8560081975002093977638) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525703317) (lf 7379472332187444281368) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 1130512367248523272) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 8560081958509419560968) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 1153035867104346182) (lf 3359007) (lf 3359007))) (node (node (lf 1279038238836817932) (lf 9371756723147742019612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1728707) (lf 1130533258775068692) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455)) (lf 3260771))) (node (node (node (lf 10000375941) (lf 954849988058832926) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 7822284272944942678060) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730823) (lf 1130537658029604902) (lf 16040730823) (lf 16040730823)) (node (lf 1071986469257216176) (lf 135253084520516) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10671480971) (lf 954868679756480547) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 116561655005256) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 140754334679156) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884563640382) (lf 1044926379995103270) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47830836387863) (lf 7896017195049270280216) (lf 47830836387863) (lf 47830836387863)) (node (lf 499765) (lf 738675560435449868) (lf 499765) (lf 499765)) (node (lf 193520556818520) (lf 1153029265873731592) (lf 193520556818520) (lf 193520556818520)) (lf 3424565)) (node (node (lf 855771350710796430) (lf 8265105201110486532124) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504451858498) (lf 1130538756467507222) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 101165002326036) (lf 16577781927) (lf 16577781927)) (lf 3228023))) (node (node (node (lf 13355786375) (lf 900827139401121836) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 8264952088618760306734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770662473870) (lf 140749300785200) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852564565) (lf 16509747288) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436219401) (lf 963886874261880867) (lf 5436219401) (lf 5436219401)) (node (lf 134702591025317) (lf 9371900858127027437632) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 6493929528659879837704) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 1153029268558086192) (lf 17248821441) (lf 17248821441))) (node (node (lf 963857191877664902) (lf 8265042148516679974936) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341871) (lf 1098963530625744908) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 82472767504396) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 7895990176750040891422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 13959299099) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 114359276273686) (lf 893035) (lf 893035)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 963853888912646168) (lf 548883) (lf 548883)) (node (lf 3288653833) (lf 7822320294045380313118) (lf 3288653833) (lf 3288653833)) (node (lf 110514274869385) (lf 1130500274499485732) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 130853024677926) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 13087703092) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 8265105211006091182126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 1130531062973005892) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 9002803831672416895012) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 6420178589958019465240) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 10402988040) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 6789149491433807593480) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157))) (node (node (lf 101165338640532) (lf 7895981168451274506268) (lf 101165338640532) (lf 101165338640532)) (node (lf 9445602264933595545776) (lf 10403086356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778560549) (lf 1153035863212032012) (lf 6778560549) (lf 6778560549)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 1144021518205829148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786848202760) (lf 7379508371979579588652) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 7315529797) (lf 1130511269750145062) (lf 7315529797) (lf 7315529797)) (node (lf 17248919785) (lf 12348751928) (lf 17248919785) (lf 17248919785))) (node (node (lf 85771370446980) (lf 14228676692) (lf 85771370446980) (lf 85771370446980)) (node (lf 532529) (lf 9371846808334429126708) (lf 532529) (lf 532529)) (node (lf 990909030104334484) (lf 138002668650576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135256306679992) (lf 828753596807315494) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99516339626117) (lf 6641611576436974796824) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1044920334828765192) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 9076590792574226530312) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 1153051260267364422) (lf 3490079) (lf 3490079))) (node (node (lf 121506572181645) (lf 117658213859356) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704818693) (lf 140754333892628) (lf 5704818693) (lf 5704818693)) (node (lf 7047274535) (lf 17181032462) (lf 7047274535) (lf 7047274535)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 1008895937332641822) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 7896107278036934131756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730767) (lf 882802294390292528) (lf 16040730767) (lf 16040730767)) (node (lf 7986913395) (lf 127556637229126) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 963875879145463872) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 6124949611188743929864) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106302) (lf 7231952435987167510576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777031044749778950) (lf 109961363914776) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953559221) (lf 792718755963994124) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 1153030365385375752) (lf 141302345474257) (lf 141302345474257)) (lf 3522875)) (node (node (lf 8191210140077751713934) (lf 6641602572536254922782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430052551) (lf 11141341222) (lf 14430052551) (lf 14430052551)) (node (lf 7047258185) (lf 9932832788) (lf 7047258185) (lf 7047258185)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1144008871808360492) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 116559910174766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794705) (lf 1130512370469748792) (lf 794705) (lf 794705)) (node (lf 16443662549) (lf 17181769832) (lf 16443662549) (lf 16443662549))) (node (node (lf 1225023082331226124) (lf 1144030862041055299) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9002857885867424759972) (lf 7896161336625625464904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 101164197019656) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195139) (lf 936845485422542896) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 6346391615862070296604) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114341567) (lf 1130485979371716622) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 101164465455116) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 810742502000967812) (lf 7379508364282998194206) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745223) (lf 1269848) (lf 57730333745223) (lf 57730333745223)) (node (lf 892973) (lf 91270471270436) (lf 892973) (lf 892973)) (lf 711652308504789016)))) (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 8265096195010743402526) (lf 7046750217) (lf 7046750217)) (node (lf 114912455598217) (lf 891802896575283236) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 101166881374256) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 900827139937992756) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 109963242962996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 1130537660042870852) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896681) (lf 1153029267752779812) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657363) (lf 7822131139562495524888) (lf 86321931657363) (lf 86321931657363)) (node (lf 11584834534455200006170) (lf 747682759421771784) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 8707800059272789360708) (lf 3408153) (lf 3408153))) (node (node (lf 237595) (lf 7084333436405832597532) (lf 237595) (lf 237595)) (node (lf 1153027620096901296) (lf 1130494775867523092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241445) (lf 82472901722126) (lf 15638241445) (lf 15638241445)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 878300893987373086) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 1495254455284219972) (lf 936839992360697894) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 17248919729) (lf 134152767569976) (lf 17248919729) (lf 17248919729))) (node (node (lf 94568470126724) (lf 15033720928) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953460909) (lf 8265105214304626065460) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653250196) (lf 1062977065811017832) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056435) (lf 1153022670817132582) (lf 2056435) (lf 2056435))) (node (node (lf 6641530511650192507012) (lf 7822203197156533583896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150015983770) (lf 1107970729612066824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 7674674271766769500168) (lf 17114587351) (lf 17114587351)) (node (lf 3457321) (lf 1153049061915164752) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651873428) (lf 7822284264148849655836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125907571875973) (lf 882790749182656534) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 8560081961807954444302) (lf 6912794663) (lf 6912794663)) (lf 3244399))) (node (node (node (lf 1543626759) (lf 783720904101576748) (lf 1543626759) (lf 1543626759)) (node (lf 95119232770189) (lf 9371900847131911159852) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 936845489918836784) (lf 14966907023) (lf 14966907023)) (node (lf 16443662515) (lf 13959364688) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288457229) (lf 1144021520621748288) (lf 3288457229) (lf 3288457229)) (node (lf 93091568025198314593337364) (lf 139652339056726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 8559919828922833928200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105599) (lf 8707691961886615994416) (lf 2105599) (lf 2105599))) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 882790748511567884) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 1153035862943596552) (lf 140752589668560) (lf 140752589668560)) (lf 3440961)) (node (node (lf 352291) (lf 7822194193255813709854) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 12349300792) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 17181081620) (lf 1908965) (lf 1908965)) (lf 3391869))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 7379562416274619760686) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843409) (lf 1130533261190987832) (lf 1843409) (lf 1843409)) (node (lf 16443416757) (lf 135256305746036) (lf 16443416757) (lf 16443416757))) (node (node (lf 3422724115) (lf 1144031961552699459) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 9371954905720602493000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297153620230170) (lf 9127526408) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3318163) (lf 9076843016143592292400) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 7084261378811794538524) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287591070) (lf 792718756098211854) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1925315) (lf 135249326424076) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 8412526040113556504708) (lf 9371756724247253647390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 15838961772) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999)) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 9371954882630858309662) (lf 3825508361) (lf 3825508361)) (node (lf 936859236700815496) (lf 1130533259848810532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248936173) (lf 11811881008) (lf 17248936173) (lf 17248936173))) (node (node (lf 106501) (lf 1008913530995081268) (lf 106501) (lf 106501)) (node (lf 35737416622125) (lf 139650057355316) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 1130517868967493702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577798329) (lf 1153049058962374692) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108525670547) (lf 6420241640352802766872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548443) (lf 828747552714588168) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 1153049061109858372) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 9371729701549977747484) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 882790749048438804) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 101164599672846) (lf 16443547845) (lf 16443547845)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 864780749256523806) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 1495254455284170764) (lf 1130531060959739942) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 15638077617) (lf 114362363281476) (lf 15638077617) (lf 15638077617))) (node (node (lf 2080497671) (lf 17046683715) (lf 2080497671) (lf 2080497671)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1130538761970434152) (lf 65426915254295) (lf 65426915254295)) (node (lf 25502253116) (lf 936839987864404006) (lf 25502253116) (lf 25502253116))) (node (node (lf 7822230220957683957892) (lf 98966247473176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 1130481581190922252) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (lf 3506477)) (node (node (lf 10551960965571011592206) (lf 7822320292945868685340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 1130531059885998102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 140747018534926) (lf 15638257831) (lf 15638257831)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480043151502) (lf 1130531061630828592) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224480056519836713138) (lf 135253889826896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5436219407) (lf 963880284506996808) (lf 5436219407) (lf 5436219407)) (node (lf 134702322573477) (lf 8265042170506912530496) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603545) (lf 8559928836122088685576) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067201) (lf 1153022671488221232) (lf 17249067201) (lf 17249067201))) (node (node (lf 711652314142883974) (lf 8265006119719660945432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592303) (lf 1044920335097200652) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 78074720927756) (lf 843843) (lf 843843)) (lf 3547567)) (node (node (lf 1400995) (lf 95668115193886) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 16845930564) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 140747421188116) (lf 7449960523) (lf 7449960523)) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 900815587817930787) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510351) (lf 9371810776238875213870) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933395) (lf 140754334187576) (lf 5704933395) (lf 5704933395)) (node (lf 69826975162455) (lf 6789149506826970382372) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12013723795) (lf 6420169582758764707864) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 9371954913417183887446) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 8560181064089500958776) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028832560988168) (lf 8264852999531353325596) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047702584) (lf 1044920335231418382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 6789194529629104635916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)) (node (node (lf 1035923583015338118) (lf 117658348077086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 16846323828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627318318) (lf 134151425392676) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 864780748853870616))))) (node (node (node (node (node (lf 155655) (lf 900827138058944536) (lf 155655) (lf 155655)) (node (lf 2617548809) (lf 7896071241543333707806) (lf 2617548809) (lf 2617548809)) (node (lf 99135164195684672269221896) (lf 2097403) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1958119) (lf 114360350015526) (lf 1958119) (lf 1958119))) (node (node (lf 900803497552822404) (lf 1008913530592428078) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 96218744414351) (lf 7896161322331974303790) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 107762542116932) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 6789194542823244169252) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 1130484879457419272) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 9002749773083725561864) (lf 1826971) (lf 1826971)) (node (lf 3490065) (lf 1153049060304551992) (lf 3490065) (lf 3490065))) (node (node (lf 101715094446217) (lf 7084324429206577840156) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197728441) (lf 698140415546802196) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1153029266142167052) (lf 7852630117) (lf 7852630117)) (lf 3359067))) (node (node (node (lf 1597579) (lf 954870333855924252) (lf 1597579) (lf 1597579)) (node (lf 7046832137) (lf 8264925065921484406828) (lf 7046832137) (lf 7046832137)) (node (lf 1925323) (lf 828753601303609382) (lf 1925323) (lf 1925323)) (node (lf 17248936145) (lf 135251742343216) (lf 17248936145) (lf 17248936145))) (node (node (lf 95118293049483) (lf 13422362691) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362477613) (lf 9371810779537410097204) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 1130533262130511942) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134952) (lf 9002803832771928522790) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516071190661) (lf 7895981166252251250712) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 936833943771676680) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 8707655911099364409352) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 1044943972181147718) (lf 3408159) (lf 3408159))) (node (node (lf 1279055281468424212) (lf 105563585773596) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1613893) (lf 1098963531162615828) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 129751902421006) (lf 7449944167) (lf 7449944167)) (lf 3309923))) (node (node (node (lf 11074117765) (lf 954870333990141982) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 7896071249239915102252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027382927) (lf 140748629696550) (lf 14027382927) (lf 14027382927)) (node (lf 1153052362329948336) (lf 17181474884) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11745222795) (lf 954868679756505152) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 117661166649416) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 5239505895649074839560) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563509310) (lf 140748629147686) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47830836371475) (lf 8264952076524132401176) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009373) (lf 1130493675819008012) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818512) (lf 7674737322161552801800) (lf 193520556818512) (lf 193520556818512)) (lf 3359035)) (node (node (lf 999886538786652302) (lf 9371909845535072895004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736542807803314182) (lf 11006148635) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 954857684640227372) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 9371756733043346669614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 140754334122032) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 2097240) (lf 7852564533) (lf 7852564533))) (node (node (lf 1225005487863463944) (lf 963886874261880899) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702591025301) (lf 8265105220901695832128) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 90169080578056) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 891809489148756016) (lf 17248821441) (lf 17248821441))) (node (node (lf 963857191810515078) (lf 7896161310237346398232) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 1107970729880502284) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 99517413499013) (lf 8264925058224903012382) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 13959913552) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 135249997512726) (lf 7315742765) (lf 7315742765)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912908312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 7896107270340352737310) (lf 7046832167) (lf 7046832167)) (node (lf 114912455614601) (lf 828752501791981604) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958063) (lf 134151559610406) (lf 1958063) (lf 1958063))) (node (node (lf 9597722763) (lf 864790095440904244) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 9371909855430677545006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610181) (lf 1062957274601717828) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 1153018272636338212) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 6641539518842936737816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516147) (lf 16845438984) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 7231871349203642138632) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 1153030369411907652) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 8264916049926136627228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 738675560972320788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 140746884317196) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 1089541) (lf 774706001822973982) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 7822230229749414133804) (lf 3154485291) (lf 3154485291)) (node (lf 5436383245) (lf 891803996086911014) (lf 5436383245) (lf 5436383245)) (node (lf 15906709713) (lf 127555697705016) (lf 15906709713) (lf 15906709713))) (node (node (lf 94567463469188) (lf 14362001475) (lf 94567463469188) (lf 94567463469188)) (node (lf 106114751783085) (lf 7896161325630509187124) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 1044949473161969744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753999036600) (lf 8560118003799113007142) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117108525670533) (lf 95667712540696) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1153018270757289992) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 1044949469739286608) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730837) (lf 123155772080156) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115941660810297348) (lf 10403102742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 6789194530728616263694) (lf 7986864231) (lf 7986864231)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 1008913529518686238) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 8265042159511796252716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681671) (lf 1130511270421233712) (lf 16040681671) (lf 16040681671)) (node (lf 7986896979) (lf 134153707094086) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745353871) (lf 963877535526600768) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 6493884492663606050824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099733975230) (lf 7305739412282139934768) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953559213) (lf 1130500272888872972) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 936823495189987336) (lf 123709958095056) (lf 123709958095056)) (lf 3350935)) (node (node (lf 1335331) (lf 94568603549726) (lf 1335331) (lf 1335331)) (node (lf 15503794375) (lf 16845684774) (lf 15503794375) (lf 15503794375)) (node (lf 1621353597059760200) (lf 127553281785876) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1144021519279570988) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 138001058037816) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 135255768875116) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023082331226120) (lf 1144030866671910996) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9002857885867424759956) (lf 8265096218100487585864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 107761266884616) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 1153035865627951152) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 6420178592157042720796) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226783) (lf 10403037198) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 114358605185036) (lf 1892547) (lf 1892547)) (lf 3457353)) (node (node (lf 1026919682631049378) (lf 7822230222052832739358) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964745) (lf 2056280) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 96768029491236) (lf 15906726061) (lf 15906726061)) (lf 774708756306296856)))) (node (node (node (node (lf 1335429) (lf 878296495806578716) (lf 1335429) (lf 1335429)) (node (lf 3825606693) (lf 9371900839435329765406) (lf 3825606693) (lf 3825606693)) (node (lf 128106595131529) (lf 90170356072484) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 107763951239216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7453250302387237781643) (lf 954862082686738484) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 116560312827956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 1107993270875504708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577896633) (lf 1153030367264423972) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516071190675) (lf 7895918115857467949080) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 1130494775062216712) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 9002758780282980319240) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 1153035866970128452) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 7379481341585722294300) (lf 253979) (lf 253979)) (node (lf 565315) (lf 792718756500865044) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 1495239061718728716) (lf 91269867700262) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 15906513073) (lf 135252279214136) (lf 15906513073) (lf 15906513073))) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 9371909858729212428340) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 1130533264412213352) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 8560172046994641551398) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 7895990173451506008088) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 1130538755527983112) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 828737104132898824) (lf 14967038111) (lf 14967038111)) (node (lf 3195179) (lf 140753863868504) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873420) (lf 7896071240443822080028) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182341) (lf 1130511268676403222) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 7674674275065304383502) (lf 16040927463) (lf 16040927463)) (lf 3285391))) (node (node (node (lf 4764852231) (lf 878297596391964716) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 8265105209906579554348) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 96767425839152) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 127557308317776) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435940877) (lf 954873077803057219) (lf 5435940877) (lf 5435940877)) (node (lf 101716973740197) (lf 139653010145376) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553853078) (lf 78074452492296) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067233) (lf 8781478938181588418608) (lf 17249067233) (lf 17249067233))) (node (node (lf 118207768879239) (lf 7379562404179991855128) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 891797947766325260) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 1044909887320686600) (lf 140752589652176) (lf 140752589652176)) (lf 3473729)) (node (node (lf 417827) (lf 7895981169550786134046) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 16845832248) (lf 14430036103) (lf 14430036103)) (node (lf 15638241481) (lf 1153011674492731412) (lf 15638241481) (lf 15638241481)) (lf 3416479))) (node (node (node (lf 204809) (lf 13087653934) (lf 204809) (lf 204809)) (node (lf 61026049777679) (lf 7822284274044454305838) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 1130534360702631992) (lf 15101206729) (lf 15101206729)) (node (lf 1103514964915290292) (lf 17181868148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265105231896812109908) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 1153056756349190192) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846101) (lf 7379409283991684235292) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 882790748645785614) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 17181016076) (lf 1925283) (lf 1925283)) (lf 3490125)) (node (node (lf 6912598055) (lf 105563719991326) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 16846258284) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 11006574628) (lf 69826438324271) (lf 69826438324271)) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 7046897701) (lf 95669054717996) (lf 7046897701) (lf 7046897701)) (node (lf 1044945627757707400) (lf 1130537657895387172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960177) (lf 127555160834096) (lf 16040960177) (lf 16040960177))) (node (node (lf 3020136461) (lf 1144013269854871604) (lf 3020136461) (lf 3020136461)) (node (lf 3288719405) (lf 7379562419573154644020) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486509076) (lf 108862053744710) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248985321) (lf 6789194543922755797030) (lf 17248985321) (lf 17248985321))) (node (node (lf 117110136283283) (lf 6641602569237720039448) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 1130504670667014152) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 7305703361494888349704) (lf 6510338135) (lf 6510338135)) (node (lf 3473693) (lf 936857580050448454) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 7084360458003596869660) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1130511268542185492) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 864777994370547742) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415751) (lf 1062940781927301158) (lf 14027415751) (lf 14027415751)) (node (lf 17248690353) (lf 13154058308) (lf 17248690353) (lf 17248690353))) (node (node (lf 3154239495) (lf 17047249022) (lf 3154239495) (lf 3154239495)) (node (lf 16308936883) (lf 117660629778496) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 140754334580840) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914994790460) (lf 8560226090190170095654) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7822230220957885309060) (lf 7084360455804573614104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532541) (lf 698139315498287116) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 10551960982613777399830) (lf 8265042150715703230492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 1098963531296833558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 6493929535256949604372) (lf 16577847527) (lf 16577847527)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 864785697394393132) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 7084360467899201519662) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074081079438) (lf 1062946279485440048) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007157) (lf 17181573200) (lf 2007157) (lf 2007157))) (node (node (lf 3288440841) (lf 1008916280780783688) (lf 3288440841) (lf 3288440841)) (node (lf 103916265447589) (lf 9371846814931498893376) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 81372987424776) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358772929) (lf 7305793455477668479024) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7895918115861830975622) (lf 9371810764144247308312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 1130531059214909452) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 6493893502061884063756) (lf 942147) (lf 942147)) (lf 3178821)) (node (node (lf 1466531) (lf 7084333437505344225310) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 13288128539) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 1153055654958497812) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 110511187370117) (lf 900827139535339566) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015240155303) (lf 7822320302841473335342) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 891820488761327684) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 747687704002871332) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161207443) (lf 6641530511643681980440) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 698134917183275016) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 6493992579054663139336) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 936849883469054008) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560971784) (lf 9371657643955939688476) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702576) (lf 1130533258372415502) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 7674638245168773726220) (lf 7315726437) (lf 7315726437)) (lf 3424599)) (node (node (lf 126455045701766) (lf 123155906297886) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333810761) (lf 16510050422) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718443) (lf 135250937036836) (lf 17114718443) (lf 17114718443)) (lf 864774695835664408))))))
set_option maxRecDepth 524288 in
private def p26823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c2e281fa9f47076c7d1477b8fae1dea814c3970b0640a282fc71b06f1129e1cc905e8947129c25143af872e0eba831c5ab078d4186063802ca0bf12ec1e4505d8122144a30cc6191f7d416e0c3904ea08f132c823505988aa144a82bc3a100de13341ed47a18bfa15843d987d10f413f1602683bc8f970d84231c5211f89002e2d785db0d061f0c3e587d10e9e1e8438985610016052a22fc45f0a06118a3e3c58b092a19aa3dac7c70f691d1e3f1874706294156079816d20a7124401c81129f13076c7c444b58302021a258c4b109f212d2828c7650cd5413e01f8086877f0e7c1df504d8a3206ca81ec5090a06133a3b0c7610fa2017481e504b873e01241de42e184de17f216cc2e105b20cd2824c2811f7915c62b785710059411e26285128b6316c41e35045808a02b2821c6870af941060299036a07f1d3c3e54b838fa21e842b0476597061d923e0c7cf0f8140f63b48fe880670e5c01983ae8d0b060c7db46818e0e1c9a2adc6850ab61a0281dc03309ad40e62de86f4a06f0e642d984b9079140d61b9853d072940ce7c58768a0631db481885ce8dd71bac3af50318f1e1eba817cfdd0f55135e1cb858b091e0eba26ac4d50a02135a816c47f09a540ae328859d0af940a624883aea04f0054008815ca04b00440af42f58d1a0582178c2f506320bc2811c1970a420d9c363872d037d408629983cd099d3e260388f88a03f055429b84d2a03b049428c84aea03711d42968552a03314e430586ca9f270dc47c94dc5867e0d245154173807a020400d80ae82cb05946e281751c5905960b981791b9905860b2801d02c1405e80b90191bf208747175019844208a46f8501799ee33b410f8ce69cef39dc70082d11ba940560ec804703d9404e1af85230df5404617e82f91295403e07b8134a01b11dc805c6e10aa940260518fcb0bda092c803c7db0e771eec39d500588c6116c04a80d083eb16840fa44a38946144a801c08f01554006062802c9b17028c6c5420186de08023bcc709087a1d743bc4fd18a0a11720e4c19b1fa207227ffc13105dd3ff604780d09ff714cc2894ff9811e02ba7b4c19b1ed2144a7fbc1db0b8a08022abc4f709f6116a0e4c53b039115562ab84f70aa91d3618a875d0e990f061cf859d0782146425483829feb099413682350159072e1b781ca836f06640db4ff38a62153a7f8c08f01593fbe240865c8f7b1da43e887bc9fdb077411a802c8ecf0da41c546eb8dd61d9c1e34feb803e15f27f4c5b5078f0e641e34fe78a5a11727f2c5c100c607f27f1c05f1fa53f86119828c9fbf31e41658ba88fab1f643bec7cd0ef9195e2be86b50cae144a37cc7d50df21e4c2a243c587320f127eec7cf0ecd3f6e7ed8fdd1c16080c6fc4fdd8436083c6f64fdb9bde387c1048e029fb3017c032845c9fab1ad47ea4fd78a5a153a7eac6530a253f4e119809301a13f4607b81369f9f055429b81cc816b14f41b986d0816302c400980b49f9b11b407646fb8df615123c2c35d0f093f2e1a485ed0d793f2619f851f0e53151c37dc37f09871e643cd8758872b066c0e441a789861bec394413f832a151424981a6827304e400a813e87270764020859f05ca07ca045c395062e0e4a044c08b002202227e3c06101111bbe02683ba8ddb003c37786ec9f8b151c7e1c6c91f831f843c847178f9a1c5a7c1c00900023e0a7dfc3710da51c462c983b88deb076c0ff44a58dea1c42250c4a1094a144a7dec1db0b7a07f2143c093050e03427ddc6750d593ee6026813a8f0b0cfc1bf46f18de21e142764fb781ee058a369c6b30da507e60ed81f89f6b0e7c1e04fb3873e0764027802c9f6316641dc4faf8b320f02386c7d10e191ec63e787b097071bd43df4443887e110c263851297032e0c5c085129f5b168402783bc8e631f443984fab896e13b27d4c49112c103e607c8334812f067c04b427b84fe09ec19a4f8389da3e0c1d74fa78f6e1e127ccc447088a0a4a37fc72f0a8e1bfc3ce47259f321c927d2c5f505253e8e2e281fe9f43076c1004f9f81ee05727a3c5171e8d3e7606782929f370d5c0da4f998fc61e427cbc12f023a00b2094c119025200b27cac233052506d628c81b4839714ec0cd80cf03953e4e35985390c321b427c8c1db0b8e08027c7c35107213e363b1870f8f6e1c3a7c5c7d10ec13e262e381fe9f0f1c1c3c947398fae1ce23bfcf510f251bee37d877e9f0b13b47c1c7610fa21e0a366c6b30d993e063b087d10f593dfe3a287cd0fb13df6119828e9ef71c843ee4f798132178c7b94f778fc21f4a7a5c3011e953dd60ee81df06693dce11982689ee30c6c1474f6f9ec20df238dc7530e0f1f5c38d437b9ec20dea37ec6fd0e0d3db61a982629ed703240e54f6981fe07227b3c3a3074a144a7b2c23306a60cd27b1c195034d3d867a887529ebf0d547aec12307053d6e1ae8a6a9eb304ac0c9475b8dfe1d6a3cfc6eb0f3e15827abc0f700593d560cd81ca9ea711fc2574f518fae1f527a7c7511e9b1f8c392472d8fce1e6c39647e18fc61f827a5c34d07153d263f087e30ea13d1e1ab81b69e8b0d7419e8195053a0dfc04f875903521c8637e87209e8703b47a0c71b0fae1c0a0dac199024a06d21c1c19903690e061c1830b07013cfe0ca833d034d3cf60cb852306be06fa79dc5e1065e144a79cc42708b5) (q (ReplayFast.packedGroup 6 0x3d7a7a4cf490d8d44fe373913ea2eb0bac33990eaa2e708bc14f87a2a2e3121c080516f807e02128b6c30722d945561839154a2db1b941c7516b869a0c041c7516980d207e28b3cf8908bd126e24d87d8a2cb0d9c29486c8a2c710a404b5161824606c28afc59b03e102961a380a50cd21c8c3ef914ea2bb01b47cf4fa5816e3e928adc303071d456628a9100a2af1b647c9515586a20e3a8a9c36905660e428a8c3c308c9453e2f686bea29b14bc36b8550a297145c89751499ea23f2a24dc77d0935451e3798788a28b17c42f7857ca2870d8436351418dc244fe23a8554a2231b8c888513d868a19a435d513b8e861f7289cc37b0d7544de7b086bc886b43f421a5135825612ba16ac34505aa1aea2e0c5c103f544ce3068371051e01a4149513197061da2897c52d0a9f11d42a7512d89060402895c2071d4944a6183838aa24f166c0f951258bc61af2891c12305dd44161a782af2209448623f84d0a23f0f542be511d8cbe0bba88dc2b522331b8c88bc3070115445609582eea21f145c88751138fba1ddc2a151118606022a887c6e7203544361b2836713c13dfe0838f6285ab3dfc16a510b85e644261948264a20f04c41c1510586d20e42881c6e521fd44062958550814b0d04052810d034543fe28a8550a1fb1d3c3ee50fb809607b26c8c5ed1b2143e62ca81eea1ef07bc0f6856300223e8287ac517036d3f3605180c1053e07047e690f38e0a1caa7c2c177092200e47c283aea1e31654877c04103e142062089080a1db164c3d24f5780ce3d5a84bc495212d0a2e034828a806300c41fd90c8a1d7011c0f850e98b3e07ba1dfc5a1077d436e02590da8cab195416050e78096167c17481f2a1cb01241dd50e38b4243860278fb4a1bf03dc171813aa1bb0b940f943bf809e0efa12ac255066943562c990d4a0b3114482c50db8b2a436617181f2a1af435c37a856303e609ee16b827b03f1435e12c82df03d9435620583bca1a7167c0f950d189ee134a7b9c3531ee5433e0a88100a19b018c81c50cb8b2a07c27fdc47f1ff5432624883aea18f19d425850c5830202021e4c4bb07ce0f22861c5a103e543060218415010942fe2d081f0a17b096c0f850bb82da1bc625384bb0ddb1bc43b5403581e6023401a86eca17301840c280808ddb0e6437684a6a16f01040f650b580860212859c063010142c629984cea15f01942088084a15b14ec1ca47cf8086105c042428b85161f3a253c05b094d42ae32684d70d061e2c3b143158e760c52854c5450e821e4a853c23b0af94296280850908c112a62548fb4a1470f0c22f4f819f02173a850c36d0721427e1b58390a13b15fc2e742e785ce12aa84dc171097a254284cc11f0201425e2c583aea12b2b1c0a289f89fcb010c7f250938a06154a848c3510705423e1b581c4a11b183c22f508b812202b2844c2bd0201421e01e80849fcb164c1de47d78fae3a4473e820f1d0d1bae2d586ea85070a0c7f250858a62071a841c7ab0b9d420603287a6a0ff14ec0e3502b802a058a814cd9701ae359a804c6b10ca21aba7e2c5010a1211727b5c42900593cee2988f548fc7145c0d947d78fae3a2c1058e808faf084c1128e7a8fa30a0c3e7c5c11f411f36371808a8f9314ec1b98f548f7714ec7aa47b78f6a17f23d4c5c707b51e9e2dd83da8f4b0e7c7e24201833608023d1c34920111e6e35b8f3a8f3300f4040478f873e40aa0e0c197038107960e881e4835306540d441a3832a068a0d2c195034906fe0cb81be837b065c0de43c987320f223c6c36f1ed50f2e1cc83ca8ebb0fe4814472f8eba1cba391c75d0e451c263ae87088e871e6c3a147778f361e623a7c79b0eed1bde3a786f68de71e3c379476d8f1e1db23bac7bb0ee91dbe3dd876e8e6b1eec39a47058f761c123a2c7cd0e891d063eb87408e6f1f5c39b47738fae1dca3a4c7e30e911ba63db86e88f171edc3e442bb8fa20aea118c7d10461003e3e7800e8ac31ea42b047898f4e15823c3c7a50ac11d2e3d1856089eb1e3427a47498f0e13d23a1c78b09e91d063c484f4862b1d2c18a47378e920c5215dc74105751ba63a182ba84631cdc118400f8dd2003a379c6f3001d1bde37b800ea09b066482645b180ae16c27f9c5171fe541061f7904083eb07640fa4fe583b63f927f7c6b51fdd406635990189fd301747f44fcf83363f3a377c39f0ddd3ec61cf8fb09f5f0e7c7d74711873e1c42143c069050d3d1e0cc8f4682030674080465d8d6a1972365c6b30d951b3e35986ce8da31acc36841fb83b607ea0d8c199036106ce0cc81b2837306640dc41f383b207ca0f7c1d903dd07c60ec81f087770e7c1dd45e18d6e17821edc3a107b50b060ef82c089170e9424541ed83b207b20e3c19b038d07360cd81cc838b066c0e2507d86961aea1dec39f07790ee61cf83b8a0f701b47d146198a72186282bc5c320ad41e60369038a09301a482440b58d6602d27c8c0711f213eb61cf8fac9f8f053c016426d830a3f1a0fec06303b60a040fe426784ce0c6c136507789f6118283ac60f0c8940a601c9028a0e7010c20d507189ee13ec22e506f8b32412a836c06303ff076c2e081fea07f018c7d1409381a20adc7fe80930c6a09aa7dfc5351f7d1c4e81f8712a0d7018c043420183b608040e246ed8dda1da2834c50909b1419e29984d2a0cb) (ReplayFast.packedGroup 6 0x317e30e8c0498ab14442838460989b088c6134c35803e00842db8c3497cf1a342674b7383fe2f445a180d501be2dbc02f8b0c89672dcc25983e307f2327a5b9cc7f19160fb464344b38966328a59fc5690ad600b2590c599008610541de41ff96422cfc02081ff17ce2f4259fc1ff17a2083c2b886f5179912ce1f08cb283ff2fc45b984b303fe2cfa5f3c21b17912d1601f813c967f2f9c59084b303b62f440ce819f168a32bc59f83a1005a010410d8df4968b2c8425981db0a220674283819f168a01046264b4597a22c842598be703b62e045a2842f1916086c6094c4d805a30fe1d0845a968b46cc5a24be7a07212ca5a8cbc9042e2f52259cbd109662d44647862d18092e060ce819f073e010c01645778aee17ca5a8cbe71686067c0ce8fb3085e2f6a5a4c04119692c862598bd116a22e045908b490c362cfa5a4cb5d165a32bc0ce819f085e322c7d9885696433e245904b278d3a134a590cb4917022c9c57f8bd1033a067c6588fb3085e2c8261ac58f065614342ef857d0d461a7432e4b4997022f440ce819f041a32c45a48c351f6610bc6154b8196a22fc45b9c62f09652da624886ec96c31444283846496b308641118c0e96a32f441138b0c967f1444283845a945f01348074855873e0e8420f479b82ce3e2426742e7833a066427f850d026e0b9c09a4571833a067c2b8456d8ada17ca259cbd117ea0c74197826910aa1e6c58684b300862dca259caff0086010401f8b81168a086c5ae84b30d3e2da2259cb3f168a2d5418e84ff065614345b282f3096628ba3cdcb4310aa1e6c11384331916013c42bc21918311e6e3cd8075196206740cf8fb3041a10cc615479b8f3616dc37a479b90aa005c00c831d065e09a42888507064a13fc286879b10ae0a3c5b08219044e088c5ac832b0a1a2d145ae8b510b2a16f47d18c4c96b313fc28888550a0e14343cd832f064a215c1478b610432089c1118c3f002e006418e826916b210cc6454b5996b210cc6344b598b7a0cac2868fa316b21654626c57d234e197261fc01700320cac286804f183231346074b61865e0c9442b828f09fe141c288850d0f36215400b801906562d8461f83a716ae086c10b8b2d163a31362de85931f4615f4351865c987f2d8457f843316412d8642a80411702010c18e832f04d20c9442b828f0332141c2868b6116ae2d5410d8c8b207e41e464b8bb5190e134c25e8c1b814226325b0c32f10aa01045c0803f063a09a45b0843316892d8618e84ff0656143410d821708662d7459f8b510d462d9425782f3145f12541688a2e96af2d5c027804316212d5e590804118251ee63b687b890af215c5ab8b61162232c41138fa10b7a30625b0cb5710ae32c410c821b1f4216f4596430d8a460c325abcb4310aa215c0218b5716b310cc6094b578086086c101843319163ef46154857833e06747d988550082215c57f820d16923e842de822716b9215e2198b21041a30ac7d085bd044e322a42ac31d065e09a465a8b57063a0cbc134819d064a067c61f8855051e076c016839f16c22d6460d885716ba18e45b44c1b873e2dce2198bda96c32e040cc881701422d8242acb8110aa306c288819d0a0e067c5b981db005a310e1d084649837067c0cd80d097032e048d78b60970308fc1218c1a96e72dcc13a827118852dce288850709fe14345b98273170130fe62f8c4d16992d5e5ab8c5f169a30fc626cc0b033a067c218843318aa31341cf802d03b615ac61183bd082a46ae1038b18987f0c74197826919692d5e18e832f04d230fc5ab91ad196a323c31191aa996b06740cf8cb4a35b2d24101820f168a432c5ae51ab833a067c5ac84311f6630d41018df4996b07c40ec85690059320e1af837c96b32d64218842d16a92d665ac8433190532c6658820304322c52658cc09041a2c42647cc8f0436083c6044c8f9832080c61d4c3f863a0cbc1348b57033a067c61f8cb1005a07646474cb1863a0cbc1348b57187e46ac647c20318352d5e0ce819f03b600b42b48b5716c2323c0f88c1a991f0e7c647842f1962086c3118cb496af2d5c8d691b12367086c5ae51b1873e46b45aa842d0c462d628d6c39f086610c4641821b0c46322a5abc569073e46b421981f11825215e18e832f04d22d842e58b4d0c8a2d5c42b51ad83e22d1242bcb4d041e2d2242ac19d033e215c42a802c96af06740cf81db005a0e7c5aa91ad16ae46be1208b44a35b076c0ce819f044e2bfc020802d235715a40f84b5787422d5c1f1847310c946a60a281bc8ddb12e43769036a34f0b940f751a58b32165c2554f6f9ede1af2846c473079a033c84640958a3202540478513063e06da863c133218d468e0ac815b0059468629081950e81467e11c8292a33b147c2908ae8a33714dc0aa81c6a33314dc0aa8394a32f463c7c38546a32b152407687098e121e728c9c5090a06134a186c1c1049f1c942a24249849e0c3412451918fc23d341b39165038217d405b8464a0d314cc8348464a04719e40a09022a31f0d1c04f81a8a31b14842918a0aa3173c4c6a883e51e41462609182f0a30f14cc1eb8464852b1a3429a86ce85230a541918290a30b14cc0a884d2a09b0494826516186aa45828c1c6d50d1a40628c0c68d0c3145fe8898fcaa2fb1b6c8bcc60d22f145ee09284aca2f30dc436851778a2e))) (q (q (ReplayFast.packedGroup 6 0x15f25c3c2ad06f1044e1b18fcc806f00dc0894507880a141a01ac3fb006902560cc8094967f146459f4b858b4e42721e3c053078d2e06243918496fb11fc8bd4b7b8a4e46a25bbc35522450f261a18f7e80b7016c1e4403980724322374c1d70dd10aee0eb82ba846307541184b558a522d5230ac5390c2912ce03284b296eb0fec81d4b738072425a5b8c18322b92dbe1a4914e96d714648834b6986d63cea3c6c19b0f192d9e1a881b4969b14ec5a644a98b3a12a25b2c04f217d1ea620b8fe480e301c43d441f5809e07d25aec3671e9a1f845ae4b6186d646625aec52916aa06fc33c814109a52d6e7d6906f04c52d661c181b7011e3e5a5abc12f03712d561b386c696a30d2c7b14b4d86de033c0e64b498a42151259fc1310cea12ba59cc51f0a892cd63068b2d8daa02d20d3c1a7037d2ca60e090f301dd2c9e2938145037d2c862708548963b151458ccfc10d8d2c5629e83730d9d2c4627b8501161319d489a4b058c1602d2581c35322120bb230ac6150d161b2a57fc36d1575239639187df0d79215e34686aa8fa31a3436547c780d23fda2dec5bd08c11e6e1a581a88ecb0d2c366c0a1035116f67fe806b08b516b61b8860d0d9916a6337857c8b1f1a2c821458d86e614f405a86cf0c0a410a2b8c11b1fd9044e24982d10225141e2c18f81207512ce207908689530134254432b88223f9201dc03b0b1a0eba130c06101ee06040b141ff97b62fb41f08be0811b00847f5403582ea3ea2017c77f0d79003e5fa800f005e2cfc046805503fe31a40348034811b023462d8221181502361138856806b2cfc0178035044e03645be405987ba3eb201ac02f18b60884605805516e500be30d802f00aa07fc01a8b0d011a0164034807116c1023634e808c84bf0c140b0408d811a00d458685bd00b21a94623408d805e01540ff8035161a02343528c35188e0cbc1928069052607ea046c58f005e01540ff801103e6008401a8b0d03b20cbc192832b0a1a016403481fb0526177c2be866f0cb9016602c8c4d184501661068211189101560238058805f00d402a8b19162200d410b802f1639015602a8c0b16b21a946104055843a086462486a518c900c66588c232356302a007cbf50c62003a017c6a51671003e5fa8035033a066c12f81e10b3630ac12e804b002200bc0f782c3001e00c45ab8b2d16522c142c183f9219212443b1870f1f4e4154584815d02ce05a47d5403197e208545e6400f97ea097c2cd825d03de0b0c2b891a71856013c02584b1005e004402381e1006a1e6c1308fa3001e00c402a8b7d16f62dac5c28b77190e023481d403197762ed45c38bb917862efc2c1803109221934828405580aa034c5ad405580aa12f465d8c971756160c018808d9f1a415202ac05501a62d9a02ac05517422e9c5ce8c870b5242aa02ac0d316ba2d945aa8c87207619343b2400f8a0e1434269802f16ae2ca45828aff16122c0c59a839720aa1244079808d00aa12f438588e5001d097e12f8b3e84c301a4259425f806a1f1c2d6825f002201a45a880d304c22d7212fc0350f8e16b40cc84b316a2034c5ae825f01611e6e0ce85070a1a066c036907b0f3516b61108bc88ae300d43e885ad0ae22d322d6cb1d0b5a2cb23e8c035185618dc58a80110fa22c9a58acb21165a2c541098b1c84c306640cf8260964f141c2888b6f08c11f1e5a48b2716591d963b287c696a32df41108b70967f00d45864b2196422cfa5a6cc710442303a2b8c2290ae12d265a48c3b040e30625a4c2150442302259fcc71042a309a593cb1504122c42590c229042230ea2d6c21f04522c422b8cb2d043a3062259c19f03360a04068426184be02aa02cc59b04c207c201ac4b30c6201645e68063006a2f440ff8b2116a1016601a8bd50416081402c44b3806a2f545f8821f044a01665e482e717a100d6283850d006a05a40c381850b5a01640ed8fa31702134c81c85710f5212cc5d78be117da2e345ed8bff00b62da22b8c07f0ae21bd202cc035030a141c2868059167e2c9c8404059967e16b401a869d030a061c0b487cf175e2f345f08bed171a2f6c5ff805907c22da22d6c05f00c601942d68b3f98fe01441738bc88b5b141c28885ac964309845a445ad986a119201ac035033a066c5d7806102b90b9e0208c2a806b00d401e8b4283a706740cf8b3e80a32f341048bf0806b00d404085110a0e3f6201acb210282141c27f850d011202041ee8419081e014402f806309a20b9c2568b93171e166c61581f104c200d46458ba1194646b4659403583a616b41078b75169a315c6288035172d2e3e28684ff095a141c0a084d1171e304c60a91ad182e08246594c159946082460a4c13982608246454b8f974208245c74c2b84ba457a5c9c50d09fe12b4283814109a230dc6178c2b172646b625d849102da259a86ec59f21b932d63128464863b0cbc18e8199033e02b4058804704c90f1e1f283c696df0a0403487d116dd32be86e81f3193f0b8c2574c5f8a5207025b7c5110a0e3e4422d4b43968618d46024b439686317c5b74c8f86961af2623cc65041a311a62acf4f06f92dbe0ff806b0a22141c22d81ff00d2017c586862f18d12d0e62a863717a22dbc06a8b42990f0ff42028c8698ab317c62a4c7f97a22fc41078bcc98d331a46118227187531a6106821518b5) (ReplayFast.packedGroup 6 0x10c435e479f845a08ac2c2879f210547168e491c50c7e342a8e9c01103f1473e23f8b3e9fb346a462d82ad067e0c7482a83790ea63d443a887e11e9a254c03b91cf1fb147462358ac8a39f29c42ec8885174227fc8e68ad30a4a1b1c33c86aca39b14dc2ec8473079a108420d80430102018406591cb9f8a13428e4d0651f2207e403684d4a353316c156833f063a41541bc87511e9a2b5c61b8a71235227fa8e3cf9122d2117a8e2cd1107fe344a2f7c2ad0bdd32ce6098cfa988f42e40b68de08bdf17bc1b08c471965470e84e83dd00f63f660448cec8bdf3f642f74cb386fe0cf44d745ef863a2b5c36a8c370c1640648328e130bde0bdc34e8e6d196608543208cfb08e602222f7c6d50bde2b24044807b19f5470619482f2a37f0cfc35d4cb38bc632ca395c73b0e5546f64ec8885144d3e763078f9ca37719e45aa474f8e7a11ac3a751b9867a0cec4c751b586420af48d8d0011ea946b60aa818ca35719d409582f08b5346bc2d482f0a2671764210458d829e400205ac0b50bfe163211dc23b1b4932c665884d08c330ac411986188da3182c3684be1867a1b3218ec30506391866307913306e22f8430c4fa380be019c0c54be19f463df23f4cbe10fd10c7618e9185855a0c4451f51239f1213527d2c46b075210f2396c72d037d3d7609582bd2259308e3a9837e909f077c6cb431d855a0c723c6d1651f4a317a30fc15516990c7630f8c2306c22cb419f836106fe1d4c7a889af02461d443f082b1235e1e344278321065a0c72427c33f17422dda18ec19906a63d947ba82bf063a17d43019165109d0c76892831c8f1b06641a9836f22c23d745e980a7015213dc45c91071eea1e3288ecf7b0f35308e7ec861e965b0cfc8db837e8f770d4c0f4867305d91d3e1d4874f0879187e3dd8c691f82316c3dd8c69067e0dfc3a98f51165a187c61191ad18b631a419f837f0ea23d3456b8c5f2355308e1aa91611eba13dc35d865f16ee46241909122910b14a4611461f8f76316c634833f06fe187c3a947bb94e21eec8c282a50f0a1d447a687bb18b62cb444248878bb21ab2442cad718be27fa3ddc353236202dc3dd8885110e44748b08f5d014e02a427b81c71f8f054c7e3511d98b60cfc8dc47bba36202dc1a9833f054a1e143a98f510f76048c7ae84f71eaa1aec190911c8f770a943c287530e0e0cfc8da82a50f0a1d4c7a891b1016e0d4c19f8ba105de0c843dd51b1a36229c48b080a9014e0264091833f054a1e143a987571ea21c1435d80e70cbe01d45bb818903be0af40a988b9005946c662d833f236246e64cd8f6f236f1d4c38386cca36b040c7b189aea367017c04251b1854a1e14623c7530e0e0cfc6234b2d8c162cb28d7c1e90ce60bc28d6c0c123570c444ec497d818227647a2897ca3532f548c18ad2a34f011c057515d944e463c4cd5087a10e28fa896c14f225940060659000965b2cb436a9018965b0ab4596915d14e2461606089fea2bb1a34360858f165a316c56489ff15a601ec293846b16511b4629c86d0a29f11fc80e513586c60702891cf55008e3fe2830c0cd20c1441e0ce82bd1ec943261a590a71ec5175e2eb86730d593eae0648faaa17f079c09382f0a17b07841754bd581820d8c5ea50ab9b3a45a470250a79ef641f284bc73b0e3d421e8c789ae988f1b344d7484d83ce3fc22f7c6d520321a1c239860b0bb2190430a8539184217bc2f89145188e213444280c11b3a415617f8952a0a309ac31a8262a0870d4c2f881e904d5144628d8512833f067c288845b08c20f44068503b823604b4016431d85620c727ffcf4f06fd3fae1aa8ffe9fcb3d3c0e04fd997da2b5a7e6c35d06be279a7e0c311144d31fe1568e28865f0ca418d832f18fd3efe194831b05d93eae061802c98870e8c6214fa992a62b4c0a289fe9f270afc32e4f8d85da0bbc02581f09eff1d6c7b7c2ad06fd3cee3468fbe9b4b109c2f0431d84660d4c7be82931ee609940ed808f00d20c740f386f51eca15bc6cbc2bd005932ee2ec864091cb0d24472918e99670cfc6388f6e98771bf43ac458f95ae163c5f6860b08e60adc61d4cb18a12116a651c28f18a20a4a64bce571bea08247034c8b9b32365c1048da4989b0e0c62681b6990f048c1794c7f9eea429c19a4c7186be27fa634c2a50556289a632c0472195316e1ae8a7098af01a47d14c5180d21bd2626c045015d31261aa8c3f836e0e0c0228ff88c3f3d443838fcb0d9a263a304c2ab0621163e30485ef0be230fc30f86370c6a14e480c8c21116a163a623c6150d0e163c046802501a130fe239860b1877176436a8648986f1b545824c3581c235aa617c2bf0669309e1cf83a10835308e06081c0974f2e9c1794c21874630fa304c6d50bb2182c3044c199e9e0de260bc0491f69305601181629827018c0fc4c0f85ae0cd2369c53d06e61b4a605c1310371302630b857c97eb0a943c24b598a322d62125c5ed04952fb636a8f9297c31d6c1be4bd58a4e0702188c33f1f961e8c3ef83110eb60dfa5e1c2f7177f0ab41c04bbb808e42f25b5c35516d52ee609584b0976b01bc016478d8f1a00b25d7cb6503e201042114bab85fe0e025d3c32904d52e8632f86ba8497028c1254b9d8c02181c2be4b9786aa0e0a5c9c53308c12e3e1a982b103d208cc132460988e61902301c6030c12)) (q (ReplayFast.packedGroup 6 0x11c02282ea9b6f036c6754d839b0634d40698db69b5f35f490c8dae98131844604502b9c6240ac0574e3385de012c1764e31803600440574c5f8a520d9c0df443d86ce317a124c123062245820fbc24903ee28fc3048ac084930c0c124431d887a43f47e5424983ee48bc8de831d20aa385451f824904de415471c86290c6a18ec7198e311c5e179c2d391c30f561ec42fe5055a0aa2b02917c249069a47661b482b307150c7618e91d904920acc7a551d984920da418e45918b2a164417851cb879a471629991caa37b0ab41548a48a36f17d405b8290a2cf459c14851b58fd21b2211cc23922c546c60ee81db051d45d6243815ca2d7109c7fd4f9d85d63e740f84c2f8d6a30ba7e0c045008e0bc26bfccf719d208246734cd99ad235cc10a8cc88f4713ec2148c4c849309243d1431d863a2b02124c3030491333e6678cd901a6036c6bf47a383ee3f0451f822f0b1e1e8a7e0ca7b03ee163c7e0515d890e144a895c53b1ece46c288fc33b06fd43ce230845f084e447a124c24922e648e2875cff903613fae33a8fea86233e7487582ea849307dc51382490dc6163c1888a7a9f3b0bac2cf82ee89b319e426c4c69885211924cdc53b2369263e03781629253458c016424983ee09244be858f98d2263c53d41a78a4e13740d342498b1e0d547ce82490b1e0d5490889fe8493163c1aa838f14e2163c1aa921123ba48e449481f722560c84176899b03c21c9c39c80a30bda0922494c929014648e24cdc88515ad24a6045829903ee163c8798a7106aa4844917865f03ee24a480391dd13b2296c06091bd00ee266a494c65f03ee24a414f9007845e401a879c355024645848b5832122e9266e87980e6931f0a9414f8a488b1f47142c789b9133607dc4c78ba1853e0c424bec2b71c51163e5d0858f1e8a2e842c78377063a07dc6348a8314b625f48ec4a83867a46dc91f458f86ee0c740fb8c69067a289c8ae809f0e3e1c1c3828753247e2a4449c8377247a163c3e48a83016e01e4073523f86c20dfa91ecfcd06fd2e865d08ac0a463019c0ae5221823e0bba843c36d24412e86371834d14e2421c1b5838d05322e840ca834b2472027c117918f0e321c7c39d824703c20bb415c87470da248c291cc1f7147d421e371834d03ee0e3c1b69086a37317643584ba1a47247140fb89b918d246e44cd835d13720dfc3a98f51174148ee7b0837ea3b31b040fb8a49125231a42c78a4f00f202848ec497d816e03043e4897d141148e68e2865f03ee429c5248a27067a31a41ae837f1ec241f291bc36b1ea948d632f90a6a46719cc3378b9ca00f0d245b79007049548c61b28ad6a45f0db436850a7a14e463a916c36d0dba0e32911c21f1d4947161a691c506d6488a915c09f23b147761b18365143947161a691c506da4772899c473226548a631b8f38a44f343467e821f1a2947160fb908714e142ae8e28e2f2156085467652258a1613f425652238dc60e3a910c6dd0da1421e8438ad713fe487e38c83651e9a221290ed1c519da381410a8e2ea2570a8c1548a268e371c6c1be4e7b9ffa00447f8415382a641fa67fccff1d1644ac6924cff99fe08541108e7aa437082470242dd86520b74132521981a6346a90bc2ad054629ea90acd2f1d52081c74751fb86a60b5c8fd4cff99fe082468552139f6a438c02482628bdf0d4c0f385ee9fb30d4c0f38fd8a4230dac1c7520f803607e2281c503241b029c04b520b8446089c1068eaea40b19d47da41f7a40a07da904d00120fd481e1e7845ea40b0c0c15a87cca4071214344866f1f2548068a291ff9b4a15f20d3c47b034d1cb61b385290e5a45928fec3e31a8d47ee12b8334a3f314ec8fbc39500ce3d528fac353025a02a40d851f381021e6401f81b09b63380c6cd82771c45357e80081c499b333646af80e11b6147c68f68b1f044a2cba8f7c4f709f611926daccd91b6a36ba8f6cb1b189608a462e4ccf99b2333c06b8d209b6b08a46da51eb989630941088b1aa3d33f4c7fe8268a3cf0f348f2c53308b5478e1148e1ea3c300f40414cb18a6632c28efc05f010a004c06851dd8db20e3a8edc48b0a2547663cd8f4101cd475e5e78bd704262fca8e8d1d1043a08446f651d199d2081467351c5a38a084c1088cf6a38b382c1148ce89ed714ec80081cd08c2054c7b551a99d6a346410e8e848b1b14ec1ca858d1ea9449610f8dec83ef07dc5604fd9807a098a7cec36d071d36ce0338fd28e2b1dec38a4d8180c61bd262dcd811a46034c6d941f786ee07da623c4930d75302e274817e971f0ac43cfc2330d8917362f88b8e83ef0ab418e9055063a07dc19f82b104660d4c1c087531ea2254c03b8e1519d6173417181e71b86311c70e46c586de3e722f7c0a904c517368928264898311ac077422d8a32302a0fbc2ad067e17bc18e8c5b20aa0de43a887530eae1d547a687e11ea21c1439a876f0e2e46a47ec89530f3e022453880771ea222cc45b8ac909822b4c11681f7238a47442e680ef04ee1b1435e86bb0c9a1a0c3e185e5170547168e28d2f1ab618f42358d54a38b1a948e78d5709d22b3a116d1c50459130629284e30d8e05f4260846b0d7a03c42198406a38b47148e48d18a38f17048e3479f80ee29c41ee8885116622dc4ff91cd15a6149436386c90cfa19ec2fb879f04ee475607380ef2107) (ReplayFast.packedGroup 6 0x122490050039d4a122c37182b701260a04801863b08e6108c66c8b6525953a96049848b0c760f3422a845108e614fc752835305624b240cd91db08453a96371848b056e0a0431d84730846012402792cb19b12c762908b1c8127122c31d806b074211cc752920b08461b8c31d809305620a045b28e8081270d541e08092a41711cc31d83a100d63a9437186a10846024c0638285056209f45b292b117e62f2c1108b0e81270d548718fb5012615ac062903b13360bca752c423025b0d540968049036130d67528c349f5f482c7d7820f044a34327d7d20b1a2a082c69c448ba5ca115422884730a7e176432285e3001e3ebc1e68473002a176421185990a36476c18f83530916144a8edc0150a36476c027804d25d61a8417952eb802a0134027851b05d6476e19682bf23b54ba61aa884f05de0bb40ec903aa5cb4b9423985d91f5f3ebc32252e79fa64aa2972c12d06aa11cc2ec8645084615cc0d852e3867e320a970c76512e94b7e050896c837b148c37f81bca5bb4a8c15592db921613ac4e952d9816230d296bc3bd002e15f284cc5ed13ad0af615e9098a5ab387c70182131c2915de2b58576a5a7166c87750cf857a433a2b6c5630ad94b4613382651fea0ca487e52cd9f5a4b32959c2e325654b3e6db80d901ba33ca8cac5490f3a1d6c3c987070f223d3405b92c923664b3c95391951c3e33ac1148380a59f148c0e0830b06be0d8c36689949c5f38bc6f852cd895a0ba425552cb992e03846bf52899bde4a2470f52c98026004406852c784ce4ab46cf52c5855a0a8c53a46d38a721b4c1b9905707294b0e0a8818c9d5b3c1469b82151d594b06383918ea2173c7c79783f11a9d365e7308cf5042a38225f8cbf1179a08545864c1786a6442a059c0170165095e1a9825703ce365a2b9c599182d122e2f985730915369e01f82f29b3f380c6f7820719d5366e6d38d9f086635723dcc0d901aa33222fdce211c3e366c7118e190b4e176c02b83ed0bf61ee483152bb86a6099c13282331cf535be95d92c11ade034c67952c181ae036c66452bf80ca4af60208084a57736846ae80e119ad4ae67318e55086235c26dbcd9b1b6e386a127c523049e06fa952c0412365303e16f8c0ea44f024c1a982b6a32b25d405091949d33062c17181909d232d9494284229d033a0474c8e91041208849134e999d0208a410992269d23340410a8e7c9d033a047488205043a489a748ceaf040e34e2740ce911d0208446824e7f824e045c8004d039d32340c10482211a25340e68182151cfd3a6674c8d57040e3b125d3c353009201345d35299a5324a92752cea51ade037c6794ea581c603946644c359c3630d46754d0ba5723a7c75282291a154ae695c8d250426346a95cc21504223b4a94dc2ad253547067fa826704ca01148e052b782aa134295ac2051bdd4ab615692aca5673eb417284b0a5630d540cc8f751b2f365c19a4e0d84ea09c470652af8eee151a956c2a305522882955c33f06f948ee19f923b237d4aa66179200a54f0ab415189dea32b11b48ca52a593be0a6c4e84faf9f5e108a951c52306be1c962a3872503814a8615489d0a53f33d470e82271cc14a6e94d8a36861b0d8c18648319f9620c294ed17313a14a6e23680a30552465294cc2a1054e272a6f4c50908c937666f48d2302d637626dcc4eb00f211bc203491d854a0aac48e4d859b7234dc0698d8498d3133463491a2982b006c60a49239f96248a09ec01d002204f290cc66d243128761b0835f14394a5e0948192a52b405487d81b0a1430d448505293824a06e25bec51916f94a4628c81b6a4634a0c918528f86123852946c51909594a2e054812103614a261108ceaa50f35ac67580d31b3549de03d9276a50b0104040528380460074068444d88ae113420d46598cb20b020c4c1f9182601b40c451158cea4452188c15700be0642163c32106210b160ca82c5058e068a5abc51906ae02a45ab50ad86d642b2940c0c1165122161b28884a4ff14cc5ae527d86720cec519407387ae01ca93dc33f0d7949e63448485099d49de6918d2507da347a93ac65f0d4d49ce344868f228949c671891e082a740040a9802ca4df121c080832d0a25195e2e18656a4db11ac078509f86a2427a935c3450d7d49a600980230275499e05481b89ed33da48955245a48a3d8a932c025003e0342931c0450269196e32d84870581492e1578369069e492a930c60f0c8541de27b9076a4bf0d848da4083881e020a244c4890cb935b66b68e2b01c6385292ec5a70a0d1e36011801501590b567a687e10f190536334810b05a905260a680070291496e325844d0c853dee9208f7b2279496617d871b0791495e7bd8764a2530dac8945255807a02b2923c36115ad0d062dd857c862b0c5c7aa42c785960b1c18a8246858b0d0416243138696491a162c7190e3e1d1c39d8313058a091a929c26524a3011c927c59503e5493602081f2a49708cc7bc87e50e4e1e32924c5e30c95491e3838f511ec60b3c83e524585a241f2921c6710d6149061a1810d1ec53de61a587071ea23de23c6c3670f1948f601f81349ef31e6c7bc86bca18708847834745809e430a169c71d0e8a0b4a91cc2b306d20e32917ca9b05f22b0290dc015003a020290cc6710af9470e0128017015938be90d8e2ea37b0e941cf84aaa1fb)))) (q (q (ReplayFast.packedGroup 6 0x110437192f88393095c3b3856d0c7607223b3c6e3056e15b60498b6b2561120e1a6876685bb095c049853b019e032c33a82dd090615bc61086392329120e1a9848305da0bc40ef81331335120e1a980cb018a07640f39001109e488216ec0930dc6033c12b82dd0c7e18e49568fbb0f8e4b5216ec0930dc6033c15b86e316d60b5e95692d8845b0d54116428783b20774828425f815a079c88490fc84af1b8c04986d505ba2dac05b86a504ae119c239863f089618cc223844125664aec94d92a12511095e16e86d504be024c352828705620dd48b4926506a61a6c6d991330846215412b83b117e201ac9734287856e0a0407d425f8d4a024c16e8b6b0c8a097c1a982d725663f6c143916920a22d6c06390c701590b5e1a986a50d3619d4899842310aa0ecc03583cf1fe23f4c82881d905ae3fbc8a2425f8d4a191404982dd0ada15dc62892f118ae44cc211885507660f34830825f057b120c15e42dd860a024c5b580c5019e1b8c33a86a505ba11cc31f8633256631241339045182d0b76067916901262dac37186a50d3619d406580c50a76308416e82b7100636ce9598c9690070d4c21182570766213c7f88fb320a20bcc08f8fec85bb45a432282dd1006315e9598fda9007191421182570766213c7f791450b9307647ed42dda55a41bc748928884af0f3c2e4415f87fa3c42049c2dd01260ac431f863b22d203ee2368e0681270b7404980fb02be0c141a98191032636cc09181271fe241440cfc2e90d5a41ec685415f860a0d4c31681910326019c0918f2723d103ee049830505ba031407d80cf1cb103ee29d83050c721a7c3168c211d322c0a049c6e305ba024c36a8c5701f6057c12b844b0c66111c8ba8353253e489c06680c704663c9c13281991006067c1748b9709fa0cd4144921c900747d435692e9074a15e4015856f0d220574268425782be19142f1800f0126315c37182dd22ea426c97780cd018e487480b91f105121bd42b7825682bf1b8c07d8c5705ba024c31c86990d3e18b44018b0303ce057c793909ba44e365a0afcd97244e033406392e900563084299815f08da3974715909b1bc903ee62b80cf01f618e472c51959f42487207dc0cf0a76315c16e8c2101f639668b4921c81f7032c06285d10d321a7c3168b0303ce4ba407d4c578dc60b7404980b70daa1a6c35086a525523964233844b0c66111c62b92f31e4e465491892faa5e702dc94f92f3019a019c97dd2a709aa4a8c75252f386a63f4c13282e3172e13e42678e5b855a3a9272cc6451f62365c2368e5d1cb639646798e5725e638f2954c6a50dc6024c06780cb03f24a7c9138c0e9c1307e4322906f1c12489e96284eb09ca0ab44ac51f1a3e2088c1138c729f5f4aa4913425586a60b5c1718b97036213f412a4f73a0760e0a685cfaf1a153a660ec81e71f8e3a62793c353018e08cc7b98265008e02b25fecbfd1e320f94793523f83ba0992875c3e31a912ff61f883fd1e150b763718bfd21d618ec18282dca1d72ff418286e3016e1b548758467089618e42238441247e4be694d917525430ab4950523f860a4be28afc33f247d43ae5fe90eb0c5a0c140c9812722be405a875cbfd060a43ac3224e079cae381c10a8cf2a5df076480b48039c3633ac7118e271c4a387470a8e21080216bc2c3864d02f2176c402896110061e1c26d92dd8f161a0a837ce1d25ea41bc61a529b8a464a8c2a387910f2646447a88fcb14952ff63718093016e2ff497784670c7e18e422392f922ea4a6c96e92a11d4a06f40a084d50d1e314490e52f9819e4bde9569174a5df2ff437192ef05ba191480b805518694bbe31d90eb8d3e30d47e08ff89b2f11b472a4bfd8dc6024c05b86d50d361a945fe84670c7e111c6cb8c5725364b749508ea5037a050426a4c5785ee38746078c5725d9365e0678c49a55a45a4607cceb1c3e08547014bfd8d4a1a8434d86e301264bbc62482b7050a09f41408d9717e2325c1df8c0f17f62fcc5878bdd24ba2ff264bc46d192d3126322856d25e20334958835518924bdc7cf902721d54bde27c84f70aae134c1ed52f599d6388c7138e251c3e385c979c5af0a0d4bc696492ad22be4a22977c6a50dc614ec06780c50196308415b92ad22d2191496c857706aa40ec0d8805519fd4bb675283810eb21ddc2a385210a3e49dc57951ff8ba2175434f862d1f1a077c19491fea5d7178c00750cf890e433a972d2e5130e0a944c052e585560a7c4ca52cba31e1c8c3ef8fcaa56302c461a51e3855a45d670a91e319d53c167d683b90dde16741784d379a6e088c1128d569a6f34dc1138f0498af14cc0348c572392133c26a80cf22e94aa610682271d89489e689820f1aad482e6e18ceb006a385a8edc12d0775382670e8e09041e3982801c0a113753a96752895909c22b82752c4e709b6256a5d3c77f0d7514460588d708127024c899448b8a420d8419f86fa88ab013c5d342dd856e0726140921c833f0d4c16e40fb86a6031442787bb05de04dc24481c88127122c80182b11f223a94049863b079e01ac22a8451074211cc36a853f084603ec0cf41c9839204dc19180292401067e31d921c81f70ac41a986e308e60c1434d86a101f649949138fd3033e0dd40f492a881f70d4c0cd80c5109e3ecc17981c9026e03ec19385109f6707640f482511f66) (q (ReplayFast.packedGroup 6 0x72429d8287026218ec31f82b108be3e4436a86e30c6a0f2c08f8f050f3e16a423084290532310c74081d904b6079c67f85a51f8e063c1748967175e2ed41098d11199a10bc6874bb59aa2335406b8cdc975f34d4698842f19a1259e4b3822904223b2475f842d1d6d259e4b382151d623acc92e8eaa92cf3c0406d8dba8f3f3ab43cf8d570426344a3cfc22904223b121e5c45f1f2214ec2308509023e0a6462186a10d360c145a68f930b520f2c2d290f30ecf076464b45a59d4a169427284df09d6259a2d2c33f1eb636cc29083d988da1ca21e5cd0304b64ae2098c09303920a1c29d8c4306a60f645d783cb023e19d47dd8633160606b43b381e7025604c47aa907f064631a41348c1504bd0f2e1ec81c9012614ec5d7879f050e1b8c62183531e0a316c31981ad0b522ed423285090852367c68590650d5a19bc11b85a51a6e0f2c96284e509be0ab457043cb86a606b493b8db51cb23a2c6928d291a4e34b468f8b8500ae12e481783ca9d1705e410e82291dea3ba474584b903ce0ba44b18fc7031d39667698ed51a363b5c7668ecf1c132e1481783c69a6f34dc7788d2304523b426cfd203099e1a3c11b4bb58392024c29d8baf07b21e7c5da4cffa4060f5411b45a98ce616a262dc79f08be2ed67c88d0a975f310c1a986390ba2175434c869f0c5a11840d68509109f3e4c11b43d98126072414386a107b2047c95986330f8e15ce0988c1687b30c14352869b0d420bdc0e4879f01260a1c371853b0daa0f642338633169a213c2328509099e15cc0fc806d038d2d3622a83ba909f024c0e4879f050e3e441a983d90c6606b423383050d4a1a8417b86e30a76310c36a857324060f5411b85a983d2168a11bc57d046e48022b9c1fb244e3a941c087590eee151c290851f151e0d746d943d9860a1a9434d86a103921e7c04982870dc614ec621846108be191428484271f2217c47c9857303b215f41ec8e088ae7340c9138cfe850f14ec621835308e6481c2ec913308c2108c1e683d10a12109c214857321c60a1c31a8c5b0d42115442782f30d0a071a143c6450b820a1a2b9c6751b3e398a143c5f106a615cc8718fb5050e01342d445c18be20d4c350869b1f2645140ec81df03ba0a1c17992130262470a2b6c35325a112062908728852f35048758d5683f73ebc2b641c983920a5c29d80930cea1204310862703f63eec3d290711f8a17023d2c53b1cb107ee24086290c0e183c31082970dc607240fd92ad256633fa240c2970cea1b8c0e4853b0126047c31f863909023eec72c84650a1213ec2e0d2cd1699120633a853b0d364acc09984650a12398c26781cb1b3e41fc956806d19fd04ce9598f890522213208fc53b188619d4230845f0a1213ec2148e63095604cc08f87a520fe15ac5da41c9852e14ec04984730dc619d42ec8421079a0f446cf8e6308c2187431484730a7619d42ec8421079a0f446cf8e6308c2183c21183b110aa2ebc2e081c90cea0d5459f82f30902077c5ce4e638a1213ec2574d9f8256047c0b1907e852f024c29d82970c3a18cc230842708be18d431692370be6459c7c4859b10990a5e049853b1b3e0a5a72cd057038d36ce2368fc915e6139457c4d9fa46e365e0e582b698b7438c62d866f0ce615f400b8fb498b714ec5a64c49a55e1f9a610cb190a8d0c5614f8a4a85af0a941558a28852f0b5c14b86390dc6072c97b42d78dc60a5c0498c21062a41d416b43158a760c546244c5788521172610c297012614ec1aa8c211893175434f86211f1a310c15f91fe9843191483a8bf18b82342a5a6cf5508b30c8418b82ec852f14ec049923703960adc14b4329a55a17046074297852e024c29d9237039602c49569286852f14ec0cd809306aa1b8c35084590c5218fc15b8c4308c2117c5a6836f09f6143c2148f8900de0a5c7ba903b06520bcc8d381b888b30c1434d86a50d421b8c1aa853b0126072c5f8862708b214ec7aa832120fe108421191cd07a22d947db82f297e34ab41aa86450f4611cc23291db1f124bd42b64459a55a11b422c8d20924b4ab40fc92ed1c62316a426d2ad19fd15b66918ef1042a3a8a22cc07700f624948b9893284af130c1c04023804600540574137857e3fba049c257012618a409b8b6b08ae189c31084210516342c33a861d0c52114e95987c6826f1b8c0498629026e15b20d6c1d9247d04de12b809308b218a422b84530c1e189c30e86d5060a1a841459133035a2fc494192c9026e213460b4bf18a7e2fc2426c3bf10992fc60cd88030f8e146c191833103ba079c7b441ad833206b41ba8d9704aa489c6cf41ada3b60d4c0d6832304ca0b8c426c84d1c7e39542168e62909b489c90541ada3ea06641a9825504ca099c60b833103ba046c0d6912a90070d4c132884d04d11f1e1a991c08adb18841458d0a84af024c314860f0c421b8c14592ad181d072605892c68127024c0e4856d0c7e18cc12b8b6b1e4d0b768f891ec84af07242b6863f04ae18e4319835305ba47a40348d0a8ecf2c0c7d684b08adb024c12b867516d615b47e08ff08adb07242b682b1186915b604982570ada18b431a8fbb0f8e342a2b6c09304ae15b431d80b71f761f1c855456d8392024c16e8b6b25920d4c8f4801b015a30d2225c5050a1e116a0e4c2dd04ae02dc36a81c908ce18fc2258639088e) (ReplayFast.packedGroup 6 0x322e78d83f71e6531a61ee83bd18cb31946ac83e51e3531961f083ef1a89316e34c8c4918b6399c1f08e46976b2ed478d83df1e652ed61e183e7176921364268e9a94a3081410b8a511d45316e624869918ca394c2598c5a98cb312434c90af1e1e3ca46c483f3176a18bc2198f2c98b7399c72383f31cbd31262ea83dd0779310e12d8b64984305bc25d84ec982f096c6324bf18d321a7471c4bb59e2e0f847924baf9be238141038cec972f3b642478ecc96e3136c59c452586c214947a4915e969b14846249142960714542554a519d760f8475c498f9a3a0f8468f4967820612c24abc351252124a628484fb095504f609e916e924b46cc232484f8a423082426ce9707c23a523e3c51703711f0e18386e323711ee6009801100fe4a5a3d2c521067e0d842a387910f261e743f08f510eb6450c35d837d0cf2197c17b86ac8f47130c2a4449ba27a19a424d479f86863d8a309c0691f7917ee1b28b1c8b831f0c34145718a3245ea2b6c3512421046608c912c8473031c11c423b8c2608ea244c5292321115622a8ad909ce255a22ac4eb09ca256212fc33d04bd114e2908fc30a890f461b0835d14e50f3e2b485750be50f2e6a083f51aad0c3619f9012805f00bc2a24287850e237426d88d885d30c148d5428789be1394474425f8e3606a208bc117219d095629085230a3e286a0fdc59d1f69067e060830c823f0d7c5934093818244d2038cccf01b2035406e8cd280df1b8c03781fb00e2189c1744071823e01bc1a9809304aa0ba43198071032606440938123033e3fd2038c06f05d218cc239809304aa047c69b85fb00e247bc300825f16d60f2a12fc353035a3c142d4879f23c63a92038c353035a0e840388b6b1f7615b412f85c303d2006c67f83da80e30e841a981ad1e0a0a1c038425586a618e431687a3214a06b41d085bb0baa1a6434f884e823f01bc08f81fb812618a431f863b08be0ac47c88d6f04b6122209bc5050a1e118208fc09308aa1b8c0378353026e024c22f8633035a1e8c3dc811f060a1a843e3845303d20b8c7d6879f253e396c90541378126115418282550d4a0e8408f806f06a6024c36a86e30d423e2414881370c661f1c0d6845303d233fc2b881fa84ab1a941d0806f012611cc1e78423214a1704322411f8126115408f83050dc61a6c350809307a21e8c5b5806f0f721b5422f91ef0c0209543198b9716e24a7c17181331d4a0ab43d247a38c721e8a3dcc47308421e8e310845e87a301bc08f80930daa1b8c35283050d421a6c7c483d104aa1156313813684ab2dac8fa83bb03320a441ba82551a06489c97a43d187422dac23983d10f46108c30e84548f470e848fa8b6b06a611cc1e89077036e2e5c053903b0ad606b47da862d08451e7e30085331886367a099c53309a103ee07280e3198d01be07d81330326048c03780b10c7e024c2fd406f80de18a4174c093026d01be049845f0f3e03ec0998193032201bc82b86ad05d2405a037c19108be01bc1d081930246045c0938f590846438c7da80b1095215ac7df89288f3f024c31d81368c0314046f445c78b8e15f22b9c5230e321c1c7a68793038203742a340fb812603ec3138629026d03ee04980fb16d615cc31f879e8ae7180407dc6e30266024c36a80fb08ce11cc31f86330c7215cc3cfc0b10bf74a1c3dc8cd701be35722b9c1bd06aa1e8c2b984650a3a14cc2a38ea50f221e4c3f08f51237e197c3568679228617ec15585a5925613ac52845739f1248720deccf51b46036470e40fb812603ec2d2407180e2487207dc1330126429422f83a106aa1e7c36a8573037a171c07d479f8d321a7c7c991fe8ae741dc1aa81b7172e011422f92070bb2108c1e68fb50952159c34886ac86530d9c23141bda0ee06dc22f87a31c622e4c1ed41338dc61a94194811f0dc60c140de86a50d361a8417b80930ae6119c239863f0c664acc099929f0f4a4a8429185470f261e747a8875b25c6248c2758aba8c03024c5b585a5816235ba0dec11f0dc60c14352869b0d42024c36a857308ce11cc31f86270c6616947c491ef253e18047c482f70f3e1e9495085230a8e1e4c3ce8f510eb6213405892e30f72248c66b816f0379213617b8355172e31345b8919f09aa0d6c9558ea48f4b38847138e1f19d638947118e191bde15fc32685af0bb60e6482081d122611e7e1718b65172e4bd405887b91b3518067c482f7239224922d2c291255a213470e8b6525e915ce37186a50ae60ca63078629065115ce352809308be3e2407d44899c0e35fc06d8c8a839341ec26741379b6e4b3c66b80e51b41047e08f8629039218743138621012604dc24486750ae63eec58187a520e23f1496645738cea18a430e845388a64acc2b94489823e18a4307862117e2024c0e4811f026e18a41a9861d035a180430386270c4214ec350869b09123f1422e8b4d1f260e8c2d4857c89130e84049811f060a1a6c35081c9026e18a41a9861d035a188429d8b4d0b522e7415f92030912263c0e34571a44e169209bc62906a618740d686270c4214ec0cd913308460f4442a844f246604dc58181e9173a1ad415f82ef0946115209bc62906a618740d692330d3611541d881371739115622a835321c61f1c1328571182d0f2e966856c850f16a467f41e79a620f8c69941319df60f9477e411f8126))) (q (q (ReplayFast.packedGroup 6 0x16ac00081fd19820f1c59841fd80022fbc3158d0f0b5601640fe8e09198507f62d5850680730b7458f86370ba600e42838c788073167c5dd843316a5001e2d5838d17de000402c82f70452084c11282dd16462c5c59580070b3e2eec688400796460bdc599848f19122c2c83d86ac80030e3402080010b3e439c1c981f117e600e40038b9b044a2e6431b825b174a10cc5a0403980b20e345f7800107262fcc2d58c6b1936084c1128c2d189e0a0c6498b850f563f742538bb720f60f1464c400780b20e345f7800107262fcc2d5875d0ebe3f7400380390d2631f201cc3c518f5001e02c838d17de010400090d305862fcc3ae875f1fba1d8c387817720a6001c8314001871a2fcc5f7850b09fa12ac02080590b56322c0008c950072129c5e090b900022fbc02c85ab0a1613f42558c8b192a00e4253804118f2084c1128c4518c618dc1418cc1216607f4661403980b21da43b68f8b0f5e00e45d48c6718f2084c1128c4518c618dc1418cc1170a330a000c2ef000212ec26b869b00b216ac5f784a70ed23e2c28584fd0956319c58744d797de01642d584a70eda1ebc28583c30a0a050426886b50d661a442df84d70426083c63b8c4b170a18dc63a44d7985230b42478c8889770bbc28584fd095612ec5e7821317ad12ee0208bef00b2135c25d8bb100ba319c5c486eb0eb912ee02090b880030bbc5f7850b09fa12ac25d8001091e124c5db8b9f175a061466e400185de12ec5f78041071a1ab459e800109af42e45db4001897201642d987830f023e2c7ee84d7000240da2d9c5b315992cf685c8bc4959b010402c8b6d09d916ce0308bb1041e2ecc31f86a6897714141e18bef0a16133c2d584fd0956016425d84a70ed61e2c2d9848f15990bbe5f785ab00b2018c81f82ef094e1dac3c58b3d091e16ce64c864d0b652cf6020805916da1bc2177cbef191640fc031804100b20bbc85c8bc5176e123c59e8b6d82d2020259ec4b91f061bb2177d03f071a1ab20fec04100b20c7c19685b116da060417781f303da158c12d81fd167a10cc5bc4b6d96da32761408c12993731ac64882251a2532260b886f0990b322c2d590308ec31d845b94c6780820b8c0c38c39a43604ea1d7c0590b9d00ce5998b071f022dca001c5830c9a173c3d68f8b00660ebc0018b30986310cc5af4bad987230b2595cb310c6e2c6a587ccc51936335c5d64aed809643622e9cc7504522cc22c4c63717ed0e362ec838c878f2dd43af8fdd078d0e362c4863d0c7217442ca80590d6e1ad418f832703b215f42e9925100ee201c182838d11860ab463345d38b2a1adc19886b5063e07642be862f003209a40f845898c5e174c2c48b308ba70f0c28785050832188c95284648b132c8c2c48b0f0ba62cdc34c8b3a8ba72ccc59185950786016435b86b50a0a13f428581d90cf212ac59584cf091e12e457688e90ba615f2587cb2300b2439c5838b2b0d461a5458f8b3709723e1202ccc3100b22f8c58783ef17dd30c602c80411862493c3a28c85198e3292642c05918621d14020924f190a0f8c5f94c85998e323261cc21318d530c61ee8089190a017c282802100b21adc28786b503b230e46188ca50b2a32742be4c31990a01640318c310426327a61ccc8500c632241f68c9f042630e264fc05907ba13f42858cc719a20efc1c98c9e991332245f98c8500be0164287850519693226642805f0a0a01642878c8917e632762db846499130c9c1988c8500be018c14680210d6e1ad40ec857d0b2a07a462e8f4b2559321602083dd01091f163e28c8519420f7c6564c8587e60f8464e47c5990232141f38c8880b3340c02c8bdc8f6f1a0c2ed87b70f89344e31b8c4e9a1f18fc59d4d039a060ff41ee8d0e9a2310cc5804d0fa57e2c3a681cbf319ff07642ca83408b8f1adc35a83a10b8d0f1625c83c4800717940018b8299bb012c86f4cd787c62dca019c58307fa00ca1a0c6b70d6a0e841a04cd5808e096c7fc4cd198de0fb46364ccd8d1e133a663ccc707c60fb46444cc799420fe46404c978d6e1ad40ec839f0b4215f2645c5830b023252634c0632579319637183032471316e1a881b08b6712e42d9868298930b8c80a4bf19afe088410a8dec976b0d3c15a8390952f0d7c291872894a31d4c3ac884d8e0e3d443bb813f827e41f237ac53106d60e522f0c4b108fe12d425584f7224112d6030803f096916e66328cc71a99132e2dc8c4900221bd434c8bf11892132c021869d009e46a410882051a11132e6248017003217542dc83dd17e21a7434a86990bc2322c01f8041109a42047c4868909962e7411b90f30afa2944318808904764b245b082b694a30bc42588a51199a0fcc79b8ddd1d360b3424a8a9694a33bbc10b8df4909b2ed47928f0f07e63ca22f0cc4917e21a6431e8c5b008217847c4884d042e31a22f0cc4918b600f431e862f0082099c00b801917e21a642f08a51109931a67798eeb07c23b922f0c5d50b72188c31e862f17e21a7434c9081088e1a24148843f0afa1784191831b071a4ab475482051d1d316e31e8bf10d32319464b4c498baa1a6462d8c49191618f45f88c69192f325c6638f89199a0fec763820d1de5333675c820b1dc9331e78783fb1e51325e31e8bf10d323534697820b1f123462645cc8b1a8a35641f98d549917322c20083fb1e2d) (ReplayFast.packedGroup 6 0xe7c16e83eb07ee3c2a16ec3a1073e3c441f28f1e83ff07fc145912f0a2e403441141ff87420e7c16e854b03fe0f9a2a5c3a117c60f8c1ef85b717e50f9e1f382dd0a960e842bf85b7000d152e1d183a50a96153428943e785ba0e8472983e11ccd0b7616e83a1073e0f9a145c28b07420e7c2d985b70b8e38ec72083ed1c7d171e14585b30b6e171c1f083e31cc1171e14583a10b6616dc72683f91c9516de1d085b71c9218e472945b78b6e0f8473385b707c218e472a45b7873e391c31c8e3c8b670a2c1d0839f0afe0f9e71d83e71c7d15fe1f983df1c950fa61d0839f0afe38ec1f48e408aff0f7c1fa8e4c83fb07f41d0839f0afd16261fe91fc8aff15fc69e83e71a7d15fe1f983e11a8d07f61fd81fc8a0f07540eb873689af0d3463244bb87420e945f3428b851612ce2398002892b0e841d2884b17ce214a222c4f10a8d10663ba843685bb106416e839f0a9615345ee8bdb1ecd107e0818b5088330e7c71e43c7869a0e421e2c46700050ebe2ec841a871b0d841be433383ee2272177c5210a3e147423383a107460ccc47b428b871a237c236838d11be0e841d2828b0a8e147428f852111ba2f9c471428b873e1e4c3838f5105162d4483e81030cbe12c446c82ef0e0e3d445a8849520f90e361a581a100320e7c01380a10d9a02b439187df20fa197c1c688d90dc2361c1708d8e871b0e7c1d28b028667182c22d42ef873e38fa172d11d191d0b86247849121910b761cf8e4685173d44383839f20fa2d4432f8103092612c446c41fd87420e7c20083ef1e11063e2ec808480b3018c82d405386a2454a003c0071cc239541f48e4a807300e46e3848f1ba100e624984911c8500ce7308e1d044a38b2003c0071cae0fb4724400787fe0f9c726400180662fa40008745000e16840279204800f000400385a115da13f428584af21c1001e00090e30002325c3a282c300b212340038415082610240c78b1f18e631bc63c8c6d0b02014c01c8c7b0b8a0854614418f8002001c2098415192e063c2e28bf30452084c58b418f8002001c2098fbb0e8900e632690370f7a19aa01ac40d1f5900ce2338001192e00cc67f8038806700d4000874508ce438c7d6804f063e0cb40198421222a42cc8eb40358002438c3a285a1073e1adc28783330a0a13f40ec86571f7600ce00085a1009e13f42858cae800f3eb4000c007000200cc67f8c81006a10b46534035800233fc3168caa806700045f18033031e07640fe8c910b360bbc2e38035189d07f6003842f03b22fdc02a859b05de171c1c6418f8066001c65b8c8d00aa10bc5af4137850204da01ac20f185900ce5ee842d000f00045f48007006600d40c78ca5191a2cbc2598c30831f33fc59284190c4607f4654403580662fa40008035194a063c3528caa831f0004636863d0446314a01accff17e600ce019803517d1015e03090c4806b00045f1844517f500ce5f485cb031e00d401982dd17d2063c01980351a1e08a45eb403380ae00d42d380070bb6016414587ad0f563e2c3d88bd300660b841d78b23166610cc5b98b0105ca2c1a170c2e11f210ebe0198f8b000e016410a8c2d188a10cc5b98b4b172a0b9612d8c4880671ad4019428b800e15fc1d74035800200d4629863f195507f602085f50a1e1414492418f97d2015c01a8057044e083c7c48b1680af00045f140078002001c65386331955001e0ec8cff000e32dc2cd86370b8e317461e820d006a2cba003c589000d00d620792be800f0cc4193800717a6083c5e740079f323e42000c035000e000435b86b503b20f1402b85950b6e02342be8019219607cc30d8331063e1894134842d0c4a006427e8c6105ca0a2c620820d16621e647af8ff080af001c216842f00ae32dc02a8b5e80af015c0c783c480af001c216842f00b20bbc65b8b63177633542cf8b7f190a015a0c7c1fd00020f0c287850508ba00041e1828b071a011c1e38c25044e063c58b43c7808e00041e18215041e063c58d438d969e083c5a541fd885e001e00083c303fa32341c6800719210e361c683c587860004225438d871a178c0fe8c8d0b2a1adc19886b5063e07642db857d003207c41e2862504d10f160fe8c8d0b2a076435a86b70b6e15f400c81f303e20a2c616808d066213f45dd8c4f041a2c8c9428f5f10050e3600082e58786143c7e841fd80b216ac0fe8b7900ae1db43d782e5189e0bbc84e8c9085df1adc2cd825d0be50b9602c8225044e31ac59183931916173a0fec5cb00020f0c0fe8b23042a30b4145844a83fb01040c7c05f0836021202bc05720c500e62db844a806b00045f440078c36112a001c5d9184d00065f7838d0786016435a8001083e000c6468b2f00a6001c2cf90e7244a2e8c33b803502ea1244172818f0dda31cc65e821120f630f2003c38d000632340008b2f17de016465c848f16ea1d7c3b18fdd1f4e41046108cbd177a41ec61e821118e61a6c65f40038b5600045f7805900062c8c10a8227185a313c3158637192632445c287ab1fba41042538c9920f62eda001c0070b560e345f780010d6a00e400180338b3e439c17292250ced000e1c68bef000216ac00380390b060164001859b0c6e2bb401982270a0e318a001cbef071a00042d5800700720e6402c81fd00062ccc1138c628007123c2838b3b0d36000c59b41fd97de)) (q (ReplayFast.packedGroup 6 0xa8c43f43cf804e0a5c2b783690466328a0ffc5210d65009e0ff88b901a2009c1e784670dda148414588170667151c0f8d1490f2500ae0fe83e8804f15d43ee87770dc607fc45c87fb03e20f3c2338019004e02bc01583330a8d15d637181ff01a21fec0f883cf0032009c057802b1062172c45c84670a46151c3c883a1074611cc2ba848880570d4401580190e6e04ec62d4575917214742a387931ea207f42ba47fb8a320d440138c4c8fe70d9c59343c5878a38023ebc229043e34222a6c7d70a9a085c10d82031d5d15362a6820524451b0e37185d90d5d16261028e3683e30f3c18386e3222e18f42b4801903e200842398085202d15d67e5886487cb176432443cf83fe22e423685750742008400c839f0b120f3c7918f15010a1b0c1f28d528d87219400c8027015e362a2c4c7f30aea008400c86c3010a16223f9c5e3052e1fcc37186468fe700642b481f11bea00842ba80850fe515d614b85750ad217cc3718cba8fe70acc31d8fbd1aaa081c76146c38bda219214bc2970c4707fc45c45b788f6042c24d45798432080c10d8d148ae339f4743820d1a01153674f82091da50a5e307846d052e17d4231836510ed11260fe800307d323642738806874b1b8c02943299832047a14bc329052e000a194c29701a2238c2348e5f0c420fa212bc2ff04ad0c2e2368e5e852f03442338627052e11cc2db88e2852f0a5c23385f50f9621ec2314297852e189c315846701a217d41a688bf08c60d6c1c84297850e03442fa830b052e119c06885f5067e1f2c37688a105f60ca41be835d0c1e2222194c7531ea246fc89e865f111a23ba14bc8130a420d8414b86c886170c2c3fd42978fe60d141cf87e51ea244f435d880b0cbe0a5c258430b8c46189c194854d0c46189c23380d10bea0c2c23988e286171484231854706161e443c987e11ea21b0c35d867924e90ca61458329103215e444843298c4e00ac00c8329074a04d428c84490ae115e6315862708ce03442fa909f0a921e443f088bf22ca20ea1d2c3a510390ca6315862708ce03442fa8569005600642bc86770276226c41388c9213e0ca244dc10b0cd2377a2e3c5c7079121ee1b2860f10f5211e1ae837e865323bc1948846912b0004198831f055e0992446c519237921c61a8838a883b020420e486f823e3d3c641486b90d6201a1f4c3e907420e7c71e8e4907c6395a435c4e111b9215619e8a968b6f0e7c2db8e4690a70db4429458987420e7c2c4918b07c60fc469f48538db24552068c6d501a116261d0839f1e12162479040d18a7245e41d080210746009c068484b89860df2068c60b08ca2c14068483586c64a02415c6751771079e2ec88548263079c0988d3890530ea471e4803807237323dec5d9010d0e961cf83a52519079e0f383f107fa3be23d7c3e519ed1e0e7468e83041a341a3c0c33f22710dee1a2837b22791db67b0913c8ed314dc95b473786d6456a375c5d90c9516de1d08e530b6e0f8c73645c79f0e15222b8cc07180a3d9a1e2ccfb040e384a143c2870ba60ebe1d782c3228215bc2b48021003215e41cf83a5060e07cc1e2828b105615c447586770cd238d46fe8217040a078c7128e0f10d60abc7d043c5875e0c1c1e2836d0db245541c7834f0ad2006416181f3051638040f18816878b171c1d783450dd61bb429083c50a8e1e4c7a886bb0cbe1f0a376c28b10591bae1d785690586171c2bc83a5073e15c433b87c28caf050433c84d48b8f07f445444b38fa644f21d7c1fd0966171c0fe82870966230c44a834d060e15a409191610dc6455488b832117760baa177d1d1175d0a1e17783af03fa22548a0889d050e0cfc1d0839f0bb2106c23382ad17ea1e9454b887111422cd441a44958f260f9e7a8913c875f0a1c17c8bbe850f0bbc8a0839f074a1d4c7a883af050e22742b8913d11d50a1e1d787590eee1d4c7a882ef07ce0e948df865f203a0a1c28f88e9227a226a143c545050e151a1d7c7590eee0f9c145914103fa0e841cf8823105620a428f83af0a8d0bbe1f3828b22820e7c177882b1052147c32b87530eb23d443bb91bf0a8a197c26d8bb9104d0a1e1e28286875f119c1d743338a3a1484291851f09290bbe1f383a5167e0ccc376865f02460e7c37586b30a3e0bbc47480390a911bae375879c86670b0c8a083328ddb46fc3ef86eb8eb6195e1f3833f051645041cf83a5117220744588571115a136c1568bf522be404c43b88bf166a20ea1f3c33f05160f9c45f83611ede0e941cf881d0ae222b48a088b90ea21d4c32b8f51227a2232359c46d0a8d195e3f08f4d07420f9c182881d117e048c2909143235a19e441d84d502823cf21f5d1430cf20faa30dc5212285174e0fe84b31185172e7e5886e8b8f0a2c41145b9810a3a022d9c6770d6115fe18084828aa30da47f0454d873e15341f083ed1e3915361d0839f1e1e0fe4795454b8a6212ee28b855087bf13dc1c141fd87ba0064010808503f90b7677183e51dcd0a5e0158019073e0e9416e813a83fb0e841cf81fd052e0f7c31c85b887bf2ff41f7840507f63c3214bc1fd097618e414b83a1073e0f7c1f083ed1a8512ee1d0839f0b710b762558519026907f60fe82dc852f0e841cf829687d70e841d290b087cf14d425d43df9a7a0fe46a542dd87420e7c16e8d411a920f7c6a742dd8742) (ReplayFast.packedGroup 6 0x39b410d8e28853710f48db91648483183414741cf89ce1512018d111039e00c41b481db03b2217444588750536078c7478e8d070a1a7c2a641cf80620db40e788ba8127148c04941cf8062073c1b48874839f09041c385230dc600c41ad81cf07161b1c8b2864d0b5e17dc4458667222e1fdc3f58787049e4b721c5c7e51ea23f2c42e438780620dac41b4241a28222d2018c031063e0e4412081358d4a04d2120c031063e0e2a09ac1db0b9100c6018813503b607647ed801f002e1ef209ac7cd026a0e1c88b413590ba22b40ee81df066a07645e4824117a100c645680311172022c1a8834d026a076c0ec87830d46226a09ac135222e1fbc0ec88be826b197c00b802903b2445c09a88c31cee2162461c1d91bae09046ed48bf9c52090470048b9872200c60ed81dd03be076445c8031066922e61c381db03b20bba450c20f1a091e0e3c188a11d4e081c69548b19a36081c74f48ad83b2076c7ed8017003e22b44588e0301be081c18385d9010e33aa458c1db002e007c1018217043233a470283070f7922b60ec81db1fb6005c00f8ded1bf637bc106862d19ce176488b8086915307740ef834f035a4bac19a48a18432080c68b489d877a12b22a5c6e10a95226e5f88d7f1c16081c6fc489183b607647008e130412080c736863d1c510f9623b83e4911b0d8440ac8152279222603c8c0a90ff0be445248158fbe1d6c2b447ef90b21fbc083881481bf037c0ed81d910f737c470282031c2903ee05180a11029037e0ed81d9256a380a038cccf00e203ec66d80df1ac11c2607787090a8d21de14991b1089121ae00d801101591c7662a81be89e720ac7d682e884bf028412f41a5821206941d4871f0e3a1dd43be843709e61262432c35f054a3ffc049424f828a1384127484188da2a5a396d1c508be05042fa872c905311ac414483b8e1203ba411c3510a2e43d4411838290633d548fb841c905b121c0ac84d2904f138459c48238dea1fec5b44821867e44dc1bf481d8a421be637c913c90330f3409948178466029c063916290270c140c646df8a5e1b7c1b686ce8d9712bc51784aa8a6b14d4365480b86724962238c4710aa9201e1b08b1c834f05140d3480180fe01f401647fb811e011400147f39eaa0c5c0db44a19faa128433b40db9cba36ac06d8cf88007000c7ab47b980061ee23e8c00325ad1f160018f72846f000c11b47a3800639fa376c003252d1ad6001921882a7000c0a9462380063f1a301c00324e5174e00192088b97000c604459380063daa2c6c00321e515f60018b9c8adf000c6af451d80061632261c003133512d600190608897000c800444980063eaa197c003065d02d600180b4883b000c5ac434180064512196c0030c050bb600191a28253000c09442cf80063e5a166c0031fd90916001857c805b000c01642438a6a1f4211fc043081a0ef2017c521005d04de02183ba816702cc09b83a1043e2f5a0c0cf7716a902ce5f98c070c762fcc0598c07026e060434f84fd0a16090c2c984ab047e316463182cd1636313c24783fb155108fe000823f163e085c5894243800209140ed82cf048608fc58942cf83b647aa122c0030d6a1adc2e8857c847f000410c822318210606000831f065a0602059cbf3026e301c000831f065a02cc0c0c69f05d902ce603813717e609143d48003063e1ad40c080010d6e0cc427e862d0c7217542e88265068212d42be823f070600940594245980e1a64167418185861a7c122803f09fa142c34c82cf030203dc09d87a909550b360008c4b181a0b3463142cf8a16141426990810a1e188431c845a848b00041228c11183e0b3c5c84341945a21641a087c4848b3f7c16682d1173508fe000823f181a2d3c1228c6087d727045568f7b15e10e8e4bb89ed073f3dec5064243842e080c614413784860e8c5e98c070c7e090c09b8001179e08245e54243873e2fca09bc3eb180e04dc3148bd2826f0fac5e9844b026e3e4211fc001047e090c60e423f848208fc5b143eb873e2fcc1d1c21b074300045e5439f8d4a301a121c243168d0a5e18b838285170d7c19e81a90e0e15cc611428788fe12aa0d2c1090349095e5fa8f4f110907f600a902481a32954273892a8057303c0158cf7041a382a015c227041e33a2001c2870005009e155911e8043119c95740038c460a2c0fe80270006208c068882d0bb200aa001c003111a0082015c3a1073e006420d402184ae03442e5802b004e11242ec801988ce1e92001c65f01a2009c8df87d30fba1f843bb80030a4222fa001c02704ae07f41d0802100320e7c2a3846700061074435400388ce03440fe83eb0006238a013c2570516009c400882109c2139c06888cf119223548e7888d0a42224432f83450d761f4c3ee8f4d0eee0a5c2a34257804e095c2e94297852e0e841d1846708b614cc29d856e84af14740688813055a095c261465788da1e8a28ec2ad0915130e14b83a1074614721c6cb4909860e3228ec5450a921474233845a8b97204c27388ee8ad30ce42b445759e9a1f8479e8657228515be013880111aa21043f988ce8ad30bec1be438d867a0e321e7c0b7079d0fa61b482af1ef90f3e7068db0875f0dac5da4027875e009a0f3c2b5222d009e01386e3056a022c0108019010215bc01386e3056a0f3c7d08569060607cc90a81fd03ce))))) (q (q (q (ReplayFast.packedGroup 6 0x38671b80371c22013c67c80691ca216d402d80351c8a439c73a848f191209846f340698f8a43c42ca81d9210216ec901823680b7013c67c80351c8a0f7473283e11ca2016c95f8dfe80b700d47228e6507e6397401b8e1104060382027c219009e00de8668cf900d237fc11180691bfe05ac8668cf900b6374c83c82110d46379c3b18e651cea03cc387803680d3433467c827f1c4e03646d58069207109fe8668cf9209216c2111c21d1c6d05ae8668cf900b6374c0b590791bcd086606d8e36842300d472286a31cca2dd473a405b80b6036e3528e7880b7433402d80db219a33e471b822301c318f4713405ba19a33e471b805b0c2501b634f8e7880b72ffc600821d044637fc713804b2196493c13f82db1ec900d601a805b19f1013e1088e10806b00d40278e6b00da37fc86d8e370422384481c80690b62088c713406d809e39ac10c87b11c4d013e0708035009e399410a8e111f1239442d583dd0b420cac57690e300da38dc2468c891bcd0cae19582271c4d0cae01a804d17fe08a41108e37098637fa070c2211bfd013e01a804f1c6e03846ff8221041233e402c8e1081c31684576404f806a0134114821f042633e46ff8e1110aa16841df812b03e500d60708e6b00b633e401a8e511f120854708403580b633e40708e6b006a08a471b403581c239ac2d58dd31cca016c67c8405006a389c5ff82211bfe013c86e8e75092642ec10a8de71c2201b4261405b9cca016c6ff832b1ca2038473585ab07da161410f8e372062038473585ab0086129c44a432b8086103419543ed8086038473583dd07da3944195c0650109016e01a8e2705ce39bc2d08bbb1aea10c420940358f5237fc87180e11cd60cac43f84151cba00d47288e6507da16ac3d48dff0b42013c44583931cea16042e787ab1fba016c44ad0b91bcd21fe3d4887e91173eec0f9403586561ea401a8dfe86570cac67c47a981c2086c73544139cba10547d6432b81c2089c73540e18f62389c0708e51065633e444a888a81c31ec471380e11cba104c3d48fad19f2222e10c8dfe90ff3eb46ff40e190fe038423390a28f6318ec73c45b19b56305c0698d7481c31ec402f806919f238442d88dff041a038243fc6211cf11ec643f8dff0f6233e444580e19c4e305c6ba80e10c7a397244ac04f21a9222e3d88cf920720834708487f8b6238448248e2710fe086485a8cf890ff41247138417043233e22d8c5b10f63017c3e745b1840e33e22c1c22919f110be2178e36892310b472e442f843e37fc1738e6f050610546218e5d086235d2141ce6507ba39142178e510b560b8c70882831ce6124471b821f1bfe0b9c7378b850f5a1eac7c58fdd0eba129c6e980571bcd12461418e730b56124401f8dd30eba1d7c7ee85b1193a36aa248d0b3217205a40c38de70de212446e942e38b5608241098dff1c6e01041738393217239bc73a8de7091e1bc40b68dd308660b8c6ba825b216d10be1ee840f1cba10bc70882091bfe0b9c2168e6e885f01942c182831f2239cc13785a7085e173c6ba87ad0f561e647c587b10eba17f46e985db030e39bc71b8055043e37fa43cc5d524850c762f6831c90eb1aac26586b090bb0054008816290ab0104835484b8a420d8417f91b48f071e0c1e44803a312438c401483d8cea46e4279482d853221521f2c6e107c91cde1a687368227148c0894057807e015a3fec53710590a1e28a8286851b0c8c14647c58b2a4932162c34705891b160cd912a8c3b0d0c922458d982a40aa2bcc5330b1915461aa87c4846f15f411b452f800247ea125c3490495130e00090d687d32dac8ed4331860a4452197c1df09850a36198832e816b1b5405a42738ea215a2138c36d0db20a52120c2e916ca20aa056c84b0a89003e42e80ad04820d3c14c81ad10ea076c14c800f06d64994138861d079e222a138ce1304e236b2120c2ad015a082a007c5e3001e3dd40ed8bcf180e09cc30e852e84170a8c43c40ad90ba0ab4056820b03b6005c0ee81d9053209040d68267062e0d5c7f8828c8483076c0ee81d90532178c12088d107d2098c8e185510fa63d343f0829b0d8a20f22a8c1df03b21af435c83450cbe321c44743e9866e0d5c35e9257103d082e42e81db07d221fc4568894815b0ab442e801703b2009414c820b034215443fe85790e461f7c64785e3015a099a2bcc1dd03b21e6c1e480991eda223a2a8c1db002e07740ec834f0aa23fc4131420b90ba076c105860f07d1082e156885d05321ff440f8357035a082c0ed8017003e01dc04088a1040615e43528d189143076c0ec8d0919fa18b4450420b8416005c00f829901022152105c1db002e007c0ec820b042e088c0408cfc915b187460348a983b6384c0ec8e01040638a2445cda904e6366242ac1db03b215c410182191a19035e19e835f0a4621541bf80d71fc909060ed81dd0481063e0ec8017004a02ac6b381db1ad2007c10382091992063c6b9487f86d20abc454448186c2120242cc3430d9920de43f888a8fdf076c0ec8d791af608146be47eb855a0aa442f47cd9fae05548cd844709a91ef60ed81d911361a9417743898712384a120c37104811e0e3838793104d172636a8b148a5f07740ef8bf917f60cd21c5c6db16090e1e297917c861f076c0ec80df1fb61a94714414d902a0c3c0a643859c02) (q (ReplayFast.packedGroup 6 0x219202dd1132279015602a81d91c02076c709801f078a22441048e5f1cda18c43e78e71085a391a02ad141116a18fc31d81db0ecd01460a084d8808f076c0ec8571105a22c2014c06908fe14cc30780630052011c2ec863d0baa18c4230845f20ee08ec02886b5125243b4731405183b215ec00b81db0fa242bc17786a30955011e23f853300aa40840318051205a09b4014804700d2016a02cc6b500b1016e158860f00b618fc353867521d2226a02dc461084e016c3de80da80b71ad4046889a80ab014401480630562183c344869b00aa036c02d864080ab14cc03182b100a21a5c344804700d211cc31b823b00aa091404685a3076e226c042806504da4482046c06d256607b202ac1d9003e005c07040518c1e018c0148047056201a402a8689018e21e4358867521d2033423986370476023402886b4819b19042bb8578818f0154023847f0c7e1a4c22f90771ea612ac1e683d716ca01342dc4055808e11fc29984cf20423eec35786ad07ae18fc336867121d215e4028c0170b71011e23f8533008d00a603182b10566072c3078281019a09f41428055005201441d08bcf04122fca028c5d9016500a62b5801703be076423f80290bb202140288335077a0bbc35184b1095606bc16c835880a32f245e68207161900a60ec802900a22f22014c0170052077c0ec8335018e036c07983cd01c103ce23f8533099e44842ab869302ba2c248a7835881b715dc32040c7802e076423980e080ab018c142827d019a031c15882b300d211fc06d83cd00aa19b433a86b501f61adc11d80f30c6218d41ac81c9011202140948015008612b416084ff0669015606d8063050a09f406680c705620acc02c80550d6e159411d86310c6a1ac40588b43031e12c411f8b6503933804736822119f5063e09481d280db2d9402584b080ab018c0e580c7019a036c22883cd05020ac4034853300da40b43448245031e1684258804b00aa43ea0c7c28108fe063c142827d056604a405985d5039212ac2d184ff0c6a21e40e9c2d90611072625183b703a5063e2ea84b1076e0382036c4cd00da12c45b2818f0d5a18ec355418f84da226c31d83c481b7033406380630502072c034853324f2448403680db0d6a091425885d507620edc2d080e1810a226a06dc60f245208ea036c1291f3d018e307853300c611fc14880479f12011c890406988fe14cc1ea8ccc80c70334063806900da04a4307853301c2036c0c78063032601fc0948063031a064c26680430082178434986950709063e34b869d0d3612c432490c10055038606680c700d201b4094847f0a6640b426790211702011c01680e1030a05ae01586a51c5233ec1068e1281c3064c95f804309623f6c34f8e391c52085c700406d8a66036c034847f00da11cc223808924f23334015862f0baa08ec122406d8c1e038429980db02d601b41b486e31ee2454a0b5c0cd039611fc2998fad031e40b40b584d0831f409c7cf84b10cea434a0b5c3d500d21a2426680fb0962012c25a82bd249e449c83a40fb8ce219d411b90e881e711fc29981990a3201641678ffb20b212b421384cf199a1e3a036c60f01c2072c29980db011201b4813902d1fb61a74177406d8a6601b406dc47f1f123334628406d80d212d4063808908fe14cc03680031fb60bbc06d869d099d036e7ed82ef0d464354258406d857a0c2417740698396183c23f85330052007c00b81db23620a4418b8325064e01a4070808501b6057481684d108a2411c28c806c81c311fc29983cd2042176421091210aae192402b86931ea5036e2b58017003e02141de8b7d00db470c61a406983ba076423f85330882144c28c91c304c603ec0c7406382524b0c016405b88fe41dc8d2857880b314641678f5280ab0af425a40479f12072201bc6490bbe192a01ac0371cd600d4722804707f23992027c3df0729011e0238e6f00aa013c67c405580b6384401b8e6b17fe300411382290442389c71b80591bfd013e02780371cd600d402a8dff04360a0c7134055808e39bc02d8e11006e39ac5ff82e700aa166c02092d31c4e35d40f982251c6e14bc06a8c13051236aa02dc0371cd60854104820f19f237fc1738e26808f00dc73580351c8a011c7138227041e086c1128cf91c2237fc71b805b072639d4031804f006a39148368e7300d23944207849080d300dc73585a7006a39143cc8e6502d2061424786f11bcd011e0278035006e39ac0238e11042a01a2023c04f006a00dc73580471bfe0884034c28319f1011e0278069006a39145ff804680d300dc7358e37085e160a027c0351c8a00dc7358bff1802013c67c8227045208541108e271c6e38446ff80591cde011e2198d75008e096c71884c280b3166c12e8c2b03de004416f827a809f39940278e11006e39ac0368dff043e38dc02c8dd300d239442d580351c8a1d743af8fdd094e09b46f3406d809e31a47084069809e3e24708405b886635d2027c04f1bfe00dc735820f1c4e00d472292bf1ca20b8c732404f806e08247354037806e38440278dff01b61622027ce65009e33e4034805b1ba6436c070805709a9016e036805b006a39140798e371cea162c7c284b702d503ce0278cf900d2394402d80371c2200d4722839301e505ae0278cf9006e38440348e5100b600d472280e11ba601b4079c7611ce9) (ReplayFast.packedGroup 6 0xe62728397073a0e641cd865f0cd2124c01c8b8b1b921d242a084371b960264204916111250cde24680050aba15641cc8fcb0d7644f432f8493007237248718dc103ca1cc43d685cf1b9e0c76205871085070cfc24682830d7644f432f8493113e048c182880285070e5c1ce87d90fb61df43ba860910da0d5c141916103620e1444f4283872e0e6c04c814b88da10da004c00d00120d7c0a581be83cf0cdc42988f509b623b204ac32d012a0c741de84df03ce3e6c5b3904d01320a0c430886305c711b41e941e7863a0ef426f84db11ae11b40f382e307a717643d242e3918e3e6c171886083cf2d9c17186e303ce219a1dec4e10ff10e16081866909390c761cb8399063a2f7c5ec83bd07a6239c272838487a7203c1cb8bd916d63e6c44c886903ea078c5e343bd872e2f641cc8bdf09d60e1646d840908da2f9219bc8cd09b6231a18ec521073a0e6c3a4825d8f2207fa04ac0950a420e741cd825d036a3e6c826914f062e0cdc04c865f23321aec3e98749032e0e1212ec095065a22ac272825d02aa46641ad831d079a229a18ec521073a0e641cd84d50cf21b1c3f28bdf0e8109b6047818b1f4600f400b425d89ca148412e8123022e458404c826d060206340c9814102ae00f400b80a7063a0d9c0df431d872e20bc236831c84db3d7c27b84f9022e09b41de884284db1484360839d0736065c1b387410fca1c9c363867909a6050413643bda2c202640918385060a029c106819284bb148412e839d0736224c421913d032e44ea12ec521077a1e443e98547227a119c41983cd04b90ef61ce839907360ef21a0c4690a8d0256196834109d6025427388aa84f71b1c36486790bea09ea1dec749079a2f7a04ac521073a0e6c1de819706ce1d043f28094877b20e404888a6812b0ef436340918a6e2dac23f8519033202547a98383095a06cc3388317063e0ecc2508395012200b204ac53708fe047409783bf012a00b400b83d304890efe29b847f0a3206640e38f550fe600b4193905c85c717b417143418a420e5c1ce8399073611b40ff87910f261d243b98f5117b2300c5ef8be5086e3f2c204863301321fc47d6863f04cd0cb61a083250a420cb21dec679046d0d668fa808686830d0445e914106b2460c479435986b2460c61b8848876f1b8c15a909e876b055409188128237121c0ac811b21110e86302824286b3148c1ac4281872e0e6c140927a87270ac483a4283872e0e6c1414385872e0e6c141882e86570e5c1cd832b10c10dce1b7805d03890d661ce839b032e42a21a0c3250a3e0cb61ce839b17d642a2195c5ed08750c968a088b684170d441b5820a861f1b8c39b42ef86d607bc84842ed8a5a0b9e37090fe85cb101467d42e3872e0e6c21a8fca85bf145c2a742db8f92115c36942d9897a2d52167c37301990b0637790e50f8d04de71f813719e90af68728f46854f04540a94291867a0bec82f83c8851f028459682e505324922144c2ad16590a161e681331962471424284870c42113407d83b5010d0a0e7e585ed05031f6c3ba843a84ff1c1c3b2427d8a62145c2a941bf832e0e741cd84f50e5e06fa13dc3cd207a479a136cc5f037e0d7c4694261854a2cb212ec197073a0e6c294872d0e8202dc393843c848b14dc890417f80ee0bf40bf423f83fe08ee7c38858801f01a428c8199079a003a11bc0690a6614640cc847f099e4084007c3d701663fec2138429001d08a61cd839d0e81068e38d81a2844f139c89e849b0fba13bc3bb81ce844701ac3d342218a42148c50b4219854a1ca210bc33b090108460fb8aaa821b0d5c0db405980b20844481810d12c10846083810b137901664d0894102122aa2007c00f00b1083e00787fa841b003c400420b801e20c2104c00f1045000e00780028407003c3dc41df801e15420eec00f046d076e00787a283b3003c37641d3801e1ad20a9c00f02a507260078622835f003c30141ad801e174a09ac00f0b9504a6007859281f7003c2be40df801e15ba066c00f0a3902d600786c48157003c25a4087801e112a02ec00f0891015600780b4808f003c20e403b801e0d02018c00f065900b600782ec804b003c094401f801e091200bc02d001f01540e9813503a601540ed81d90a9a188401281d300aa076c0ee801f051e003c00b86e30199007e02a80ab001e037a00bc05503b607642a681d30d3e00c40128017003e011c7688e871d3e3b6c043841708222e5c1ee8ecd035e00ec02e9033206d02ae02a81db03b215340e9869f08b20da441b887a806301540ed81d90a9a1a640e9400f80aa003c104823d0061009602a8203004a072406f402580aa07641018025035a02ac1ab8355041502ae0128203002e077c05580fb00aa076410181ad0156082e42f87eb111e078c41b8e86815701540ed81d90406153405581d2835b01540ed81d9040615340e98031069e02ae31681ac804b080c012823d001e0154187402580aa005c012803110be02ac40f82a9013e1fba104c1c90415080e0e98055026907ce0d881b3062e07be27b839483a7015445441c9854e003a066c0cd114906be02a81db03b23a2475082051d9d05d625c8eea82db05b40ba8ce4831f0ce424040fb82463e72079ce6d0412384a070c2051d95036e7838eb504123a4a066c2ff0fed031e2368fc8811b11b424040638a46))) (q (q (ReplayFast.packedGroup 6 0x2ee0028ae906ca46740ff87910fc21b1c23684630bf217dc3cb87050f263d443bd88cb054601dc07780f1017602fc04c809d045a2b8475280c90d7217a421984970c9e11f48a340c9800a193433281f481870ac4119835706de066c2e68c2f0bde00c414988770192030c0ef9106873710a490642178556085a0efc4fd03bd0e1614581cd186e0e140e5839b055a2a0c0968a8e87372ba41ccc7650e0e1e4c0ff4385936e271c19581cb13310b2e304898c85172b4c14581cb03990a2e84381cd059624dc4b5836b0516241c1db9173124d0a2e290828b047e2512145c6e306060a2c4939197214e11bc32f91b912c50b2e16583b715aa11b429085470f261c1c3b289ac85970c3c37182cb06a2427c94a8e0108da397c31e8077196603ca165c30f070a11b429085470f261c1c165918f079228c2165c2cb13310e1654789c714b22adc14f834b231e027c117871f0e76078c123428b8dc60a2a165d173131909d6371909e81d303c413a80e885170ad41e341cd95a607341458bed039a0a2c16580e307090e5e3048a58870b073455f4325800a0d241b3854708c61e443c987e11ea22d545b786bd0c9a16bc2c385e70f410b2e503891714360cfc1b082cb05620ab417f884b104212047148e150bea178c23386a50c890b2e30489d685170a2c19282cb070a0cfc0318a6e870b148c53c80931e9a1e442a3836d88ce083a165c52306da0cfc30482ca86db291c0898a78864b0a2c503891713ca0a941ae882121322fd43ac877708da1524275820f08e6283a107c6d5041d0a2e12a836d05160c921c0c33f00c50c96574833f06490a2e18e8a7901c70cfc156884081af0a2c06b80d501c64a8a1b6ca0713ca286c195c33f011b0a940464325951e219457442cb944a219452341cd95a60b2c8ab82cb06560c944b581cd074a241a0e6c3670566492c493918f0ae60732192c3a515aa0acc192432b86560b2a19bcf790f250cae371910500a60caa196c36d0db2456a18ec25d11090b2e4fe831d059627f2195c97b13ae4264472432586ce1b8c8888e290ae626b41e48a98863b0c74843896a863b0c74291846d05b50c768438a8e85b703041b1807705462ca2165c28304bb3d3412e4283910a29ba140ce8f216e34ba139c9d7053e2792130c517229909163f091ba83df47d47af9161024613e405381c903de0c840808152846f1a1c0ee4229860a46ba10dc475041f406430586870c2a00ec0ee85d50c81080e14e878483eb2e0c2e041ed8dc61b0c2ec864b201219242df803a83cf19e432f86ac83cb0da43718f8e80db07b4874806c839b1b8c71441bf855e0c0c2414005800a06fc45e4005986e20e41928523000a06541ce839b069613d43a182290e461f743c981a92106151a0dfc0050696001419281bf0e4606a4290839d073646843c98547032a1d0c3ee9082838319e401c41bf800a0c940ca839d0736148427a41ab860a20f20b8c68f0d12007a0a5c47f24fd04a607d8128825b0d741304047835604bc1df820f008e01ac1224005a282001445b41118a6e00b40e6409586d60c1c10180cc800b001440d40918eee07fa01cd193172500d61eb8132801306d418b9198800b0cb404a80050072002401a84e709c223b413888e6806b2044404827109b6203a004c0390abe157404888110ffe202426d880f0d1a043c3f68523006a19fc3898008821f1a342e4409189ce138447688c711ce1a3404885c9108902461ce839b032e148c1af8749037e1d440b892e2807300e43fc84e1117a09c44574039872e00e408788110122203c26f81111009043e1cb84eb09c2043c04888db02231b5402a83b11c8d024629e80910d1a11fc16d84ce821f238404888f480732dac1ce839b0072214440888d3113e065c291835f0e9209ca01ccb6b00720e741cd8111032e148c3a48751021e1fe2088c7ed09c22122087c4e1119a226417d92e280731a3411b400d8a460cfc1af854706fe03740e0400580720cb404a812d16d6048c0a58169021e0b0c2af8397001a00142ac8dc71c86044425287bf0cd5052e1968095007204b48b0809916d623b40918355058605a41cb800d000a156432f821b17b2371c08884a50e66052c8df8b6f118e219c0f2836d1be6096c7a5414b872e0e741cd87d30fb61d243ba8541086d04b61cb81e70cbe052c47686d51c8e12a4096414b872e0e6c7cd8b67209a02640fa87db0eea052a0fad1bf16de21820f3c39d0736079c7cd8b67024a41348a784b1013207d414088cd0656234c28f84df0ee223043a483b1032e015441f4281850217b442d886d0daa39da0f3c397073223b444b86d51c8e394c8718e770dde10347c483c4821f438c18282f080730cb404a848d0072043c0f3421b80920f02087d183117900e619684db09ca02541cb82830072040c091810f1132224c34686d50bb2391c25486a6821f0e5c1ce8669227a1f5424e4039865a0254141833f09b613942468169072e0034002839d066e1f4c3ec87db0fbe1df43ba875b007212741c2810f025a390c18e90e31bfa0b2c10d8380825b0ef42ce812d1f6a0ee4328807f0092064c0d881b30d420c5c27b86ce877b0e5c36a8e46870b157c1cb855d0ab21c2c38687c10f5a19fc2e78035063a194409686931c8d04b62ce8fb5025a19da18ec3970732393c721831d1cd1) (ReplayFast.packedGroup 6 0x12c131444b87a2255440a8ad0888306b42068357096e110405491f50362012c22581cb039d112e1ab8263081111161848e38888306b402e844100ba103425b811b039f112c0e7832b14c5073e1b0852109ce073c40384530f261e742d78f510eb62fd4222444b865624b2224c33f0901111619f86bb0d7a199433085e510e607b2220c40d081310b41acc33906c211b40ff84810f3a0a943ad8569126906b65618441035a47d4549426384660ac413141ad88822a4c08dc53702360d640d68409064647dc166405d8a6e0dbc7aa839502b20172220c40d03fe1e4c7a88439a27a2af21f6c3ed1402103c290843913d60cfc1b0846d08770ab4394443986ae06d42178431855a10c221ac4950a8d10c61b08521068a0f62217ca05085b44f420ec77f03fd105e1eb84d482a3054400b441582a204540c6440fa3ea103a209c2cd0669104680281571961103e091811722c2029c00b8157102510361ab8519021a011c1c1440b927e25642368521227a016c3e984550fc209ee239827a88130e6c016435982360d621f6c3e107bd023e1f0919b02aa13543fe901f00d613e400b808f02190f7e8cc8321233605540628153054e45c2142c4730509007629186ff0125004600e801102750f6e01f8c38879f127c38a8888872f02c46c641c98532190a0c4c0a9002d05f603b82fd02f902ee05d818903920dce14c9118839306241568abe829f1b5430a90190c161a1c01d8642809f0dbc119835707c2013c1b9805d0392140c7aa404f829e045402742c186d60736371915483530d0c0d44189a28207341378189058223c41cb8a1917da0f0457e42c183120cfc1cb83cf04aa0b041ec43cf97da07321cbc1cb03990a4e36a91b8839b2b4c0c480bb05260f7c19f81cd072e09541ec4397867e07341bf87530e0e0e5c5f089ac872f0cfc0e6837f0eb21ddc91d8f9b108211b41e78a130a92048c36a84931ba90a4e61b83db05261d643bb81ff072d0f6e61b82930ea61c1c1f68be107b50fb614987531ea246fc19f8f9b08da120457c81ef0cd22ada1f0c35725150f7e19f81cd1042210484c43db8eb21ddc61b81ff138d0f3e4f886691425040605384f902a6072408041898176062455f82b322310c761a782cb860e4762147c2af0afd086e10d828e84b31a048c7425184a2096419a418981760b2c0c442eb89ee30fa165c30705960bac1e7831d151a271452b83d38eca425c14f431da10e0c721e7c34f056a48b418e8a8d138a286457e83bda43e1d9218ec46d063a07fc50d89c7151e0a2e05080c105150c763c887931e9a1c1c3b28999012625ea175c6e3060e2d9c1a89155222e0c8415a8249252a0bac5468ab514ae2bdc334900685d738e4700846d1cbe18f410f8e6c85971b8c18383af0ada02c43718d770146306a0c4cae714f211b40c48a07063a148c1b180c102262ba45948a47041e11cc03d8ada83132b9c53c9173148e0b2c0c489b685971d94383879303fe30dc57441899f362b841ab846d14f230dc574836503fe118c3c987970bea3d44382913d1546048c8b0830523ea0cbc175809904b603b40c483ce834b048c0c640bb834a02ec03883bd122e20341658937070e25ac1e3c2ad078314a41af833f104248ec1bf85e90bca1d443f0914322ca16bc32682bc877f028414543bd8c12249c1658b8f126d0b2e096914b120d069603881a505950af62fe87b505790b2e3048a3c834b01c405d81a505621b8463f42c186c20d7c50d41ed8d061e2c11141a580e202ec0d281ed0eca1c7c383873b0ea60b0436d84750c16406480d90770aae01ac2e1900d07b50b06160860914490b06152829f22be2962002c0050ded002e002800a857b00143a5428f800a1e22141c005170509ce0028560844700143c3421b800a1bca0f6c0bb00e2069437081ed201a0bb410d8a2515022a1c15585ed014611ac1d487790709086e152833f0c122fd44eb8a4d0ea61d5c06080791ea21c148ea41ed88ea09f416541a583da1b8410d82ed0dc211d41118a8f150e0d840d2828f0bb22a02111cbe10e0e1d4c152915f15a907b60f686e108ea0bb410d900d044609cc4cc8a8715020d5c160882884e72fd461d8272844725ec15e822284e70a9412b80c115e601e42604223942620a450741ed8dc211d413e89ac839b0d7c1ae89e480e325440e68abf017626b40f682b30dce092c058852d08ea183c1f286490c8e02242ea80710be6088c79c424b85660da4373823308ea183c32485d1194507b63b280a10e323d341de908703da0a0c56a41ed8eca1c8c3ef871f0e761b9c1a589e508ea0bb450981a5141e07b44eb8273049507b62ec82b50c9607b42f183030d7e19a44f843bd8dce14c41b58737176a43fc05881391ac6041c0848aae877319a4935439d88ee1baa14fc29f049708bc12541a5814211ac27481a4870b01e4936428b9e861e6a0fac5f50b7907368a580bb95a60a2c0e680bb12b60e1449b8b8f03e90e165fa87590eee30dc0ff896a83eb182449340bb839a02ec23681f485272fd48af8a8e83eb30dc156833f09022b5205dc28b039a02ec5c78a4703bf11b47e580c98bda028c3ed87dd0eea1ddc22284388177073461b828b14f20e140028ae906ca467446581ff08da1e443c984630fc23d442fb85f90d8e02ec55183450d7a1aec2f4866303e9)) (q (ReplayFast.packedGroup 6 0x151c076c79d0eb60366156915e81a70cfc23685210a8e12043c982a50e0e24cc4cb83c914c100661e884a508da10bc95587530eb21c1c3bb854909d6252442c8908800f003c07680190066460c003918d08da05742a387930f2e1c1c3b7822704ba139472a863f0c72387473080d31c96111c6d180d90752101a12ec3991369089e3b289ba800f460c113800708ce18e43d2400781220524299826708de1f2c12e85f5000e116c34c903c84cf02440a4852108da151c12e87910aea27e212ec5210a6639542a387910fc2186c33c8b810952050426384a6844f097411340338a660f3423985d92266106c03f8033056218a4208425d87d611b42728e550c7e0ab470e4227942e035c4e141eb8a8e10ec58c415d95b226cc7bd8a9e826f2b945538f7b137503b600c815d02aa0a14059800f0a7e146c076863f0c66189c25c813682f30e644d94137886e0a140cd853324f2135409981dd0d26180421c81eb04ce43942d140ed801e14fc28d801902ba055414280b3086e2e3c0cd81370a4205e4236804b0a8e0d943c887930f2e118c3f087050bea1b1c6588679203e00e423c8485016e10e401d81dd03d619146fa829901de03b47c8820718663b04215874082f311b43d2415d82aa10dc34c85d5203e12140ee414985ee0fa2048c0910eb104de007853f0a3600640aa8285016610dc5c7819b230614cc1f5846d094613942a4879d0eb604dc93c84d5238a32c401d81dd0d32031421c8629221607ac92a8266826f05546f58b8f0376460c09b8bc3158504de0b484b702923cc434c81371e5d05262ad8713029104de77f83d71fee084c75e40ff93d628141138912803314cc0078019079a11cc2ec91330836010c01080d581aa00ce8718fb50be200ca06ac629010232c4033845e806741d41338e7b08b9008623983cd0a660a1401680c518ad006600780332306035422a801904ba19e40d7869907d603fc29080212285035609c8dcd088a016431f86391c3a39840698e4b07ae111c6d181bd01aa47846b840d387c60fc409b4019801e00cc8c1853308aa09741f580d3086e134c242803b03ba175400c80ff872605e2069c25d00b204e429980d306b2133c07f815c86b304e402c8b8d0a7e146c059844306b1097627284eb12d2097448a435982720d620bcc455027205e41acc05908da372a0bcc4e509d6128c1ac89428067460c25b8b8f07ba1a6c34c8179088a18fc01943dd971e0f72222c1391b9a3954237805887bb066c05981390a6612dc29f851b02f2373402c846f1caa18e43138e6107ba111c22181c687bb1ff429984cf1c9618041f183f1010e38fc0218cf482f311540e7895509d60faa0adc47f10320f341ee8069091a12dc3b4815902b6399c0e58e531f42384c7f4876b1f4e13b4222817702f2375491e8cfa87fb12f41fe83e30f5d0ff672683fd19e112f671d8e4107e233ba25cc447233512d60ce915c8957010c026818a842b085467d44a983222d140c644a7894e139411085470f221e4c7a6870709522d745028be112f112a650b8f3d15c9129e56585210a8e1e445ae8977047e27b2252cadf150a04b44e044a393862b940968a8a81a721ac033806101a512760f585a288bb422c22e40d39b26337c0698d628937103c0d8449186ae0e0a247c5230e49003e8c1800e882311cc1e68410890713e4868447d8f9610ea230c2ad054629f2228c83b0a9111367818ec304263cd2010c0210fcd11061b0843b86ca29a2207c0a7081d10be21789548873021c2439059026510de1ea868f09a910d624284d2885f0bec54e42278216089a216c4e50a911096000826a881f02a4016440d8a16133a205c3650815102627d8096839f10240e743ed890a19721f4c36125550f0e1e69132874f1804099400d8fa61f743ef8f4d0eee1d6c0064219867208620a8c15702a106260538188810714cc0999023099d018e19f8063005224ea007c00f0106038c5614263807607742ea85a8835b16bc8df927b0c9a1eda041c00f01c6003c041846d0a46151c0a58790810706b400781ff0f223d343f0843d18be2d5405b867903da11b404141ed83fe1e443f091650bea2d542d786791e9a317c0a0843d016e1e5c3b787931ea212dc0f68262810705040d691f509aa020c1e684548107399c72a863f037a01940414263954224fc83483cd07862a7c1d48db883db0d1489e86bb0d7a23142c386630bca07b20d6c00f01c606b42078357036a003c2918aa715ca11b421a41ad801e06b40b4825d896e002e23681ff0f964a8c3c88793017a3d443f08b551e9a3cf48df927b0c9a161c00541ad801e0d5c0da8367081e148c12e81ad0126317c2a28b1d009605043c8867905621f8426a8f89053506b62078357036a097462f814103fe1e443c987e11ea22d5433c84d508722a8427283cd153d012e52f842d14ed003e00783ed00960174500411b83fe1e743ad92a722bd01761b0852108da0cfc21d400f87da012c50581ff0f263d443b9846d0332017423f851916d604344f58099068a1aec32f84ab074e10dc2128533001e01a47fd927903ba0ec4059405d88da244c502842f09ce27ac02e84731ca9017648983e9140601e41d4808919dd012e0d68441081a012c02e91f51539017602e811b1566299c4a48bf509ce195a025c40d06ae112c02e80a90362) (ReplayFast.packedGroup 6 0x1c06881ff02231e4c7a88fcb143d0346003820104e20e4c088815b02e245cc068415ba2e61692088c2010726007437180070a420d940ff87910f261f84383827b07360e841b5909f0ada397c31e80890222056a1d0d17325b50e6e3b29173131213ac47d439384020e263718e6686b3028c96f432d9f96276a18ace550c7e399a180cfcb14510b361e680518fc23d34299848918be2d54284805080430f340104031859a00c20cec19d24dd0a9e09082a6829b0bec0a641a586020692185c6e1237106ae36a81aa85cb13742db40d386be034a170c00701750a8636a83a0852b0d34196428580be1e62134c59d0941099e1af871c84cb0d2c528420188da0802131c35d06c20d7c4f4425f8fca1c9c5aa916518be10f433c85f5028202dc01c417188fe14cc1e684730bb2408493c841b076205c407d8f3884370eb41d5821a840b148c102425d9f9628da11ac6091451087e52592cb137508561508baa842700b41ca4201a306080400381e90a4208161998a368403001c10082ab054a287a100c4490c12460c0038a4083f70c5453e41ed9eaa0c8c20487f283d7480c339801e83d329f48b98a4a8043176401091328297148423e86c881ab1a6c2694007800e03540a5910481ab001c88d814b000e0ad48e4808b02120352088d1690221073e044802a8223483c08841a38cb2104a0c7c6b722d505e67d68b5b04c905de0a8881882d71f5c6ad4111a3a604420b2d25304d1010e02186b082bb3bb477083fb1a41010e20d80430841038671780e104264492070cdf9040a382a021c04303f5036e06d80e10426087c74240e181c23a720adc389042a39b20a5c6e3000d04fe0b28cdf19da05dc67a40338a1a00ca09bc7271e9a1c1c7a88791027d03e60ce80f8821f19c444e41098a66176423983cd0c92192c93c8607007503b680485b281ab02240b540679ffa019c20b40979c0202468e482051c2501fe94192c9027500ce285865b066900c600b8189012d003e11a839a801710141fc8d3e800f003c048800b000e460c014814a800f00c458280070122002c007920300d204dc03f8e6704c60c142ea83b1011239b4172803280df0d2c03740918062002c0038137060a399c22a8473061500ce0bc8ade806300c4019406f8fca21343f3403380de001c019812b0452480c03f4033800e01bc007810f060a00cc782406f800e01bc034810880df003c00380910bb214cc0378473079a03b420d804301a9024604880068293192432385d1007500c6003800f0b9a480c01882b1046614fc299802900de077428d8fd90d1e0f54206903d08ca12d4055413782b6480c0a4813682b719cc2ea86b082931a3c0ee41378d561abc33985d103b900ce2ec80ed031e17640768032821f480c1a9853304c610dc30383d5199a05540ab90050c0218cc31f91e88213480c037807f04c60ec404440ed879a01bc010c47320e60082048c08900dd012e1e68cb08017002c014804a80ff01a40ee404b8016001c901806904c607748e481e907620ba4044806f0789002e025807f0016001c1a982b101220cdc06b833d08da1b3405081ff0a8e152438f8a1709e20b8420c40d386c22802025c07f0016035c19e80070122034c00c89e906c2012a069c00b0ea61c1c5f04091a4060cf41a9868d0daa0a5429a83a106420c8c1ad85ff003e07a433990430f760bcc04c82f70206068a03fcb8f021e0f44025c00b001e0cf40258f7f0f39012e19e804b00fe1d4c7b7407f8e0e3d4479f846d0a92124c8df404b83fe128a005c00f0016460c07689b08017003c005846d03fe151c291918312fd002e0058007001e11b40ff854908da012c27385d9021e2424239908d060a055414291c90899012e08789c28017003c025846d0a8e1524291800a8097003c0ff810f1382034c4e14019854a211a005c97909ca25da003c04b005211fc0039183001e002c0ad80188097003c02580072306024409b825d0212399c272807f02f104260f680fe80ff0f3423985d90842106c03f90e31f6a38042b18d8101e50246007804b000e01748c181eb056231fa025c00f171e001c8c18091026e0974025810902aa10dc133836508da05e423184e5163a3ccc33c84d507ae111c6de820104ee3b1a084c25d0272102c6ea81090216267a048cb8f000e003c0ae81cf02aa10dc2908091029211b42a387910fc2186c33c901f0d5e12142ea81dc839f12dc0e7415da3060574251844b02aa0f9c3c9825f04cf0f342398819239644cc243807f010d097e1f580d388da10b2003c00f000e034c005c0292306002c0a5c47f0a66052c0ff87910f262d7438392e08297282c53e806388da0072005c06302d2063c014918303d60e648c1802903d612dc0a5800a831f00a429983cd08e61764208927908360ec407d414ba30600a40f5818f02961d4406c418f92de25dc23482a5031d002e005897083d707ac06b812d13d1018e014918300ba05740f5806307a2202a031c063123507ae4ce838112fd05760ae89a481a7001c069847f0052460c00780198032407c33c825f08da2b0c29081ea84bf097c29091430fce1ddc359425f87a226c40ae82f904bd05760968a6680330064236815d0a42151c3c987070eca269a0aecadf12be2a9c4dd84eb0b8d034e1e684730bb200841d9841a8033006429080d308de)))) (q (q (ReplayFast.packedGroup 6 0x90a11acfcb069217b411a4243800e421c12482430732091a124c00703de0322121d17312d9049e09380ba846b1f4c3ed87470e760ae485e824c824f044400c823500c6001c0938242848f276c965897e84874a643c287530eb23d443bb81ff065908d60318007253904de1a581368253275427289d2824f480c36a868d0542090c2ff81eb003e1754353411194ba02360468019022204a488d81ef024e148c11a82470482288c5458881064a429c237865f0f8629fa123c1ef024e08d412383991451091e0f78127046a148c3718305048e0d9c03786c70cf248d4355424783de049c11a8523232e429c237865f0f862a1211ac52303de06b44c041279396049c4b79197214e11bc32f87c313c107be1a68305024607341638c5a82530a54088c08d022208d4534812903de09cc0918a7314da11b40ff8b11105619d47318b570f4a1e4486a84888437086c24b42358032023408889dd14d206ac53681ef85c20cfc26d82ad202504460468111025229a41af830504ba08d2095c523035904a600c89dc8223090436a812914da29bc0888b7082530c141508857048617fc0f541278a42421c4f44019803204a40938a5d061e30dc53e812b03de091a095cc3714fa2884095824787322652095cc3714fa14842368355036a0ed453b80bb09b645fa093c12902560c3c093412b8252006400289308253091c09581290032446c54942478256091c1b58129039a1b8c058824922e6260a124c0a11aed091e094801922e628aa095c129003204ac113c005210e24fa0fdc36b10e104ae00c81290256079400c81290256089c0fd836b0a7647dc1ca80c90d0a058c0118c5a844f0064094812b0dc615b40fdc00512920e6447f412b800a24fa094cc37061e006414d8249025607ec17081a102522b945b887930e0e089a0fdc249149607ec1a3822f231e027c38f873b048e07841748ae5231e1c1c3c9830516e202ec853865f05e211640ed8fce8257006414d8399049104a61a9830502563d7433a8331235e42fc2798321057e11cc0944249861e269c182812322c20924197803d032509261aa830503de092214dc019061e0a0e002894a84ff1aa48658458832b11b48cb40f58a4209d204ec365045e0d1c0ca8b3908a600bc3c887930f3a17dc2f587470e0e141c04e80f51ec5049e002892c811b00144974055a31e249a00cc08d0032015402e812684ef11b42244127986e299a02ac12703de0154139c3d104e60a244ce4273860a0972093cc37046a0c141b081270556287a12ec2ad024f148491d882122be112432f85870ea211bc3f086c90c36176c33c85af0c9a17f444387b310fa0a0a00cc019018f031c170405580aa08a409382ce818f0a941ae80c68033097461b83771b8a00643ac8777174207fc51a425d986e0234195833f054a0d7412e83b50176147c1ec425d854a0d7419f80190ea61ce414f8b2d1321023661b833f000a24bc0468954849f0d7c19442459a6a34e41fa8d30845b08b4005c245001602fa122c3f307fe10046a1422d8796353a111c9d903c627ca0b6cdd902da36fc0b78ce0842b16fc00f421390ba403a074cfb101d108160aa819083af091414d4105867a04120eac1d503ae1d1a0f2c6e3075d05fe30685ad0d16328a0bdc5370425052e2989102829317542f8864a828745044a9411f81f60522082d24105f2417a081c8850e560a7a07fc7e9228503a6871826a817f3c4c79783fb1aa102761b285fb0e9a19ec33e809c81370bec19c8378800b032400280bf01d230dc36a86d117da0d6c07f87530eb23d443bb882701362e8451e40ff81fe209c12787931ea2079207fc33f06fe28f414e8a6e81d3032400280bf0176147c27085450f221e747a6875b023e186461b821513b902fe002846d0daa397c368847301122bfc03c8cfa800b001406480be81870cec19c8a34817f11b405d8b210f3a1d6c17f8bbe813b1ba4111409b9f962892002c277158609dc0ff87931ea209740648277233a09fc06480bb03a6138423681ff0f221e4c3cb87950fc21dec382871701fe27dc45180c314d2052c2fd85f70bf219ec0818abd08f611b42708077054603a4228809b013a02fc0a18105000a086c1398665092d050e23d849902f6050c10d4103845a026403b80e881ff032405d81ff0f2a1c5c27080ff15262e3c0ff87910fc211b45348205029503fe1ab80bb03a613844f580ff0a320e0c081817e84ff09dc1cc89a684ef032405d84e1071108162a287931ea20d1410242758a8a08ae13f8792840b1aec2a187950e2e1e5c39a8077054605fc17e870905a209dc1154201819202ea0f8c1f10a8907967e589ce83a70d9c12740d1856609d2064c0c90396034410081d31226001c304890a83a709c4064820101a2246c290800712160acc236919703ca23e2034c06903a5080606880070a4624840d6c46d0665034606891810191034606480d108da0e4a068c0d1000e1e4c7a8846d065a148410040d18a461acc2918007019209bc25b87910f261f847a880d108da08141cd861b035a1f2a068c791000e0acc068429b8fc23d3462f829b0282448a068c46d0fc23d3429180d107370ccc52043938a92151c27380290441080619989ce82b746048c640d185363e24028405b89ca016a064c46d000e0804068827102b60c040648a2882b7) (q (ReplayFast.packedGroup 6 0x197c33c8180812f025c0d28023060e1b0c3e186e30bb203b42cf81e910a6014c12491c901b507a604b81a50f861b8c01183070bb203b42cb80b1014636420f3d13d059a1f4a04bc1a500460c1c0f384db03d20d4405d86e300a638e494a809683d3004c0f384e509b6069418380230dc602ec13883eb074607a42598f4d0fc2317c5aa81410cf21aac35785d50cee194c83341e980460e644d041e7871206920c0c1810d75077e29186f883b30e7c4bb41a5834a077c51b41c18a3e148c50341ad8a46007419241a581c606920d5d18301750696304811882ff17d40e040ad8a4202b20bac3cd074d02b61b080ac82cf19a489e87d5093d056e38387930d65049e1b3836314f9046600989ce822f44f44d5409d88da0272046c7e50e4e1e4c046854481eb050413340b59e9a1f84046c2d918bd020e01189cd259625c2009cc370013004c04680090026020c05d853702aa40b430f846d0cf21104427400980260024046cb610175002600980830176002430f808d1322292c0968a28811b020c00980bb0c3e0024046918f0e461f7c10f812d060102560928519203a12b4338904a80270254041904d1c6206d418c8119063e0c5c092851916ce14ec0e580b51eaa004c024803d03b212c4351866d0ce21a8434b92ad056e03ec0ba84470c910256236851f02b602541cc80c3804628d404ec23b0a8d02560ad89910186008c4c18083060e1b8c1a280950139030e0118983130e0ce41568480813b262428f84df10ea08742a1408da2e62672041cc370106072c0468521013a45cc51d409d835a288a046ca5522e62a2a041c08d0396027405d8083002b466c0aa83df002a048413681f2813b006426d881c811b023404e8b610c3e07a204ec0bb0a3e136c0e586f90031023601180c3011a02ec8cc861f06b6006416b809c811b072c26d851f07a2008c06182d70df5020e61b8083011a045c5b081cb003208fc07a8ae4822f023404181cb003208fc57c8a550a3e065207aca551e8a2a2a046c9ab0107020c0e58f7b0031020e04681cb0032020c5b089bb130e207427289b308da028c2398021072d020e0e5801901ea020c40e40f5938e034e24a8b70811b072c00c808d06720ddc972809d8eda0dfa046c35d06c22672041c4db017501be002891080470274041806f058606fc1828023024e147c00c808d253203d40f884df09b606ac5028a0d06ba034a07ac2c300460064037809d2532020c0df8305024e147c04680f50a8a2dc412084df140a285c506835d0a4a48ec2ec81e681eb1e743ad820313ed027614a81bf04820b0c0118127013a136c26f808300de00640df8a0d03de1f0c91a8978813b06fc0f782c30046049c28f85450f261c1c041806f0032023412e809d12e5020e03782c30046049c28f8019011a06fc04189d125320d7407a89db067e1bec26d81ab13a903d6161802300de006404189d1253209da041c06f0586008c00c8083052a276a041c06f058606fc0118127003209040f789d512da136c07a406f858606fc037812306aa008c0468363032e0c14041822f22c2026411a40d3a476197c149406f81060b0c0118127011a06fc06984db048201bc4d540d38586008c0cf808c81070b0c011808d024e06fc120817f033d01be12c8bd4804706fc12081cb0046020c0b3806f0176034c5b889fa81a72fb43ce875b01a501be04181670396008c0df806f0246045c06987531ea211b410b832c82cf072c01189ce8107072c01181bf00de07bc4e88083140e056e28f81ac8107008c0e581bf00de07bc4e8815b0359012e36a9178804704ac0118bed00ba2902011c023037e01bc091830503de045c51b81671476290400684e5237e28e430783cd0106197c239804b0992221a0b3c5230a8a1e743ad80d91481008e03781cb037e28dc0918c5b1c62008c0b381a482ff136c51d413586961c1c7a88c471ec504a61b886d502fd045e18292030d1a3cec30b8611026a07ac2c886ac80df04a4037824309ae045c1418986822f148c13a406f825206fc121806f1316136c272898d1312045c1e68239226501be06b806f230202ec26d9157148901be06b852309ae291452584db09ca01bc1b380bb04f6290a121c12b0253090c26b81288487135c0e58bed048618244ba4243a31e1c1c3a980d3231a06b2069c2ab01a6447a094c1cb048606fc18289d512da04a44e884db069602ec12a89db0a420d8413292a106fd0956901868d04aa3cea121c1cb048625b426b89750556122c5f6897e8487090c04f851084ab175c09a42438396273a11cc20d016208e210ec65f174d05ae10e816b1a75087610e90c31d25087610e87d71d3906fe12182c3011609540df82e1000a09fc5b5894f09b6252c4888283855a0c3213fc2550586022c0df80050486244448080d712950956161808b17da0b0c04584d7000a095413f84df12962534171895484ff03244a842558192090c12a80050a8a09363c98f51049909ce18a8e1c84bb25fc8c789da849b3f2c4904055819201544834247800a0ccc49540418082369a0bacef302ea3bda121c2c30396022e0028243024e044400c82950dc60c0c1a684b701160e3c15a8247064219d47198f8d04fe09262b385630d21091e4a78b710f223d340498910848704441418381000a006448841278176049c00c811100c6) (ReplayFast.packedGroup 6 0x12fc7f58b770e922af432f85dd0435016e071801300120c7400e8ac280330be4056400d85c2004a004c00500c6003400e801905c2001c00489368033147c037800d003208fc02d8063132501be02d80630119016e002800d00b624bc031c005001a01bc00c823f00c6020c480406380c6446c009406380de1484006801900c6020c037800d003208fc4d34091847e26d2041c00d010601bc02d81ff076e0932041c00d00b601bc00c852100c6252a037c005001a00640378007012202ec28f809d0106018e2368062813b003437181008127007400380bb0a3e025c4e14091803a001c48481290139020e00e89bb2006056c0d4406f801a01bc09b8019003a001c094846d00c6091c1db895e80df003400c801d000e02ec28f80d312d211b403182c115c9018e1ae8218801b0034031806f000a2432037c063001a00744f4811100de08fc4b7406f801a018c088801305c2034c4f1801d13d22d9c08d89de80c70034031806f01060324049801d0121032600288f88127001411f890e80df018c006806f073225ca037c01305c2147c031800d003a025c4bf4063801a01bc03183650a420034009835701261464092812701920a945fa923b08921d4432f84670fc212bc73186c90a0207d2064cb6713ed024e00982e1002627ec5b8879d0eb62fd488d89f680c7003400e80630123001448d4063801a007400982e100c6285c5b38a0b08da098c1528fc880c7004c170800d003a2dc43ce875b17ea446c505400d801a0244031814f0126044400e899d0f0624ea048c00d00260b84031811101220d9c06440918a46023600e80971339012e291808c801b0034031804b029e02440888523003a24ec27081450a8a1e5438b817c81230d9c06481108097044400e801316ce0b84048804b019307fc017c3450a46065c3c887930fc202d40ea8f510d921b1c01786bb0cfa19ec063c5db0cce0af2025c01d16ce044453e834508c22102006c005000e02ec03181110096004c88d8111018e0d9c064888114ee11b4006927b237e118c42785e90bca198c2d782bc8193034c08840c7803a018c08880d31515024e0028111047e23f2025c0d31269007602580c717da024c19f801d026a008a049c04b022200740119087037e0b8428f86d50d661e447a68093012e25d409180cc803b012c00e80c7966a006200ecbed00960444064804b0222031c00e40c9800a044a00ec01d0096089a00ec0130c32004c0258111003a0cfc09a401d8026012c84389eb06da0072025c005186e04ac19c804b026a004c0b580c8826b1b5480c86870c2a182c107803b03ba04d423385d503922a5a0b5c0d7120104ae8c180bb0daa1b445f690870256004c1078e6708e6137c57f414f800e02ea09bcf9b002503260028609019104d6170851f0c321b5484386d1041e0d6c23392a70e51012e003804b06721b5405d851f17da1b441ad81350026147c002891d07b104d636a90190d0e1b441ad86150c16083c01d81dd08ce17540e48728809730dc025405b8036004a025c0070176012c02d8bed210e04ae002891300c624c202dc519002604941ab81b90daa083c36890190c2a11cc57f86870996137c0ee814f1bba19c412d8f3705a23a6a025d087000a001c0e086b30f263d4402580131245012e29c9087000e070405d846d0096083c239805b01a6007450240c98026242a003c0c9000e004a089c0230026247c089890e82030ebc00940cd8f261ce414f89d10452406430a82368037033408a82a70256006c0c440cd87c203341908357036204041c1412b8a76048408a82a7010e07b2094c51f0a4225aa093c519252503b61a182c303c21d144b380ec82330ce417c8b8681e70adc32440ed85a61e7a074c0b702fd036e27b81b6812b0254826405b94ea016c53b40c3890e05da04fd0e501d10006000825081230d7c093408b82222992036c23d00d9020e161808a800b05a4002407d833610e2009c08300da0694009809116ce01f4291809788da08ac2a3408380da0694009809116ce01f4291802313060d1423685470f263d4435d865f060e1b8c3e18875131101f68438023139a25b411f89da80db04ac0d28091012e020c011806d060e1b8c2ec86c303c6036c0b58e931d3a171403e82251f420acc7474083834a02445b380130105025e04b90870349025e0d291190046024403681a516ce004c3718307012e0a6415980c312ee28444f0809f03c6443411782c51d25030e0d286e3060e21d432f80c30fba2dba061c1a501222d9c00987210eee030c1a0409792e227d404b89ec8187148412e409788de14848cb4091812e28ec04b80ed034a030c1a88023060e1b8c16592951c72380407984db012202ea079c19f143d030e0d280c301e6139426d80bb04e204647bd81e7131104667bd899081e7077c061c523034a008c4c18137012604441b482cb05660c6c07985450a8e2dc409a84671462421c12f80c281e71e4416a81291469030e4c8846d018503b608c8097812e069401180ed06a2214c0c086e305964a5470081d1032a06b4233846f03c62aa48e385d901e506560f18ab28303025c00989fa81db025c0d2801300460604291819501da421c4e140ed869220943718307035a11bc4de80ed237106064f78979231e429c383865f210e1e4c3e182210a8e11bc0ec40ed8d86))) (q (q (ReplayFast.packedGroup 6 0x26e2048c0051391023e00289a2811b001453d4085800a2baa041c005152101ce0028a5a80df001457a406d800a2aaa034c0691ea501ae28b8f5f001d01760028e2d19da378c0c8816f0285014600289ae809f00144df8f7b15dd006e0028a3e801f003405d8199001e1464034914e801f0014013800d0176006c00780151411008e00680bb2336008c8cc401b804e003405d801b001e460c0028a49154a2b8c57580a30bda040c1dc8a7b0fa61f6c3078f4d0eea317c21e8fa5028202dc0ba8adc804f009c006800f0175009e00680bb002a460c00680bb004e11fc0b88094804f006c00680bb0332001450e853300de009c036806b0ea21d4c23384731e9a3d44059806700ba014421e8b5d055610fc262806309f209cc0eb863f1cda1a9c917865f04d2013c1fc8e4680bb001402e4069831e01a2037c0050c122762013c005004e28fa036c5330ea21d4c7a687e11ea2019c0288b5522ca10f45ae84c701d101ae8c18533067e17442ea82ad06fe1d443a98f4d0fc23d44033805116aa459421e8b5d098e19e42fa80b700c6121401c828d003e18bc6d24067800a2ae489e8afa80bb28cc89e8a5280ab0014519837b14a5013e002804f149d002e116800b00aa02fc1fb8f1880ab100c0af4035800a163a019c005044500c6002927c8037446c000c001001a02ec00d82b1035e0f8440b80310d361a749304031801a02ec0a88415032202ac00b80650c1e0e9a00dc00d017600041f088171702054420b80168003006c00680bb0002003e29582de8003003405d80310d1a0dd40d786890d1e0f841ab81b50332077400792830cb200d40ab831100660eec0004035a5063f4c037400f801a02ec01883e106ae003c0a8805d20ca01541c1818b09f200d40bb808480ab01540c3807280bb00141f0800d0176003c0a88031031a064402a8065006a48bc8e2860100ba189c90b8edc80630f8400680bb06ae066404780312506019c035810d03623f4c27e84830306460c1ba806c8063003405d83e106ae003c0a884d52326120c1c183d7006101be7fe8425034500062ea869b0d2e496c00085a2806720641e691331fc600ca036c3350caa1aac356924f20a101ae0ab806b09a9018e00280c111060f04548405d874e18ac8e2405586ae066409081150062143c0d1403182420454018400da2960032027c2ab0f010036006804f06d20732027c019001a013c02a405b800a27fa02ac0052309013e002804f13fe001430c826f11660f1c56b400da2960032025c00503ed0036006802f800a07dc00ec00515350036006854b0039008e18b8c3e803b0014538801d000a45cc51f401d803600368a58005003a00344f38f9b22e6276200ec005001a00747e68a1513ce19a415282f90f01003600680230dc2403425d8501012900361a2801d00460034130835f032e0ab41bf87510ea607547a8913d07822a2a011c009003a149c1a28864803b452c00c8b672236446414c8005003a19a4567401d801200148038a3e803300145604013854a0d7460c8bd4801b149c4324009800a29c2003cad7000b00240e58005037e008c004828f06a6001c158800d00263de43a980d913ed004e006802f12e500360028023037e0024147802f0562001c006835300963de402e89a6800f00740038a01000a06fc0118009051e007406b8ac2800f00140df800900460a3c017801d12fe038c4dd4005800a0e6400c40058026001c00e80051291006600c80138012004c18e8055073201540048013000e007455380d7171e27d202ac00900260c74003802f003a269402e899e8033001c017800511fd001e00c8007047e00140178900803301bc003c007001a147c04b4007800e004c004831d001a137c02d8345005e006421889b2803317640098009056211cc83a85e3083a1af2003c00700c6020c29080550a8a1e4c38383c900da00648c7892080db14842a287930e0e0f24189838d1295015604185210a8a1e4c3838055000e020c031802f1202074c03689728107001c031806f80b6080400e878312a9018e031800d16721e4c383879f1ea20c4c30e907d0cbe0b240768df680c7003428f8009002608cc017805b00c60da4157834f0a8a1e4416a912912e5018e02d800d0a3e00bc2a2879d0eb601bc4d3401980120064170405b805e00744d84019855e0d3c19b8b38800f001c05d805b00c60ce400c4063801200bc00380bb0a3e15143c9805b0106004c7a88063069e0abc7bc81168107001c05d8005005e034c11f890480c7001c05d805b005e034c048405b805e034c0494055800a00bc00682e100a900be002805b037e24f4031802f0672016c004826f000e02ec3fa846d03fe1f2c5a687930cfa19ec7a886bb018e1af2017c46d00c6148402d85470402018c02d800904de252c068891106ce00ba037c361023101b60e5800880c700744aa805b80b6018c02e80090026013c18e89f680c7016c0048013009e0074500405b832e003428f800900da09bc02d836700c611b43e58b4d2546151c03785af0cf602e43c88f4d18be051c25f87490bba17f43d982bb04620cfc3a3406f801a0d9c28f800904de00bc2a3406380260024158800d00b6012c3bd8367032e147c119826f063a228c23681ff091e213c2318791005e02f405c867d0cf63d3405a82d51526317c1908305028e) (ReplayFast.packedGroup 6 0xec008835703720c9c2878030804b00548e68025016600b2018c011007614dc022840f033a037a012c04b0076000c61b8015000a14648e6806f00f213ec29b8031006a02e40568025067e0ea4274846b22be01343ab80ef0ede02dc8a88406806b0054002803b0a32012c0018c37239a01bc01882fb01a6042c1d484e90cd20f3a018c04b0076000c00a8005186e473403780b501a2042c1d484e902cd007e03e801f06c20d74041402d802200ec0188047005a06ca00fc01f011602e409a80be803f01f401a809b05f61d4c01f87390216007a016c19b0a6e144c214802d009200548e692710076004414b8005186e000c0258f5520b212b4267813f00de1a741fe402d802200ec057802d03720c6418b917101bd011e00884910075010e04480968063004401d8509090e010c0188357008a06e40439187031100c62338015000a012c01d8003186e473423f806f00f200d403e803101de02dc30084c7008d00c6018804d8e0a1d5c3818f5106fe0d840334047802a001401d8003239a00d400883d7088e071418b81b923c20adc0b640438076000c00a91cd090e142400890a523ca021c2638043008b0d5c9334043800a00d415b808902d9004601d8003009600541848010807f01f401883790ea61d5439c87171112007e066829f01290046022801f06de00fc7c880150096011c0088043209e0c8c18b803b0006342c08b82b7013e001406c8079048a18fc69d4045803e005401d804b008e010c0228043002a00ec001811700960c240238011209e0172022c011209e0dbc934800302b200b40e18fb9008a001406c8079017a0c2408a81170c7a346a01fc0150096007c18b803b007e070c09984f9025201140db403f8076007c00a804b008e0044021904f007e000c184836f022a045c18b926920fe00b402281b71b5e18948f7403f802a012c02380430022413c37783fd01b1007e00a91cd003e005402580470076000c055806d018e053406b401f809e013401f803b000614dc054927907fa17442ea801f01f6109c2328f39019e18f408a81268153013c01f80a900f6030c2358d4e818700ec001804f007e013400a80a90016012c02280bd019e045406183f302ba334c31884331aa5030e027804d007e33ba05ec309022e36146c183f3080234c2054c537088e3d5204bc309022e04c203ec08d01a204d404b406f80da031c06b888d00dd013e00a804b008e49a40bd4047807614dc097811d010e146402387f2808700548e6403b809e0054002803b068a014406991cd0052036400482a30085013e01d8f7b00a100ee01d804b011e4b2c05f8b8f0546022a021c6cd014202a201dc04b011e005405e834b0d9a028438f8705239a0e14091402581160a9405a40218142028c4c2401d97c2014200ad19b003a05540c8818d007e03140a980c303b6032c0128015027900765b0861f060a055429b8021205a120c3e6801523320d6c08a801900a2007408280d280431a6c0aa919b004244042aa84f9088e04ca010d19b0d3600ec2238457002a1a7434d83050c3e2d8401080f28077187c5b08115008625f2010c53702aa10dc01d919b233203141908317064604dc8cd80cb018a0094010813d23364664190853702aa10dc01d82050086111c22b804f0baa1a7435183ed03b9013e102919b018a032c012802123320c9c0aa85370c82035402784f9001612ac03e4043a3320c9c8cd853702aa10dc01d84d5026649e434e869709f2077403e84ab093900862ec83cd004211cc0218187226504de0c59171041a4a94136826a826b028c2f6874f053d047e0a4811e824b438c1798599024904ae27d909281ff0d8407f412988fe121c09d4127824e263c691412785ba0fec1f78ede821f149c5ea88350e4e01d4383841f032503f607e801b201a043c4e986e1130a041c161816901620d646b18d710272138c8ac89d6821f403437082c302d2049c28a90ff22b2140405d8145025207f4365900f021d04a6058898501423592093c985058605a409c8a3b020e403451c84e91b9903f600d853105ce0b0c0b48139130a041c05880a11ac503e6372873681ef0acc00440dba43648f2054cf41070900ae01f803d18b5000e371835100062d84002853704160dac8fb820923e6473403b8d5901b213a40694003817600348568c15005603e41a8853b0b1a000c0d8402b817600341b583510056217405480db072900ae05d800d039642b460a8351005603dc001812701b500ae0158c5a81f302ec006836b06a2217484782eb0729000e1b5923700060e52015c0a706d602a40bd80bb001a424417784f723ee058c07c8253213e07ec05d800d0d4a07e490d802a81f30dac1a8819901f248dc1ca80fd00060cd427e909081f30dac1a884f70a0a03e4848412786d647e40c44125809a3ed201dc1af086a00ea027c04f00d900160028142824700141084121800a3ea208dc005245d04660029246822f001482a4115800a485a089c00523b904460028c708207001448c4101800a289a076c00513cd03a6002893881c7001444140d9800a2b2206bc00515dd034e0028ace81a3001457140cd800a2a22064c00512b9031e0028adc817f001451940bd800a251a05cc005156102d60028aa4815b001455c40ab800a259204ec00513b1025e0028a48812b00145294093800a)) (q (ReplayFast.packedGroup 6 0x8e1df80c1004a038c02a808c802711d400d801300430084011802700360ada013c4750042008c03684730112009a011c02108ea002423a80c103760044089847301120014025804d08ce008c05682fd054603bc3828757004e010415a8084804f013c0024023800a119c29482da804311d400280210092012c0288473009a022466f804501423322010c3a508ea0014003801880232fb4008401380ce00fc010401188ea010c025846700220ddc1af802700a200ec0118005230602ec004810f05ee004a013c01106ee012c0138029018200f2014c01106ee012c013847308ce00a40024011809611cc23380570022023400780c1019200a602680ef0e023d340144057a10e0144233828b011900f601e80e88087421c08a403d800e0232014cb7b0355008e0288291005d004636e801b2141000600180110052000428b802280530044001803e802300442a5804a80230014008805d00ae000c02140118006002c008800500520c2470a807719da02240b9803d2166096c2ec80e08087010c17f807a8023000c0088f4700b2004403484671fe501a603484751c3501a67a380031b2d0176806804c8023001402e810d0a32004405d802f05ca034a02ec0031b2e000c005800500524a3a02cc1cb2559015e02c806100ae1e643f140598a6242141ca805f062e47ca024c04900a1013e0268cea8093041c017404780364462020c33f06f1008601080b1006a18fc6bb403f8096003a018c2a9006100de15180ec8017002c2398046801701a414c800b022e0164715805d009d002e005804705320122005c069008e0a6408a92ad0dc2176401b82ed073a047c184866f06a60afc092800b008200fa034c067201a011a02cc06700b100de2ec83e50dc20c2c3578149006e01a202ecd6d01ba0a146ce404780c601bc03c8047000a0134679405980960c22023c47500de0014026804700f2012c021404f9c560394676404780de01f403982f700f2011c33a804f1f5a0bc487686e10d61013e002804d050e02ec02e8cf4808f01bc002804d00fa0bdc03c8f0500b2013c023407d855a01ee8088a9280f301bc044407380ce045a037c06f2016019a037c47500cd011e0238d4080db0a8c154810080cf0dcc033400d801a02ea035cbb5069e0c8c0b24067855a0062032cde501ba365202cc2ad1579006e02c830f05660ad403580b1227e006c017802103c601ca02cc079056a01ac01080b100ce332415a806d00f243c4877807d0b3e019437380590d6101963738089250a11dc032806e80db01e4033806d056a01ac01080b1199601ec03ec6e7056611c48ef407b80da0ad403580b100f240a423a8df480f301b415a806b004202c4159804b00e7359c87b90f9216e3362037c12b1fcd01b689f806c80cf1b9c238806680db0ad4035829901ee012c0198363018201b4103806f130a02fc42c8719210e3d34442807280df08bc0f18279011e4b0439f406d856a012c019806b01ee0304010829901ce1c047a68885210e0244915807280d7443c037800500d60ad400d80f701820a64036406fa21e012c07b82b3053205a403780c100f201dc00180e701de02642338c5b12ae0f6c03f8d6e80f303dc15a87030e720a7c00d406fa21e01aa036c0a3200e0a7c32f873d0f861bf4031806701d501ae001805a80d3194410a4059a2820164183801880b3061417b82ad00b2014419e806906f21d4c383801c80d3044481a811880b3012c02c403987f600e2033c07b0071018e235803880bb138c01c401797c2005a02cc377001d015612b83c0809f13a401c404d80f200e2005c00b084600e2024c60f07c9011e1d48038808b1e349314043861233b2014c2ff05fa02d2003c02f000e0ddc0b4804b05f60ab401482b1251d00a600382fb06720ab412780bb00520d7c025860900a9001e1bb8115005e0bec19c835f0136093c3a880bb1e9a460c003808300c610f2003c35f01361d447a68885000d00068bb8000807300e455d80d90086443c4d44043808629ac02283d3147101160218a6b00722aec0228047077a27e2023c0d901f2052c54a8f7b1589011601c8abb069e068406c8acb04e22bfc8b68089129a01dc02286f501f2052c109805919bd01164a680d90dbe09c417a909519c5010e01c8abb09ae2a540218a3901b202941768ac48087036401c824b157500e606c803900860e2c4fc404381b200e41c38f5b0dae010c4a6918320320bb45638679034e2b1201cc0d90dc22b2c23a8609147201144fc80430071011606c8475171e09f4535812d1351010e1bb804300d60362021c9a906be0a2201cc94d05fe27e4294894d06c20cfc021886f06fa03fc92f8ac70ea219e47a6843d016e17d401c404393f214a407a403f81020224032841a807700ec05a833d011d00ee19c8343012500d605880211ad500c604e8003130900b607e80be804b0304041401f99d6036c6e140178096216405a401585623e52008c1cb186e00548e6803b0006012c29b8005004a005c28c806f003e00b422b81c7002a473400b804b0076000c0028c370a3201bc00f83570022126a016c03b06ae13e4008849b0265005e0128015000a30dc8e680110076000c0258537033601a4037801f06ae01140dc83bb081e029c0168031096a144c00b848507ae03ec2ea8042806314242278132805b) (ReplayFast.packedGroup 4 0x600143708000800b1554000400388ea0006000800303ca001400181cb00d90016000801b2232002a001c0010036446402580030002006c0028049001a0d3c3719153000e00dc0044007800601440008005001a0ddc00d834f0dc60e441ad802f07921c647a68b2700e20044084804d000d0036001804b000a002c154802c8017000c00280490096000400d800980ee007a001c00100364464000800900060034015800a801b000c00480010dc6014c00d800d19d601b4084800680170224040805f00c2472a001c0010dc6014c00d80030012472402581a108e6005400981ce8013000400d8003001a04840b08ce31bc200ac044808100be11cc03240078112018c67940018032012c004800b02360cfc1bc87530e0e00040038005001e0072000c00b067e0024025811b06f21d4c383805b00020072004c11906be0d740048b3500b5003600b800d00ee001200bc075008e00141e1804c802b00442398103006600c40268280802718bc03540118042004400991188023004c23a802100ce012c007803500a200442398467077e005c0508023016e1c7c3078233002a1c1418b80f102f201d470b80390379004e00982b108ea006c01080670022119c025800f00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26823 : (runProg 6 (evenMask 217) (s26823,get4 s26823 0) p26823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h27 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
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
  have good : Claims4 f s26823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u91 91),(R (R Z5257 u27 27) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1836,(R (R Z6344 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4393,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1180,Z5545,Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z6536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3022 u27 27) u60 60),Z7495,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z455,(R (R Z4909 u27 27) u91 91),Z455,Z455⟩,⟨Z1451,Z5956,Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6795,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3392,Z7706,Z3392,Z3392⟩⟩,⟨⟨Z593,Z5088,Z593,Z593⟩,⟨(R (R Z1631 u16 16) u64 64),Z6154,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6975 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),Z5420,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1869 u108 108),(R Z6398 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2871 120),(R (R Z7429 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4468,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u20 Z1206 20),Z5601,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2170,(R Z6576 u108 108),Z2170,Z2170⟩,⟨(R u124 Z3091 124),Z7569,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z496,(R (R Z4954 u27 27) u91 91),Z496,Z496⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z6821,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,Z7770,Z3456,Z3456⟩⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5453 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u103 Z2007 103),Z6432,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2887 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4515,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1304 u91 91),(R (R Z5658 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,⟨Z3211,Z7607,Z3211,Z3211⟩⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨(R u29 Z1505 29),Z6036,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2440,(R Z6841 u108 108),Z2440,Z2440⟩,Z3555⟩,⟨⟨(R Z748 u16 16),Z5156,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1763 u102 102),Z6284,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4327,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5511,Z1140,Z1140⟩,⟨(R u103 Z2027 103),Z6476,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2952 62),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u8 Z366 8),Z4587,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1345,Z5732,Z1345,Z1345⟩,⟨Z2249,Z6752,Z2249,Z2249⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7644,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z561 u91 91),Z5014,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1557 29),Z6082,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6893,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩,⟨⟨Z883,Z5225,Z883,Z883⟩,⟨Z1820,(R (R Z6314 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2731,(R (R Z7295 u16 16) u80 80),Z2731,Z2731⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4095,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z993 20),Z5263,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1845,Z6350,Z1845,Z1845⟩,⟨(R u120 Z2820 120),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4420,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1191,Z5567,Z1191,Z1191⟩,⟨(R u109 Z2128 109),(R Z6544 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),Z7503,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z472,Z4920,Z472,Z472⟩,⟨(R (R Z1460 u84 84) u91 91),Z5966,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2322 109),(R Z6805 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7733,Z3399,Z3399⟩⟩,⟨⟨(R Z612 u80 80),Z5092,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1650,Z6172,Z1650,Z1650⟩,⟨(R u49 Z2528 49),(R Z7008 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1009 20),Z5430,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6408,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2875 120),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z290,(R (R Z4476 u27 27) u91 91),Z290,Z290⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5610,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z2182,Z6588,Z2182,Z2182⟩,⟨(R u124 Z3100 124),(R Z7577 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z500,Z4961,Z500,Z500⟩,⟨(R u93 Z1493 93),(R Z6002 u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),Z6825,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3463,(R (R Z7781 u64 64) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5128 u27 27) u91 91),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u38 Z1723 38),Z6224,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2577 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z5459,Z1118,Z1118⟩,⟨(R u103 Z2011 103),Z6450,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 Z2891 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z343,Z4528,Z343,Z343⟩,⟨Z1317,(R (R Z5667 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2231,(R (R Z6716 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z3235 u61 61) u64 64),Z7618,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z535 u27 27),Z4990,(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6050,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6849 u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R Z773 u80 80),Z5186,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1789,(R (R Z6294 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2626,(R (R Z7193 u16 16) u80 80),Z2626,Z2626⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4347,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,(R (R Z5521 u27 27) u91 91),Z1145,Z1145⟩,⟨(R u38 Z2041 38),Z6494,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 Z2965 62),(R (R Z7476 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4652,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1353,Z5742,Z1353,Z1353⟩,⟨Z2257,(R (R Z6780 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3317,Z7654,Z3317,Z3317⟩⟩,⟨⟨Z565,Z5041,Z565,Z565⟩,⟨(R u93 Z1581 93),(R Z6098 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩,⟨⟨Z927,Z5234,Z927,Z927⟩,⟨Z1824,(R (R Z6320 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u62 (R u38 Z2751 38) 62),(R Z7336 u108 108),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z997 20),Z5276,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,Z6360,Z1854,Z1854⟩,⟨Z2828,(R (R Z7421 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z227 65),Z4428,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1197,Z5580,Z1197,Z1197⟩,⟨Z2151,Z6552,Z2151,Z2151⟩,⟨(R Z3051 u91 91),Z7516,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z481,(R (R Z4925 u27 27) u91 91),Z481,Z481⟩,⟨(R u29 Z1474 29),Z5974,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6810,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3418,(R Z7741 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5101,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),Z6180,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7030 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,Z5437,Z1065,Z1065⟩,⟨(R u38 Z1940 38),Z6416,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2879 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4492 u27 27) u91 91),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u120 Z1231 120),Z5633,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2186 u108 108),Z6610,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7584,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z504,Z4968,Z504,Z504⟩,⟨(R u93 Z1497 93),Z6012,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z6829,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,(R Z7801 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5137 u27 27) u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1752,Z6244,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z7110,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3818⟩⟩,⟨⟨⟨Z88,Z4251,Z88,Z88⟩,⟨Z1122,Z5472,Z1122,Z1122⟩,⟨(R u103 Z2016 103),Z6458,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4550,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,(R (R Z5692 u27 27) u91 91),Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6720,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3261,(R Z7636 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z542,(R (R Z4996 u27 27) u91 91),Z542,Z542⟩,⟨(R u93 Z1529 93),Z6058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6857,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1798 103),(R (R Z6302 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4372,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z5527 u27 27) u91 91),Z1154,Z1154⟩,⟨(R u103 Z2061 103),Z6510,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2986 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4673,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1357,Z5773,Z1357,Z1357⟩,⟨(R u45 Z2303 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3324,(R Z7667 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z575,Z5060,Z575,Z575⟩,⟨(R u93 Z1594 93),Z6114,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3671⟩,⟨⟨(R Z932 u84 84),Z5241,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1828,(R (R Z6326 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u120 Z2773 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1001 20),Z5298,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1863,Z6378,Z1863,Z1863⟩,⟨(R u103 Z2833 103),(R (R Z7425 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨Z1201,(R (R Z5592 u27 27) u91 91),Z1201,Z1201⟩,⟨(R Z2158 u46 46),Z6564,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3083 124),(R Z7546 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z489,Z4932,Z489,Z489⟩,⟨(R u93 Z1485 93),Z5982,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z6817 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3451,(R Z7748 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5109,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6188,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4207 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R (R Z5444 u27 27) u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6424 u108 108),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 Z2883 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4496 u27 27) u91 91),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1254,Z5646,Z1254,Z1254⟩,⟨Z2197,Z6664,Z2197,Z2197⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7596 u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,Z4974,Z508,Z508⟩,⟨(R u29 Z1501 29),(R Z6026 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6833,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3528⟩,⟨⟨Z722,Z5143,Z722,Z722⟩,⟨(R Z1759 u102 102),(R Z6266 u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2603 113),(R Z7121 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4318,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1132,Z5498,Z1132,Z1132⟩,⟨(R u103 Z2023 103),(R Z6468 u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2934 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4564,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1336,Z5710,Z1336,Z1336⟩,⟨Z2241,Z6736,Z2241,Z2241⟩,⟨(R u124 Z3297 124),Z7640,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z551,Z5005,Z551,Z551⟩,⟨(R Z1552 u126 126),Z6070,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2493 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5217,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),(R (R Z6309 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7231 u108 108),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4378,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1169,Z5536,Z1169,Z1169⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨Z2999,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),Z4904,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1424 20),Z5842,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2314 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,Z7688,Z3331,Z3331⟩⟩,⟨⟨Z585,Z5066,Z585,Z585⟩,⟨(R Z1627 u16 16),Z6132,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6947,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3679⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z5248 u27 27) u91 91),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1832,(R (R Z6334 u16 16) u80 80),Z1832,Z1832⟩,⟨Z2805,(R (R Z7405 u16 16) u80 80),Z2805,Z2805⟩,(R (R Z4075 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4081,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z990 20),Z5258,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨(R u120 Z2817 120),(R (R Z7411 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z189 u72 72),Z4401,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,Z5546,Z1181,Z1181⟩,⟨(R u109 Z2116 109),Z6538,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3023 u27 27) u60 60),Z7498,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z459,Z4911,Z459,Z459⟩,⟨(R u124 Z1452 124),Z5958,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),(R Z6799 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R Z7711 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z594,Z5089,Z594,Z594⟩,⟨(R (R Z1632 u16 16) u64 64),Z6156,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6984,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1006 20),Z5424,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1870 u108 108),Z6402,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2872 120),(R (R Z7430 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R (R Z4469 u27 27) u91 91),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5602,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2171,Z6578,Z2171,Z2171⟩,⟨(R u124 Z3093 124),(R Z7571 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z497,Z4955,Z497,Z497⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z6822 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z7771,Z3458,Z3458⟩⟩,⟨⟨(R Z692 u16 16),Z5122,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2574,Z2574⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4215,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z5454,Z1111,Z1111⟩,⟨(R u103 Z2008 103),Z6434,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2888 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z340,Z4516,Z340,Z340⟩,⟨Z1307,(R (R Z5662 u27 27) u91 91),Z1307,Z1307⟩,⟨Z2212,Z6692,Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7611 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z516,Z4984,Z516,Z516⟩,⟨(R u29 Z1506 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6842,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3559⟩,⟨⟨Z767,Z5177,Z767,Z767⟩,⟨Z1765,Z6286,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4331,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z5514,Z1142,Z1142⟩,⟨(R u103 Z2028 103),Z6484,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2953 62),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u8 Z369 8),Z4588,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1347,Z5733,Z1347,Z1347⟩,⟨Z2251,(R (R Z6764 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7645 u108 108),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z562 u91 91),Z5015,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1567 29),Z6084,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨(R u20 Z894 20),Z5228,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1821,(R (R Z6316 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2734,(R (R Z7296 u16 16) u80 80),Z2734,Z2734⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z994 20),Z5267,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1847,Z6354,Z1847,Z1847⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z7417 u16 16) u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4422 u27 27) u91 91),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1193,Z5571,Z1193,Z1193⟩,⟨Z2133,Z6546,Z2133,Z2133⟩,⟨(R u124 Z3030 124),Z7506,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z475,Z4922,Z475,Z475⟩,⟨(R u29 Z1468 29),Z5968,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3412,(R Z7734 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5095,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R (R Z6173 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z7011,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1010 20),Z5432,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u38 Z1934 38),Z6410,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2876 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4487 u27 27) u91 91),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1215 8),Z5612,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2183 u108 108),(R Z6600 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7578,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z501,Z4965,Z501,Z501⟩,⟨(R u93 Z1494 93),(R Z6004 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6826,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R Z7786 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z714,(R (R Z5131 u27 27) u91 91),Z714,Z714⟩,⟨(R u38 Z1729 38),Z6226,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2578 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z5463,Z1119,Z1119⟩,⟨(R u103 Z2012 103),Z6452,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2892 120),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4529,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1321,(R (R Z5671 u27 27) u91 91),Z1321,Z1321⟩,⟨Z2232,Z6717,Z2232,Z2232⟩,⟨Z3258,(R Z7622 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4991 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6052,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,Z6850,Z2469,Z2469⟩,Z3594⟩,⟨⟨(R Z774 u80 80),Z5208,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1791 u39 39),(R (R Z6296 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R (R Z7194 u16 16) u80 80),Z2628,Z2628⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,(R (R Z5522 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u38 (R u8 Z2043 8) 38),Z6496,(R u38 (R u8 Z2043 8) 38),(R u38 (R u8 Z2043 8) 38)⟩,⟨(R Z2970 u60 60),(R (R Z7477 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u8 Z376 8),Z4656,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1354,Z5746,Z1354,Z1354⟩,⟨Z2260,(R (R Z6781 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3318,(R Z7659 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z567,Z5046,Z567,Z567⟩,⟨(R u93 Z1582 93),Z6102,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3647⟩,⟨⟨Z928,Z5236,Z928,Z928⟩,⟨Z1825,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1825,Z1825⟩,⟨(R u62 Z2752 62),(R Z7370 u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩,(R (R Z3927 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4120,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z998 20),Z5292,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1856,Z6362,Z1856,Z1856⟩,⟨(R u103 Z2829 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4431,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,(R (R Z5587 u27 27) u91 91),Z1198,Z1198⟩,⟨Z2152,Z6556,Z2152,Z2152⟩,⟨(R u124 Z3079 124),(R Z7521 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z483,Z4926,Z483,Z483⟩,⟨(R u29 Z1477 29),Z5976,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z6811 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3430,Z7742,Z3430,Z3430⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5103 u27 27) u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1657 u80 80),Z6182,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2551 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4203,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z5438,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1943 38),Z6417,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2880 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4493 u27 27) u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1236 120),Z5637,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2187,(R Z6630 u108 108),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7585,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z505,Z4969,Z505,Z505⟩,⟨(R u93 Z1498 93),Z6020,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6830,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3495,(R (R Z7802 u64 64) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z719 u80 80),Z5138,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1753,Z6248,Z1753,Z1753⟩,⟨(R u49 Z2589 49),(R Z7111 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1124,Z5489,Z1124,Z1124⟩,⟨(R u103 Z2019 103),Z6460,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4551,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1328,(R (R Z5693 u27 27) u91 91),Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6723,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3263,Z7637,Z3263,Z3263⟩⟩,⟨⟨Z543,(R (R Z4997 u27 27) u91 91),Z543,Z543⟩,⟨(R u93 Z1531 93),Z6060,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),Z6858,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R (R Z6304 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u124 Z2662 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3873⟩⟩,⟨⟨⟨Z139,(R (R Z4373 u27 27) u91 91),Z139,Z139⟩,⟨Z1155,(R (R Z5531 u27 27) u91 91),Z1155,Z1155⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6512,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 Z2987 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4675,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5778,Z1358,Z1358⟩,⟨(R u45 Z2306 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R (R Z7672 u64 64) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z579,(R (R Z5061 u27 27) u91 91),Z579,Z579⟩,⟨(R u93 Z1595 93),Z6118,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨(R Z933 u84 84),Z5242,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1829,(R (R Z6328 u16 16) u80 80),Z1829,Z1829⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7401 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4143 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1002 20),Z5302,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1865 u108 108),Z6382,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2867 120),(R (R Z7426 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z4448,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u20 Z1202 20),(R (R Z5593 u27 27) u91 91),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2159 u46 46),(R Z6568 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3085 124),(R (R Z7551 u64 64) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z491,Z4936,Z491,Z491⟩,⟨(R u93 Z1486 93),Z5984,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6818,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3452,(R (R Z7753 u64 64) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5110,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4208 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z5447 u27 27) u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6426,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2884 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4510 u27 27) u91 91),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1278 u27 27),(R (R Z5653 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7604 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,Z4978,Z509,Z509⟩,⟨(R u29 Z1502 29),(R Z6028 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3531⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨(R Z1760 u102 102),Z6270,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2604 113),Z7122,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4319,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1133,Z5502,Z1133,Z1133⟩,⟨(R u103 Z2024 103),Z6470,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2939 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4567,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1341,Z5711,Z1341,Z1341⟩,⟨Z2243,Z6740,Z2243,Z2243⟩,⟨(R u120 Z3298 120),Z7641,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z556,Z5006,Z556,Z556⟩,⟨Z1553,(R Z6074 u108 108),Z1553,Z1553⟩,⟨(R u49 Z2496 49),(R Z6873 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5221,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R (R Z6310 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R Z7237 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4380,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1175,Z5537,Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z6528,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3011,Z7489,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z441 65),Z4906,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,Z5846,Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z7691,Z3333,Z3333⟩⟩,⟨⟨(R Z587 u16 16),Z5067,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1628 u64 64),(R Z6142 u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),Z6959,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5251 u27 27) u91 91),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1833,(R (R Z6336 u16 16) u80 80),Z1833,Z1833⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z7406 u16 16) u80 80),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,(R (R Z4076 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4083,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z991 20),Z5261,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1838,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1838,Z1838⟩,⟨(R u120 Z2818 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4402,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1182,Z5550,Z1182,Z1182⟩,⟨(R u109 Z2121 109),Z6540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z7500 u64 64),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z463,Z4914,Z463,Z463⟩,⟨(R u124 Z1455 124),Z5962,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2320 109),Z6800,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z7712 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z599,(R (R Z5090 u27 27) u91 91),Z599,Z599⟩,⟨Z1639,Z6158,Z1639,Z1639⟩,⟨(R u49 Z2526 49),(R Z6985 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4161,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1007 20),Z5425,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨(R u120 Z2873 120),(R (R Z7431 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4470 u27 27) u91 91),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u8 Z1209 8),Z5603,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2179,Z6580,Z2179,Z2179⟩,⟨(R u124 Z3096 124),Z7572,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z498,Z4956,Z498,Z498⟩,⟨(R u93 Z1491 93),Z5996,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z6823,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3460,(R Z7775 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5126,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6216,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z7076 u16 16) u80 80),Z2575,Z2575⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5457,Z1114,Z1114⟩,⟨(R u103 Z2009 103),Z6440,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2889 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4525,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1309,(R (R Z5665 u27 27) u91 91),Z1309,Z1309⟩,⟨Z2229,(R Z6708 u64 64),Z2229,Z2229⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7612 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4985,Z519,Z519⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6046,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6847 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R Z771 u80 80),Z5178,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1786 u39 39),Z6288,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3853⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4332,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,Z5516,Z1143,Z1143⟩,⟨(R u103 Z2029 103),(R Z6490 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2963 62),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u8 Z372 8),Z4649,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1348,Z5737,Z1348,Z1348⟩,⟨Z2253,Z6767,Z2253,Z2253⟩,⟨(R u124 Z3309 124),(R Z7651 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z563 u91 91),Z5016,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1568 29),Z6090,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨Z908,Z5229,Z908,Z908⟩,⟨Z1822,(R (R Z6317 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u62 (R u38 Z2742 38) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4097,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z995 20),Z5270,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1848,Z6356,Z1848,Z1848⟩,⟨(R u120 Z2822 120),(R (R Z7419 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4424 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,Z5572,Z1195,Z1195⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨(R u124 Z3031 124),Z7509,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z478,Z4923,Z478,Z478⟩,⟨(R u29 Z1470 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6807,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,Z7735,Z3413,Z3413⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5096,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1654,(R (R Z6174 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R Z7015 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1014 20),Z5433,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u38 Z1936 38),Z6412,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2877 120),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4488 u27 27) u91 91),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5616,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R Z2184 u108 108),(R Z6604 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7581 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z502,Z4966,Z502,Z502⟩,⟨(R u93 Z1495 93),Z6006,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6827,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3465,(R Z7790 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z715,(R (R Z5132 u27 27) u91 91),Z715,Z715⟩,⟨(R u38 Z1730 38),(R Z6232 u64 64),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2579 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4234,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,Z5467,Z1120,Z1120⟩,⟨(R u103 Z2013 103),Z6454,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2895 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4531,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,(R (R Z5687 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2235,Z6718,Z2235,Z2235⟩,⟨Z3259,Z7633,Z3259,Z3259⟩⟩,⟨⟨(R Z537 u27 27),(R (R Z4992 u27 27) u91 91),(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u93 Z1527 93),Z6054,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R Z6855 u64 64),Z2475,Z2475⟩,Z3596⟩,⟨⟨Z776,Z5209,Z776,Z776⟩,⟨(R u103 Z1796 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u20 Z2644 20),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4367,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,(R (R Z5525 u27 27) u91 91),Z1147,Z1147⟩,⟨(R u38 (R u8 Z2045 8) 38),Z6500,(R u38 (R u8 Z2045 8) 38),(R u38 (R u8 Z2045 8) 38)⟩,⟨(R u124 Z2975 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4671,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1355,Z5768,Z1355,Z1355⟩,⟨(R Z2266 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3319,(R Z7660 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z569,Z5058,Z569,Z569⟩,⟨(R u93 Z1583 93),Z6108,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨(R Z930 u84 84),Z5237,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1826,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1826,Z1826⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z999 20),Z5293,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1857,Z6366,Z1857,Z1857⟩,⟨(R u103 Z2830 103),(R (R Z7423 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4432,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,(R (R Z5588 u27 27) u91 91),Z1199,Z1199⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨(R u124 Z3080 124),(R Z7530 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z486,Z4930,Z486,Z486⟩,⟨(R (R u29 Z1483 29) u61 61),Z5978,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),Z6812,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,Z7743,Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5104,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1658 u80 80),Z6184,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2552 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z5442,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6418,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 Z2881 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4494 u27 27) u91 91),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u120 Z1242 120),Z5638,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2188 u108 108),Z6654,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7587 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z506,Z4972,Z506,Z506⟩,⟨(R u93 Z1499 93),Z6022,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z6831,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3512,(R Z7807 u64 64),Z3512,Z3512⟩⟩,⟨⟨(R Z720 u80 80),Z5141,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1754,Z6254,Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z7112,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4314,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1127,Z5493,Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z6462,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2928 113),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4552,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1330,(R (R Z5697 u27 27) u91 91),Z1330,Z1330⟩,⟨(R Z2239 u108 108),Z6725,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7638,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z545,(R (R Z5001 u27 27) u91 91),Z545,Z545⟩,⟨(R u93 Z1532 93),Z6062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6862 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5215,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),(R (R Z6306 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z4374 u27 27) u91 91),Z141,Z141⟩,⟨Z1158,Z5532,Z1158,Z1158⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6516,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u124 Z2988 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4691,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1359,Z5782,Z1359,Z1359⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3326,Z7676,Z3326,Z3326⟩⟩,⟨⟨Z580,Z5062,Z580,Z580⟩,⟨(R Z1604 u91 91),Z6122,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2516 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨Z934,Z5246,Z934,Z934⟩,⟨Z1830,(R (R Z6330 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2787,(R (R Z7403 u16 16) u80 80),Z2787,Z2787⟩,(R (R Z4073 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4144 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),Z5306,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1866 u108 108),Z6384,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2868 120),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u38 (R u8 Z260 8) 38),Z4452,(R u38 (R u8 Z260 8) 38),(R u38 (R u8 Z260 8) 38)⟩,⟨Z1203,(R (R Z5597 u27 27) u91 91),Z1203,Z1203⟩,⟨(R Z2161 u46 46),Z6572,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3087 124),(R Z7556 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z492,Z4952,Z492,Z492⟩,⟨(R u93 Z1487 93),Z5986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6819,Z2382,Z2382⟩,⟨Z3454,(R Z7758 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5114,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5448 u27 27) u91 91),Z1095,Z1095⟩,⟨(R (R u38 Z1950 38) u46 46),Z6428,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 Z2885 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4511 u27 27) u91 91),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1286 93),(R (R Z5656 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6668,Z2199,Z2199⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7605 u108 108),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,(R (R Z4979 u27 27) u91 91),Z510,Z510⟩,⟨(R u29 Z1503 29),Z6032,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),Z6839,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3533⟩,⟨⟨(R Z746 u16 16),Z5150,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1761 u102 102),Z6272,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4322 u27 27) u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,(R (R Z5509 u27 27) u91 91),Z1134,Z1134⟩,⟨(R u103 Z2025 103),Z6472,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2942,(R (R Z7466 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z363 8),Z4568,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1342,Z5712,Z1342,Z1342⟩,⟨Z2246,Z6742,Z2246,Z2246⟩,⟨(R u120 Z3299 120),(R Z7642 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z559 u91 91),Z5007,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1555 29),Z6078,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5223 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R (R Z6312 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2693 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3878⟩⟩,⟨⟨⟨Z176,Z4381,Z176,Z176⟩,⟨Z1177,Z5541,Z1177,Z1177⟩,⟨(R u45 Z2090 45),(R Z6532 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3016,Z7490,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z446 65),Z4907,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1427 20),Z5856,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2316 109),Z6793,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7699,Z3337,Z3337⟩⟩,⟨⟨(R Z590 u16 16),Z5068,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6146,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6971,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩,⟨⟨(R Z985 u84 84),(R (R Z5252 u27 27) u91 91),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,(R (R Z6340 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7408 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4084,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z992 20),Z5262,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1840,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1840,Z1840⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7415 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4404,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1186,Z5566,Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R Z6542 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),Z7501,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z471,Z4915,Z471,Z471⟩,⟨(R u124 Z1458 124),Z5964,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2321 109),Z6803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3397,(R Z7722 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z605,Z5091,Z605,Z605⟩,⟨Z1645,Z6170,Z1645,Z1645⟩,⟨(R u49 Z2527 49),(R Z7000 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4164,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1008 20),Z5426,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6406,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2874 120),(R (R Z7432 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z281,(R (R Z4475 u27 27) u91 91),Z281,Z281⟩,⟨(R u20 Z1212 20),Z5607,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2180,Z6584,Z2180,Z2180⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7575,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z499,Z4960,Z499,Z499⟩,⟨(R u93 Z1492 93),Z5998,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z6824,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R Z7776 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5127 u27 27) u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1712,Z6222,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4228,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,Z5458,Z1116,Z1116⟩,⟨(R u103 Z2010 103),(R Z6446 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2890 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4527,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1310,(R (R Z5666 u27 27) u91 91),Z1310,Z1310⟩,⟨Z2230,Z6713,Z2230,Z2230⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7617 u64 64) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4986,Z525,Z525⟩,⟨(R u29 Z1508 29),Z6048,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6848,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R Z772 u80 80),Z5182,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z6293 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4343,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,Z5520,Z1144,Z1144⟩,⟨Z2030,(R Z6492 u64 64),Z2030,Z2030⟩,⟨(R u62 Z2964 62),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4651,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,⟨Z2255,(R (R Z6779 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u120 Z3310 120),(R Z7653 u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z564 u91 91),Z5036,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1569 29),Z6094,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨Z926,Z5230,Z926,Z926⟩,⟨Z1823,(R (R Z6318 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u62 Z2743 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4099,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z996 20),Z5271,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1851,Z6358,Z1851,Z1851⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7420 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z5576,Z1196,Z1196⟩,⟨Z2150,Z6550,Z2150,Z2150⟩,⟨(R u124 Z3033 124),(R Z7511 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z480,Z4924,Z480,Z480⟩,⟨(R u29 Z1473 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R Z7740 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z615 u108 108),Z5097,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1655 u80 80),Z6178,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4195,Z35,Z35⟩,⟨(R u29 Z1044 29),Z5436,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u38 Z1937 38),Z6414,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2878 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4491 u27 27) u91 91),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1229,Z5632,Z1229,Z1229⟩,⟨(R Z2185 u108 108),Z6606,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7582,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z503,(R (R Z4967 u27 27) u91 91),Z503,Z503⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),(R Z6828 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,(R Z7797 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z716,(R (R Z5133 u27 27) u91 91),Z716,Z716⟩,⟨Z1736,(R (R Z6234 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z7107,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4236,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5468,Z1121,Z1121⟩,⟨(R u103 Z2015 103),Z6456,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2907 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4532,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1323,(R (R Z5688 u27 27) u91 91),Z1323,Z1323⟩,⟨(R Z2236 u108 108),Z6719,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3260,Z7634,Z3260,Z3260⟩⟩,⟨⟨Z539,(R (R Z4995 u27 27) u91 91),Z539,Z539⟩,⟨(R u93 Z1528 93),Z6056,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6856 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3613⟩,⟨⟨Z830,(R (R Z5210 u27 27) u91 91),Z830,Z830⟩,⟨(R u103 Z1797 103),(R (R Z6300 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7196 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4368,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5526 u27 27) u91 91),Z1148,Z1148⟩,⟨(R u8 Z2048 8),(R Z6508 u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u124 Z2976 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4672,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1356,Z5769,Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,(R Z7666 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z574,Z5059,Z574,Z574⟩,⟨(R u93 Z1593 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩,⟨⟨(R Z931 u84 84),Z5240,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1827,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1827,Z1827⟩,⟨(R u120 Z2764 120),(R (R Z7399 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1000 20),Z5297,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1860,(R Z6374 u108 108),Z1860,Z1860⟩,⟨Z2831,(R (R Z7424 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z244,Z4443,Z244,Z244⟩,⟨Z1200,(R (R Z5591 u27 27) u91 91),Z1200,Z1200⟩,⟨(R Z2157 u46 46),Z6562,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3082 124),(R Z7538 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z488,Z4931,Z488,Z488⟩,⟨(R u93 Z1484 93),Z5980,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6815,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3434,(R Z7747 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5105,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6186,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4206 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R Z5443 u27 27) u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6422 u108 108),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2882 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z300,(R (R Z4495 u27 27) u91 91),Z300,Z300⟩,⟨(R (R Z1248 u72 72) u84 84),Z5642,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7591,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z507,Z4973,Z507,Z507⟩,⟨Z1500,Z6024,Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R Z6832 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3519,(R (R Z7831 u64 64) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z721 u80 80),Z5142,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1758,Z6256,Z1758,Z1758⟩,⟨(R u113 Z2602 113),Z7120,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4316,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,Z5494,Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R Z6466 u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4563,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1335,(R (R Z5701 u27 27) u91 91),Z1335,Z1335⟩,⟨(R Z2240 u108 108),(R (R Z6733 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3296 124),Z7639,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z547,Z5002,Z547,Z547⟩,⟨(R u93 Z1534 93),Z6066,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6863 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5216,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),(R (R Z6308 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2668 124),(R Z7214 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z4376 u27 27) u91 91),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1167,Z5535,Z1167,Z1167⟩,⟨(R u120 Z2073 120),Z6520,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2997 u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5838,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R Z7687 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z581,Z5063,Z581,Z581⟩,⟨Z1606,Z6130,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3677⟩,⟨⟨(R u20 Z943 20),(R (R Z5247 u27 27) u91 91),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1831,(R (R Z6332 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2802,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2802,Z2802⟩,(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1004 20),(R (R Z5419 u27 27) u91 91),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1868 u108 108),Z6392,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2870 120),(R (R Z7428 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4467,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1204 8),Z5598,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2162 u46 46),(R Z6574 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3089 124),Z7567,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z495,Z4953,Z495,Z495⟩,⟨(R u93 Z1488 93),Z5988,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6820,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3455,(R Z7769 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5116,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6196,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4211,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R (R Z5449 u27 27) u91 91),Z1107,Z1107⟩,⟨(R u103 Z2004 103),Z6430,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2886 120),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4512 u27 27) u91 91),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1287 93),(R (R Z5657 u27 27) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z6672 u64 64),Z2205,Z2205⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7606,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z511,Z4980,Z511,Z511⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6034,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,Z6840,Z2435,Z2435⟩,Z3538⟩,⟨⟨(R Z747 u16 16),Z5152,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1762,Z6282,Z1762,Z1762⟩,⟨(R u113 Z2612 113),Z7176,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4326,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,Z5510,Z1137,Z1137⟩,⟨(R u103 Z2026 103),Z6474,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2946,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z365 8),Z4572,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1344,Z5716,Z1344,Z1344⟩,⟨Z2247,(R (R Z6749 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3300,Z7643,Z3300,Z3300⟩⟩,⟨⟨Z560,Z5011,Z560,Z560⟩,⟨(R u29 Z1556 29),Z6080,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z6889,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5224,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R (R Z6313 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z7291 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨Z182,Z4384,Z182,Z182⟩,⟨Z1179,Z5544,Z1179,Z1179⟩,⟨(R u109 Z2110 109),Z6534,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),(R Z7494 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4908,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1430 20),Z5954,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2317 109),Z6794,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R Z7705 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z591 u16 16),Z5072,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6152,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6974,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5253 u27 27) u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1835,(R (R Z6342 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u120 Z2815 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26823 ok26823)
